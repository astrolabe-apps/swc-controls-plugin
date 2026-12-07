use regex::Regex;
use swc_core::{
    common::{sync::Lazy, Mark, Span, SyntaxContext, DUMMY_SP},
    ecma::{
        ast::*,
        utils::private_ident,
        visit::{Visit, VisitWith},
    },
};

pub trait FunctionLikeExpr {
    fn is_regular(&self) -> bool;
}

impl FunctionLikeExpr for ArrowExpr {
    fn is_regular(&self) -> bool {
        !self.is_async && !self.is_generator
    }
}
impl FunctionLikeExpr for FnExpr {
    fn is_regular(&self) -> bool {
        self.function.is_regular()
    }
}
impl FunctionLikeExpr for Function {
    fn is_regular(&self) -> bool {
        !self.is_async && !self.is_generator
    }
}
impl FunctionLikeExpr for FnDecl {
    fn is_regular(&self) -> bool {
        self.function.is_regular()
    }
}

fn is_component_name(name: &str) -> bool {
    static RE: Lazy<Regex> = Lazy::new(|| Regex::new("^[A-Z]").unwrap());
    RE.is_match(name)
}

fn is_hook_name(name: &str) -> bool {
    static RE: Lazy<Regex> = Lazy::new(|| Regex::new("^use[A-Z]").unwrap());
    RE.is_match(name)
}

#[derive(Clone)]
pub enum Trackable {
    Hook,
    Component,
    Unknown,
}

pub trait MaybeComponentName {
    fn is_trackable(&self) -> Option<Trackable>;
}

impl MaybeComponentName for str {
    fn is_trackable(&self) -> Option<Trackable> {
        if is_component_name(self) {
            Some(Trackable::Component)
        } else if is_hook_name(self) {
            Some(Trackable::Hook)
        } else {
            None
        }
    }
}

impl MaybeComponentName for Str {
    fn is_trackable(&self) -> Option<Trackable> {
        self.value.as_str()?.is_trackable()
    }
}
impl MaybeComponentName for Ident {
    fn is_trackable(&self) -> Option<Trackable> {
        self.sym.as_str().is_trackable()
    }
}
impl MaybeComponentName for BindingIdent {
    fn is_trackable(&self) -> Option<Trackable> {
        self.id.is_trackable()
    }
}
impl MaybeComponentName for Pat {
    fn is_trackable(&self) -> Option<Trackable> {
        if let Pat::Ident(id) = self {
            id.is_trackable()
        } else {
            None
        }
    }
}

// this crazy stuff is not supported in babel
/* fn get_left_add_binary(left: &Expr) -> Option<&Expr> {
    match left {
        Expr::Bin(BinExpr {
            span: _,
            left,
            op: BinaryOp::Add,
            right: _,
        }) => get_left_add_binary(left),
        _ => Some(left),
    }
} */

impl MaybeComponentName for MemberProp {
    fn is_trackable(&self) -> Option<Trackable> {
        #[allow(unreachable_patterns)] // wildcard is only reachable under cfg(swc_ast_unknown)
        match self {
            MemberProp::Ident(ident) => ident.sym.is_trackable(),
            MemberProp::PrivateName(_) => None,
            MemberProp::Computed(ComputedPropName { span: _, expr }) => {
                let Expr::Lit(Lit::Str(Str {
                    span: _,
                    value,
                    raw: _,
                })) = expr.unwrap_parens()
                else {
                    return None;
                };
                /* else if let Some(Expr::Lit(Lit::Str(left_str))) = get_left_add_binary(expr) {
                    is_component_name(left_str.value.as_str())
                }  */

                value.as_str()?.is_trackable()
            }
            _ => None,
        }
    }
}
impl MaybeComponentName for Expr {
    fn is_trackable(&self) -> Option<Trackable> {
        match self.unwrap_parens() {
            Expr::Ident(ident) => ident.is_trackable(),
            Expr::Member(member_expr) => member_expr.prop.is_trackable(),
            Expr::Lit(Lit::Str(str)) => str.is_trackable(),
            _ => None,
        }
    }
}
impl MaybeComponentName for PropName {
    fn is_trackable(&self) -> Option<Trackable> {
        match self {
            PropName::Computed(computed_expr) => computed_expr.expr.is_trackable(),
            PropName::Str(str) => str.is_trackable(),
            PropName::Ident(ident) => ident.sym.is_trackable(),
            _ => None,
        }
    }
}

impl MaybeComponentName for AssignTarget {
    fn is_trackable(&self) -> Option<Trackable> {
        let AssignTarget::Simple(pat) = self else {
            return None;
        };
        match pat {
            SimpleAssignTarget::Ident(ident) => ident.is_trackable(),
            SimpleAssignTarget::Member(member) => member.prop.is_trackable(),
            SimpleAssignTarget::Paren(paren) => paren.expr.is_trackable(),
            _ => None,
        }
    }
}

pub enum FunctionLike<'a> {
    Arrow(&'a mut ArrowExpr),
    Fn(&'a mut FnExpr),
}
pub fn wrap_with_use_signals(
    n: &Vec<Stmt>,
    use_signals_ident: Ident,
    trackable: Option<Trackable>,
    // unresolved_mark: Mark,
) -> Vec<Stmt> {
    let signal_effect_ident = private_ident!("stop");
    let (wrap_in_try_finally, hook_arg) = match trackable {
        Some(Trackable::Component) => (true, Some(1_f64)),
        Some(Trackable::Hook) => (true, Some(2_f64)),
        Some(Trackable::Unknown) => (false, None),
        None => (true, None),
    };

    let hook_call = Expr::Call(CallExpr {
        ctxt: use_signals_ident.ctxt,
        span: DUMMY_SP,
        callee: Callee::Expr(Box::new(Expr::Ident(use_signals_ident))),
        args: match hook_arg {
            Some(value) => vec![ExprOrSpread {
                spread: None,
                expr: Box::new(Expr::Lit(Lit::Num(Number {
                    span: DUMMY_SP,
                    value: value,
                    raw: None,
                }))),
            }],
            None => vec![],
        },
        type_args: None,
    });
    if !wrap_in_try_finally {
        let mut res = Vec::with_capacity(n.len() + 1);
        res.push(Stmt::Expr(ExprStmt {
            span: DUMMY_SP,
            expr: Box::new(hook_call),
        }));

        n.iter().for_each(|it| res.push(it.clone()));

        return res;
    }

    return vec![
        Stmt::Decl(Decl::Var(Box::new(VarDecl {
            ctxt: signal_effect_ident.ctxt,
            span: DUMMY_SP,
            kind: VarDeclKind::Var,
            declare: false,
            decls: vec![VarDeclarator {
                definite: false,
                span: DUMMY_SP,
                init: Some(Box::new(hook_call)),
                name: Pat::Ident(BindingIdent {
                    id: signal_effect_ident.clone(),
                    type_ann: None,
                }),
            }],
        }))),
        Stmt::Try(Box::new(TryStmt {
            span: DUMMY_SP,
            block: BlockStmt {
                ctxt: Mark::new().to_syntax_context(),
                span: DUMMY_SP,
                stmts: n.to_vec(),
            },
            handler: None,
            finalizer: Some(BlockStmt {
                ctxt: Mark::new().to_syntax_context(),
                span: DUMMY_SP,
                stmts: vec![Stmt::Expr(ExprStmt {
                    span: DUMMY_SP,
                    expr: Box::new(Expr::Call(CallExpr {
                        ctxt: signal_effect_ident.ctxt,
                        args: vec![],
                        span: DUMMY_SP,
                        type_args: None,
                        callee: Callee::Expr(Box::new(Expr::Ident(signal_effect_ident)))
                    })),
                })],
            }),
        })),
    ];
}

pub trait SignalWrappable {
    fn wrap_with_use_signals(&mut self, import_use_signals: Ident, arg: Option<Trackable>);
}

impl<'a> FunctionLike<'a> {
    pub fn get_fn_ident(&self) -> Option<Ident> {
        match self {
            FunctionLike::Fn(FnExpr {
                function: _,
                ident: Some(function_ident),
            }) => Some(function_ident.clone()),
            _ => None,
        }
    }
}

impl SignalWrappable for Function {
    fn wrap_with_use_signals(&mut self, import_use_signals: Ident, arg: Option<Trackable>) {
        if let Some(body) = &mut self.body {
            body.stmts = wrap_with_use_signals(&body.stmts, import_use_signals, arg);
        }
    }
}
impl<'a> SignalWrappable for FunctionLike<'a> {
    fn wrap_with_use_signals(&mut self, import_use_signals: Ident, arg: Option<Trackable>) {
        match self {
            FunctionLike::Arrow(arrow_expr) => {
                let this = &mut *arrow_expr;
                let mut block = this.body.to_block();
                let wrapped_body = wrap_with_use_signals(&block.stmts, import_use_signals, arg);
                block.stmts = wrapped_body;
                this.body = Box::new(BlockStmtOrExpr::BlockStmt(block.to_owned()));
            }
            FunctionLike::Fn(fn_expr) => {
                fn_expr
                    .function
                    .wrap_with_use_signals(import_use_signals, arg);
            }
        }
    }
}

pub fn extract_fn_from_expr<'a>(expr: &'a mut Expr) -> Option<FunctionLike<'a>> {
    match expr {
        Expr::Fn(fn_expr) if fn_expr.is_regular() => Some(FunctionLike::Fn(fn_expr)),
        Expr::Arrow(arrow_expr) if arrow_expr.is_regular() => Some(FunctionLike::Arrow(arrow_expr)),
        _ => None,
    }
}

pub trait Blockable {
    fn to_block(&mut self) -> BlockStmt;
}
impl Blockable for BlockStmtOrExpr {
    fn to_block(&mut self) -> BlockStmt {
        #[allow(unreachable_patterns)] // wildcard is only reachable under cfg(swc_ast_unknown)
        match self {
            BlockStmtOrExpr::BlockStmt(block) => block.to_owned(),
            BlockStmtOrExpr::Expr(expr) => BlockStmt {
                ctxt: Mark::new().to_syntax_context(),
                span: DUMMY_SP,
                stmts: vec![Stmt::Return(ReturnStmt {
                    span: DUMMY_SP,
                    arg: Some(expr.clone()),
                })],
            },
            _ => panic!("unknown BlockStmtOrExpr variant (AST node newer than this plugin)"),
        }
    }
}
struct HasJSX {
    found: bool,
}
impl Visit for HasJSX {
    fn visit_jsx_element(&mut self, _: &JSXElement) {
        self.found = true;
    }
    fn visit_jsx_fragment(&mut self, _: &JSXFragment) {
        self.found = true;
    }
}

fn has_jsx<N>(n: &N) -> bool
where
    N: VisitWith<HasJSX>,
{
    let mut v = HasJSX { found: false };
    n.visit_children_with(&mut v);
    v.found
}

/// Finds a `useReactive()` call in a function's own body. Nested functions are
/// not searched: a hook can only be called by the function it belongs to, so a
/// call inside one belongs to an inner component or callback.
struct CallsUseReactive {
    found: bool,
}
impl Visit for CallsUseReactive {
    fn visit_call_expr(&mut self, n: &CallExpr) {
        if let Callee::Expr(callee) = &n.callee
            && let Expr::Ident(ident) = callee.unwrap_parens()
            && ident.sym == *"useReactive"
        {
            self.found = true;
            return;
        }
        n.visit_children_with(self);
    }
    fn visit_function(&mut self, _: &Function) {}
    fn visit_arrow_expr(&mut self, _: &ArrowExpr) {}
    fn visit_class(&mut self, _: &Class) {}
}

/// Visits the children of the function itself, so the overrides above only
/// skip functions nested inside it.
fn calls_use_reactive<N>(n: &N) -> bool
where
    N: VisitWith<CallsUseReactive>,
{
    let mut v = CallsUseReactive { found: false };
    n.visit_children_with(&mut v);
    v.found
}

pub trait Detectable {
    fn has_jsx(&self) -> bool;
    /// A component that calls `useReactive()` (`@rx-controls/react`) tracks
    /// its reads through its own `ReadContext`, so `useComponentTracking()`
    /// would only add a hook that never subscribes anything.
    fn calls_use_reactive(&self) -> bool;
}

impl Detectable for FunctionLike<'_> {
    fn has_jsx(&self) -> bool {
        match self {
            FunctionLike::Arrow(arrow_expr) => has_jsx(*arrow_expr),
            FunctionLike::Fn(fn_expr) => has_jsx(*fn_expr),
        }
    }
    fn calls_use_reactive(&self) -> bool {
        match self {
            FunctionLike::Arrow(arrow_expr) => calls_use_reactive(*arrow_expr),
            FunctionLike::Fn(fn_expr) => calls_use_reactive(&fn_expr.function),
        }
    }
}
impl Detectable for FnDecl {
    fn has_jsx(&self) -> bool {
        has_jsx(&self.function)
    }
    fn calls_use_reactive(&self) -> bool {
        calls_use_reactive(&*self.function)
    }
}
impl Detectable for FnExpr {
    fn has_jsx(&self) -> bool {
        has_jsx(&self.function)
    }
    fn calls_use_reactive(&self) -> bool {
        calls_use_reactive(&*self.function)
    }
}
impl Detectable for Function {
    fn has_jsx(&self) -> bool {
        has_jsx(self)
    }
    fn calls_use_reactive(&self) -> bool {
        calls_use_reactive(self)
    }
}

pub fn add_import(ident: Ident, source: Str, source_member_ident: Option<Ident>) -> ImportDecl {
    ImportDecl {
        span: DUMMY_SP,
        phase: ImportPhase::Evaluation,
        specifiers: vec![if let Some(source_member_ident) = source_member_ident {
            ImportSpecifier::Named(ImportNamedSpecifier {
                span: DUMMY_SP,
                local: ident,
                is_type_only: false,
                imported: Some(ModuleExportName::Ident(source_member_ident)),
            })
        } else {
            ImportSpecifier::Default(ImportDefaultSpecifier {
                span: DUMMY_SP,
                local: ident,
            })
        }],
        src: source.into(),
        type_only: false,
        with: None,
    }
}

pub(crate) trait MarkExt {
    fn to_syntax_context(&self) -> SyntaxContext;
}

impl MarkExt for Mark {
    fn to_syntax_context(&self) -> SyntaxContext {
        SyntaxContext::empty().apply_mark(*self)
    }
}

pub fn add_require(
    ident: Ident,
    source: Str,
    source_member_ident: Option<Ident>,
    ctxt: SyntaxContext,
) -> Stmt {
    Stmt::Decl(Decl::Var(Box::new(VarDecl {
        ctxt: ctxt,
        span: DUMMY_SP,
        kind: VarDeclKind::Var,
        declare: false,
        decls: vec![VarDeclarator {
            definite: false,
            span: DUMMY_SP,
            name: Pat::Ident(BindingIdent {
                id: ident,
                type_ann: None,
            }),
            init: {
                let import_call = Expr::Call(CallExpr {
                    ctxt: ctxt,
                    span: DUMMY_SP,
                    type_args: None,
                    callee: Callee::Expr(Box::new(Expr::Ident(Ident {
                        ctxt: ctxt,
                        span: DUMMY_SP,
                        sym: "require".into(),
                        optional: false,
                    }))),
                    args: vec![ExprOrSpread {
                        spread: None,
                        expr: Box::new(Expr::Lit(Lit::Str(source))),
                    }],
                });

                if let Some(source_member_ident) = source_member_ident {
                    Some(Box::new(Expr::Member(MemberExpr {
                        span: DUMMY_SP,
                        obj: Box::new(import_call),
                        prop: MemberProp::Ident(source_member_ident.into()),
                    })))
                } else {
                    Some(Box::new(import_call))
                }
            },
        }],
    })))
}

// swc_core's own `Spanned` trait covers every AST node (including the
// cfg(swc_ast_unknown) `Unknown` variants), exposed here under the old name.
pub trait Spanned {
    fn get_span(&self) -> Span;
}

impl<T> Spanned for T
where
    T: swc_core::common::Spanned,
{
    fn get_span(&self) -> Span {
        self.span()
    }
}
