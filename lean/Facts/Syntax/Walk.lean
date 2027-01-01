import Facts.Syntax.Tree

/-!
# Every expression of a program

`mapped` changes each expression, and `gathered` collects something from each, wherever they stand: in functions, in classes, in the default of a parameter. What is assigned or
bound is no expression that is evaluated, so a name there is left alone. For anything else there is `Facts.Syntax.Visit`, which goes one level deep.
-/

namespace Facts.Syntax

mutual
partial def mapVisit (f : Expr → Expr) : Visit Id where
  expr := mapExpr f
  stmt s := (mapVisit f).inStmt s
  stmts ss := ss.map (mapVisit f).inStmt
  target
    | .name x => .name x
    | e => (mapVisit f).inExpr e
partial def mapExpr (f : Expr → Expr) (e : Expr) : Expr := f ((mapVisit f).inExpr e)
end

/-- A script with every expression changed, those inside of others first. -/
def mapped (f : Expr → Expr) (ss : Script) : Script := ss.map (mapVisit f).inStmt

mutual
partial def gatherVisit {α : Type} (f : Expr → List α) : Visit (StateM (Array α)) where
  expr := gatherExpr f
  stmt s := (gatherVisit f).inStmt s
  stmts ss := ss.mapM (gatherVisit f).inStmt
  target
    | .name x => pure (.name x)
    | e => (gatherVisit f).inExpr e
partial def gatherExpr {α : Type} (f : Expr → List α) (e : Expr) : StateM (Array α) Expr := do
  modify (· ++ (f e).toArray)
  (gatherVisit f).inExpr e
end

/-- What is found in the expressions of a script, in the order of the text, the outer ones first. -/
def gathered {α : Type} (f : Expr → List α) (ss : Script) : Array α := ((ss.forM fun s => discard ((gatherVisit f).inStmt s)).run #[]).2

end Facts.Syntax
