import Facts.Syntax.Print
import Facts.Syntax.Read
import Facts.Syntax.Walk

/-!
# Reading, changing and printing a program

What the README shows of the typed syntax tree. The build runs it.
-/

open Facts Facts.Syntax

/-- The tree of a script. -/
def read (text : String) : Except String Script := do
  let src := Source.ofString text
  match parseScript src with
  | .error e => .error (reprStr e)
  | .ok tree => viewOf src tree

/-- Each product of two numbers as one number. -/
def multiplied : Script → Script := mapped fun
  | .binary .mul (.num x) (.num y) => .num (x * y)
  | e => e

def example_ : Except String Script := read "var answer = ( 6 * 7 ) ;  // the answer\nprint( answer ) ;"

#guard (example_.map fun p => Source.toText (print p)).toOption == some "var answer=6*7;print(answer)"

#guard (example_.map fun p => Source.toText (print (multiplied p))).toOption == some "var answer=42;print(answer)"

/-- The functions that a script calls by their names. -/
def calls (p : Script) : Array String := gathered (fun | .call (.name f) _ _ => [f] | _ => []) p

#guard ((read "f(x => g(x) + 1); new h; o.k()").map calls).toOption == some #["f", "g"]
