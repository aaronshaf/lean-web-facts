import EcmaEngine.KernelProgram
import Facts.Ground
import Facts.Step

/-!
Two programs have other global variables, so their global objects have other properties. That is one object here, of which nothing is said under these names. A step that asks for another
name goes on, and what it does is so for both. One that asks for such a name, or for all names, is refused (spec 025 FR2).
-/

namespace Example.Unsaid

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest Facts

/-- JavaScript in one engine. -/
abbrev Js : Model := EcmaEngine.model .v8

/-- The global object, with one variable that both programs have. -/
def global : Ref × Js.Store :=
  let (o, σ) := Js.alloc Js.empty n%"Object" []
  (o, Js.setProp σ o (.str (Js.strLit u%"count")) (.data ⟨.bool true, rfl⟩ true true true))

/-- Nothing is said of the variable `helper`: one of the programs may have it, or both, with any value. -/
def names : Ref → Option (Js.Str → Bool) := fun r => match Nat.beq r global.1 with
  | true => some fun s => Js.strIs s (Js.strLit u%"helper")
  | false => none

/-- What an algorithm returns in a run of which this is known, and the store that it leaves. There is none where the run is refused. -/
def returned (K : Knowledge Js.toSorts) (alg : AlgId) (args : List (Value Js)) : Option (Value Js × Js.Store) :=
  match activate es2026 alg args global.2 with
  | .ok (frame, σ) => go 100 ⟨[frame], [], 0, σ, (), 0⟩
  | .error _ => none
where
  go : Nat → Config Js host → Option (Value Js × Js.Store)
    | 0, _ => none
    | n + 1, c => match K.step es2026 host c with
      | .next c => go n c
      | .done v c => some (v, c.store)
      | _ => none

/-- Whether a run goes on that asks for a property by its name. -/
def asksFor (K : Knowledge Js.toSorts) (name : Utf16) : Bool := (returned K n%"OrdinaryGetOwnProperty" [.obj global.1, .str (Js.strLit name)]).isSome

#guard asksFor (.allBut names) u%"count"
#guard asksFor (.allBut names) u%"other"
#guard !asksFor (.allBut names) u%"helper"
#guard asksFor .nothing u%"helper"

/-- Whether a run goes on that asks for all names. -/
def asksForAll (K : Knowledge Js.toSorts) : Bool := (returned K n%"OrdinaryOwnPropertyKeys" [.obj global.1]).isSome

#guard !asksForAll (.allBut names)
#guard asksForAll .nothing

/-- Whatever one of the programs has under that name, its store is the one of the run above. So what goes on there goes on alike in both. -/
theorem filled (p : Property sorts) : Exact.Filled (Filling.allBut names) global.2 (global.2.setProp global.1 (.str (Js.strLit u%"helper")) p) :=
  (Exact.Filled.allBut names global.2).setPropRight (r := global.1) (s := Js.strLit u%"helper") (by decide +kernel) p rfl

end Example.Unsaid
