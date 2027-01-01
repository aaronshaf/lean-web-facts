import EcmaEngine.KernelProgram
import Facts.Step

/-!
A call goes on although the function's [[Environment]] is hidden: NewFunctionEnvironment (§9.1.2.4) puts it into the new Environment Record, and nobody looks at it on the way
(spec 025 FR2).
-/

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest Facts

/-- JavaScript in one engine. -/
abbrev Js : Model := EcmaEngine.model .v8

/-- A run where each mark hides something. -/
def onlyMarks : Knowledge Js.toSorts := { shape := fun _ => none, make := fun _ _ => none }

/-- What an algorithm returns in such a run, and the store that it leaves. There is none where the run is refused. -/
def returned (alg : AlgId) (args : List (Value Js)) (σ : Js.Store) : Option (Value Js × Js.Store) :=
  match activate es2026 alg args σ with
  | .ok (frame, σ) => go 100 ⟨[frame], [], 0, σ, (), 0⟩
  | .error _ => none
where
  go : Nat → Config Js host → Option (Value Js × Js.Store)
    | 0, _ => none
    | n + 1, c => match onlyMarks.step es2026 host c with
      | .next c => go n c
      | .done v c => some (v, c.store)
      | _ => none

/-- A function with this [[Environment]] and this [[ThisMode]]. -/
def function (environment mode : Value Js) : Ref × Js.Store :=
  Js.alloc Js.empty n%"ECMAScript function object" [(n%"ThisMode", mode), (n%"Environment", environment)]

/-- Which mark the [[OuterEnv]] is of the Environment Record that a call of the function makes. -/
def outer (function : Ref × Js.Store) : Option Nat :=
  match returned n%"NewFunctionEnvironment" [.obj function.1, .undefined] function.2 with
  | some (.record made, σ) => match Js.field σ made n%"OuterEnv" with
    | .real x => marked x
    | _ => none
  | _ => none

#guard outer (function (mark 7) (.enum n%"strict")) == some 7

-- The steps look at [[ThisMode]], so a run is refused where that is hidden.
#guard outer (function (mark 7) (mark 8)) == none
