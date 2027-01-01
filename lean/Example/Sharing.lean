import EcmaEngine.KernelProgram
import Facts.Ground
import Facts.Sharing
import Facts.Step

/-!
One program makes an object each time. Another one keeps the first and takes it again, since the contents are the same. So two objects here are one there. Reading goes on, whichever one
is asked. A step that changes one of them is refused, since the other program would change both, and so is one that asks whether they are the same one (spec 025 FR2).
-/

namespace Example.Sharing

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest Facts

/-- JavaScript in one engine. -/
abbrev Js : Model := EcmaEngine.model .v8

/-- One more object, with one property. -/
def make (σ : Js.Store) : Ref × Js.Store :=
  let (o, σ) := Js.alloc σ n%"Object" []
  (o, Js.setProp σ o (.str (Js.strLit u%"count")) (.data ⟨.bool true, rfl⟩ true true true))

/-- An object that is there from the beginning, and then the first one of those. -/
def first : Ref × Js.Store := make (make Js.empty).2
/-- The same again, which only one of the programs makes. -/
def second : Ref × Js.Store := make first.2

/-- The two that are one in the other program. -/
def both (r : Nat) : Bool := Nat.beq r first.1 || Nat.beq r second.1

/-- The second one is where the first one is. -/
theorem can : Filling.same.CanShare (S := sorts) first.2.size second.2.size first.2.size (fun _ => first.1) both where
  more := by decide +kernel
  old _ h := h
  new _ _ _ := by decide +kernel
  stays _ h := by cases h
  apart a b lt hb hb' e := by
    have hn : first.2.size = 2 := by decide +kernel
    have hm : second.2.size = 3 := by decide +kernel
    have hf : first.1 = 1 := by decide +kernel
    obtain rfl : b = 2 := by omega
    have e : a = first.1 := (sharedAddr_old (show a < first.2.size by omega)).symm.trans e
    rw [e]
    exact ⟨by decide +kernel, by decide +kernel⟩

/-- The store of the program that makes another object is the one of the program that doesn't, with the two of them at one address. So what goes on below goes on alike in both. -/
theorem filled : Exact.Filled (Filling.same.sharing can) second.2 first.2 := by
  have no_symbol : ∀ r : Nat, r < second.2.size → ∀ c, second.2.cell? r = some c → ∀ p ∈ c.props.toList, (Filling.same.sharing can).sharesKey p.1 = false := by decide +kernel
  have fits : ((List.range second.2.size).all fun r => Exact.atFits (Filling.same.sharing can) r (second.2.cell? r) (first.2.cell? ((Filling.same.sharing can).addr r))) = true := by
    decide +kernel
  refine .of_sharing can fun r hr => ?_
  have h := List.all_eq_true.1 fits r (List.mem_range.2 hr)
  have hk := no_symbol r hr
  revert h hk
  cases second.2.cell? r <;> cases first.2.cell? ((Filling.same.sharing can).addr r) <;> intro h hk <;> first
    | exact .none
    | exact .some (Exact.cellFits_spec (hk _ rfl) h)
    | cases h

/-- What is known: two cells are one in the other program. -/
def known : Knowledge Js.toSorts := { Knowledge.nothing with shared := some both }

/-- Whether an algorithm returns in a run of which this is known. It doesn't where the run is refused. -/
def returns (K : Knowledge Js.toSorts) (alg : AlgId) (args : List (Value Js)) : Bool :=
  match activate es2026 alg args second.2 with
  | .ok (frame, σ) => go 100 ⟨[frame], [], 0, σ, (), 0⟩
  | .error _ => false
where
  go : Nat → Config Js host → Bool
    | 0, _ => false
    | n + 1, c => match K.step es2026 host c with
      | .next c => go n c
      | .done _ _ => true
      | _ => false

/-- The name of the property. -/
def count : Value Js := .str (Js.strLit u%"count")

-- Both can be read.
#guard returns known n%"OrdinaryGetOwnProperty" [.obj second.1, count]
#guard returns known n%"OrdinaryGetOwnProperty" [.obj first.1, count]

-- None of them can change. Any other object can.
#guard !returns known n%"OrdinaryDelete" [.obj second.1, count]
#guard !returns known n%"OrdinaryDelete" [.obj first.1, count]
#guard returns .nothing n%"OrdinaryDelete" [.obj second.1, count]

-- Whether they are the same isn't answered. Each one is itself, and no other one is one of them.
#guard !returns known n%"SameValue" [.obj first.1, .obj second.1]
#guard returns known n%"SameValue" [.obj second.1, .obj second.1]
#guard returns known n%"SameValue" [.obj second.1, .obj 0]
#guard returns .nothing n%"SameValue" [.obj first.1, .obj second.1]

end Example.Sharing
