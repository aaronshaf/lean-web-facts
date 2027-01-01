import Facts.Answers
import Facts.Memory.Answers

/-!
# What a run with unknowns doesn't name stays as it is

A run with unknowns stands for real ones, and those can have cells of which it says nothing: no cell of its own is there. No step of the real run changes one of these, while both go along. So a
real run can keep something of its own there, such as the variables of a function that the run with unknowns has as an unknown (spec 026 FR6).
-/

namespace Facts.Memory

open Ecma Ecma.Machine

section
variable {M : Model}

/-- What the implementation answers leaves each cell as it was. It can make new ones. -/
def AnswersAdd (M : Model) : Prop := ∀ {σ τ : M.Store} {what : Name} {args : List (Value M)} {v : Value M}, M.implementation what args σ = some (.ok (v, τ)) →
  ∀ r, Has σ r → Has τ r ∧ cellAt τ r = cellAt σ r

/-- No cell of the run with unknowns is at this address. -/
def Unnamed (F : Filling M.toSorts) (r : Ref) : Prop := ∀ a, F.addr a ≠ r

/-- `R` holds, and where no cell of `σ` is, `τ` has what was in `τ₀`. -/
structure Kept (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) (τ₀ σ τ : M.Store) : Prop where
  filled : R σ τ
  kept : ∀ r, Has τ₀ r → Unnamed F r → Has τ r ∧ cellAt τ r = cellAt τ₀ r

variable {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {τ₀ σ σ' τ τ' : M.Store}

theorem Kept.refl (h : R σ τ) : Kept F R τ σ τ := ⟨h, fun _ hr _ => ⟨hr, rfl⟩⟩

theorem Kept.trans {τ₁ : M.Store} (h : Kept F R τ₀ σ τ₁) (h' : Kept F R τ₁ σ' τ) : Kept F R τ₀ σ' τ :=
  ⟨h'.filled, fun r hr hn => have h := h.kept r hr hn; have h' := h'.kept r h.1 hn; ⟨h'.1, h'.2.trans h.2⟩⟩

/-- Only a cell that is named is another one now. -/
theorem Kept.change (h : Kept F R τ₀ σ τ) {g : Cell M → Cell M} {r : Ref} (hc : Changes τ τ' (F.addr r) g) (hf : R σ' τ') : Kept F R τ₀ σ' τ' :=
  ⟨hf, fun t ht hn => by
    have h := h.kept t ht hn
    exact ⟨by unfold Has; rw [hc.next]; exact h.1, by rw [hc.cells, ite_eq_right fun e => hn r e.symm]; exact h.2⟩⟩

theorem Kept.alloc (hM : CellLaws M) (h : Kept F R τ₀ σ τ) {k : Name} {fs : List (Name × Value M)} (hf : R σ' (M.alloc τ k fs).2) : Kept F R τ₀ σ' (M.alloc τ k fs).2 :=
  ⟨hf, fun t ht hn => by
    have h := h.kept t ht hn
    exact ⟨by unfold Has; rw [hM.next_alloc]; exact Nat.lt_succ_of_lt h.1, by rw [hM.alloc, ite_eq_right (Nat.ne_of_lt h.1)]; exact h.2⟩⟩

/-- spec 026 FR6: every operation of a store keeps what isn't named. -/
theorem kept_fills (hM : CellLaws M) (hA : AnswersAdd M) (h : Fills M F R) (τ₀ : M.Store) : Fills M F (Kept F R τ₀) where
  kind r hR := h.kind r hR.filled
  field r f hR := h.field r f hR.filled
  fields r hR := h.fields r hR.filled
  elems r hR := h.elems r hR.filled
  prop r k hR := h.prop r k hR.filled
  propKeys r hR := h.propKeys r hR.filled
  props r hR := h.props r hR.filled
  binding r n hR := h.binding r n hR.filled
  bindings r hR := h.bindings r hR.filled
  suspended r hR := h.suspended r hR.filled
  alloc_ref k fs hR := h.alloc_ref k fs hR.filled
  alloc k fs hR := hR.alloc hM (h.alloc k fs hR.filled)
  alloc_alone k fs hR := h.alloc_alone k fs hR.filled
  setField r f v hR ha := hR.change (hM.setField ..) (h.setField r f v hR.filled ha)
  setElems r vs hR ha := hR.change (hM.setElems ..) (h.setElems r vs hR.filled ha)
  extend r other vs hR ha := hR.change (hM.extend ..) (h.extend r other vs hR.filled ha)
  setElem r i v hR ha := hR.change (hM.setElem ..) (h.setElem r i v hR.filled ha)
  push r v hR ha := hR.change (hM.push ..) (h.push r v hR.filled ha)
  removeFirst r hR ha := hR.change (hM.removeFirst ..) (h.removeFirst r hR.filled ha)
  setProp r k p hR ha hk := have ⟨_, _, hc⟩ := hM.setProp _ (F.addr r) (F.key k) (F.property p); hR.change hc (h.setProp r k p hR.filled ha hk)
  removeProp r k hR ha := have ⟨_, _, hc⟩ := hM.removeProp _ (F.addr r) (F.key k); hR.change hc (h.removeProp r k hR.filled ha)
  setBinding r n b hR ha := have ⟨_, _, hc⟩ := hM.setBinding _ (F.addr r) n (F.binding b); hR.change hc (h.setBinding r n b hR.filled ha)
  removeBinding r n hR ha := have ⟨_, _, hc⟩ := hM.removeBinding _ (F.addr r) n; hR.change hc (h.removeBinding r n hR.filled ha)
  setSuspended r fs hR ha := hR.change (hM.setSuspended ..) (h.setSuspended r fs hR.filled ha)
  implementation {σ τ} what args hR hk hr := by
    have hx := h.implementation what args hR.filled hk hr
    have adds : ∀ {v τ'}, M.implementation what (args.map F.val) τ = some (.ok (v, τ')) → ∀ r, Has τ r → Has τ' r ∧ cellAt τ' r = cellAt τ r := hA
    revert hx adds
    generalize M.implementation what args σ = x, M.implementation what (args.map F.val) τ = y
    intro hx adds
    cases hx with
    | none => exact .none
    | error => exact .error
    | ok hf => exact .ok ⟨hf, fun r hr hn => have h := hR.kept r hr hn; have h' := adds rfl r h.1; ⟨h'.1, h'.2.trans h.2⟩⟩

end

open EcmaEngine

/-- lean-web's answers add Records and Lists, and change nothing. -/
theorem answers_add (p : Profile) (answers : Answers) [h : Own answers] : AnswersAdd (withAnswers p answers) := fun {σ τ what args v} hv r hr => by
  have h₁ := h.own p answers (T := fun _ => False) (σ := σ) what args nofun
  have h₂ := calendars_own.own p answers (T := fun _ => False) (σ := σ) what args nofun
  change (match answers what args σ with | some answer => some answer | none => Calendars.answer what args σ) = some (.ok (v, τ)) at hv
  cases ha : answers what args σ with
  | some x => rw [ha] at hv h₁; have h := (h₁ v τ hv).1; exact ⟨h.has r hr, h.others r hr id⟩
  | none => rw [ha] at hv; have h := (h₂ v τ hv).1; exact ⟨h.has r hr, h.others r hr id⟩

end Facts.Memory
