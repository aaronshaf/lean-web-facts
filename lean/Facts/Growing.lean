import Facts.Grows
import Facts.Zones

/-!
# A piece of a run that changes nothing that was there

A comparison that a sort calls, or a function that is called for each element of a list, often only makes things of its own. In a run where the cells from the beginning stay as they are
(`Filling.stays`), the real store only gets more: what was there is there unchanged, also what the run with unknowns doesn't speak of (spec 025 FR5).
-/

namespace Facts.Exact

open Ecma Ecma.Machine EcmaEngine

/-- Answers of an implementation that only make new cells. -/
class AnswersGrow (answers : Answers) : Prop where
  grows : ∀ (what : Name) (args : List (Val sorts)) (σ : Store) (v : Val sorts) (τ : Store), answers what args σ = some (.ok (v, τ)) → Grows σ τ

theorem isoDate_grows (σ : Store) (day : Int) : Grows σ (Calendars.isoDate σ day).2 := .add σ _

theorem calendarDate_grows (calendar : List Nat) (C : Calendars.Rule) (day : Int) (σ : Store) : Grows σ (Calendars.calendarDate calendar C day σ).2 := (Grows.add σ _).trans (.add _ _)

/-- spec 020 FR8: what lean-web answers about calendars changes nothing that was there. -/
instance calendars_grow : AnswersGrow Calendars.answer where
  grows what args σ v τ h := by
    unfold Calendars.answer at h
    (repeat' split at h) <;> first
      | (cases h; done)
      | (cases h; exact .refl σ)
      | (simp only [Option.some.injEq, Except.ok.injEq] at h
         have h : _ = τ := congrArg Prod.snd h
         first
           | (rw [← h]; exact isoDate_grows σ _)
           | (rw [← h]; exact calendarDate_grows _ _ _ σ)
           | (rw [← h]; split <;> first | exact isoDate_grows σ _ | exact .refl σ))

theorem listOf_grows (vs : List (Val sorts)) (σ : Store) : Grows σ (Intl.Zones.listOf vs σ).2 := (Grows.add σ _).change _ (Nat.le_refl _)

instance zoned_grow (Z : Intl.Zones.Zoned) : AnswersGrow Z.answers where
  grows what args σ v τ h := by
    have one {v v' : Val sorts} {ρ τ : Store} (h : some (Except.ok (ε := Name) (v', ρ)) = some (.ok (v, τ))) : τ = ρ := by cases h; rfl
    have bind {α : Type} {o : Option α} {f : α → Option (Except Name (Val sorts × Store))} (h : o.bind f = some (.ok (v, τ)))
        (hf : ∀ a, f a = some (.ok (v, τ)) → Grows σ τ) : Grows σ τ := by
      cases o with
      | none => cases h
      | some a => exact hf a h
    unfold Intl.Zones.Zoned.answers at h
    (repeat' split at h) <;> first
      | (cases h; done)
      | (rw [one h]; exact .refl σ)
      | (rw [one h]; exact listOf_grows _ σ)
      | exact bind h fun _ h => by rw [one h]; exact .refl σ
      | exact bind h fun _ h => bind h fun _ h => by rw [one h]; exact listOf_grows _ σ
      | exact bind h fun _ h => by cases h
      | (refine bind h fun _ h => ?_
         split at h
         · exact bind h fun _ h => by rw [one h]; exact listOf_grows _ σ
         · cases h)

/-- spec 020 FR8: what a profile answers about time zones changes nothing that was there. -/
instance zones_grow (p : Profile) : AnswersGrow (Intl.Zones.answers p) where
  grows what args σ v τ h := by
    unfold Intl.Zones.answers at h
    cases hz : Intl.Zones.ofProfile p with
    | none => simp only [hz] at h; cases h
    | some zones =>
      simp only [hz] at h
      split at h
      · cases hg : zones.get with
        | none => rw [hg] at h; cases h
        | some zones => rw [hg] at h; exact (zoned_grow _).grows what args σ v τ h
      · cases h

/-- An implementation that answers nothing. -/
instance : AnswersGrow fun _ _ _ => none := ⟨fun _ _ _ _ _ h => by cases h⟩

/-- What the exact model answers with an implementation that only makes new cells. -/
instance withAnswers_grow (p : Profile) (answers : Answers) [ha : AnswersGrow answers] : AnswersGrow (withAnswers p answers).implementation where
  grows what args σ v τ h := by
    have h : (match answers what args σ with | some answer => some answer | none => Calendars.answer what args σ) = some (.ok (v, τ)) := h
    split at h
    · next hx => exact ha.grows what args σ v τ (hx.trans h)
    · exact calendars_grow.grows what args σ v τ h

/-- `τ` is `σ` with its unknowns filled in, and has all that `first` had. -/
structure FilledFrom (first : Store) (F : Filling sorts) (σ τ : Store) : Prop where
  filled : Filled F σ τ
  grows : Grows first τ

theorem answer_grows {first τ : Store} {F : Filling sorts} {x y : Option (Except Name (Val sorts × Store))} (h : AnswerFilled F (Filled F) x y) (hR : Grows first τ)
    (grows : ∀ v τ', y = some (.ok (v, τ')) → Grows τ τ') : AnswerFilled F (FilledFrom first F) x y := by
  cases h with
  | none => exact .none
  | error => exact .error
  | ok hf => exact .ok ⟨hf, hR.trans (grows _ _ rfl)⟩

/-- spec 025 FR5: every operation of the store keeps that, when only cells that came later may change. -/
theorem fills_from (p : Profile) (answers : Answers) [AnswersFilled answers] [AnswersGrow answers] {F : Filling sorts}
    {first : Store} (later : ∀ r : Nat, F.fixed r = false → first.size ≤ (F.addr r : Nat)) : Fills (withAnswers p answers) F (FilledFrom first F) := by
  have h := fills p answers F
  have change {σ' τ : Store} {r : Nat} {f : Cell → Cell} (hR : Grows first τ) (alone : F.fixed r = false) (hf : Filled F σ' (τ.change f (F.addr r))) :
      FilledFrom first F σ' (τ.change f (F.addr r)) := ⟨hf, hR.change f (later r alone)⟩
  exact {
    kind := fun r hR => h.kind r hR.filled
    field := fun r f hR => h.field r f hR.filled
    fields := fun r hR => h.fields r hR.filled
    elems := fun r hR => h.elems r hR.filled
    prop := fun r k hR => h.prop r k hR.filled
    propKeys := fun r hR => h.propKeys r hR.filled
    props := fun r hR => h.props r hR.filled
    binding := fun r n hR => h.binding r n hR.filled
    bindings := fun r hR => h.bindings r hR.filled
    suspended := fun r hR => h.suspended r hR.filled
    alloc_ref := fun k fs hR => h.alloc_ref k fs hR.filled
    alloc := fun k fs hR => ⟨h.alloc k fs hR.filled, hR.grows.trans (.add _ _)⟩
    alloc_alone := fun k fs hR => h.alloc_alone k fs hR.filled
    setField := fun r f v hR alone => change hR.grows alone (h.setField r f v hR.filled alone)
    setElems := fun r vs hR alone => change hR.grows alone (h.setElems r vs hR.filled alone)
    extend := fun r other vs hR alone => change hR.grows alone (h.extend r other vs hR.filled alone)
    setElem := fun r i v hR alone => change hR.grows alone (h.setElem r i v hR.filled alone)
    push := fun r v hR alone => change hR.grows alone (h.push r v hR.filled alone)
    removeFirst := fun r hR alone => change hR.grows alone (h.removeFirst r hR.filled alone)
    setProp := fun r k p hR alone hk => change hR.grows alone (h.setProp r k p hR.filled alone hk)
    removeProp := fun r k hR alone => change hR.grows alone (h.removeProp r k hR.filled alone)
    setBinding := fun r n b hR alone => change hR.grows alone (h.setBinding r n b hR.filled alone)
    removeBinding := fun r n hR alone => change hR.grows alone (h.removeBinding r n hR.filled alone)
    setSuspended := fun r fs hR alone => change hR.grows alone (h.setSuspended r fs hR.filled alone)
    implementation := fun what args hR hk hr => answer_grows (h.implementation what args hR.filled hk hr) hR.grows ((withAnswers_grow p answers).grows what _ _) }

end Facts.Exact
