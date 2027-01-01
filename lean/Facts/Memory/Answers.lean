import Facts.Memory.Exact
import Facts.Memory.Inside
import Intl.Zones.Profiles

/-!
# What an implementation answers has nothing of others in it

The answers about calendars and time zones are numbers, names, and new Records and Lists with such values (spec 026 FR2).
-/

namespace Facts.Memory

open Ecma Ecma.Machine EcmaEngine

variable {p : Profile} {answers : Answers} {T : Ref → Prop} {σ : Store}

/-- An answer, if there is one, changes only the objects of `T`, and has only these and new ones in it. -/
def Answered (p : Profile) (answers : Answers) (T : Ref → Prop) (σ : Store) (x : Option (Except Name (Val sorts × Store))) : Prop :=
  ∀ v τ, x = some (.ok (v, τ)) → Touches (M := withAnswers p answers) T σ τ ∧ ∀ t ∈ v.refs, AndNew (M := withAnswers p answers) T σ τ t

/-- Answers that have nothing of others in them, whatever the model answers beside. -/
class Own (answers : Answers) : Prop where
  own : ∀ (p : Profile) (others : Answers) {T : Ref → Prop} {σ : Store} (what : Name) (args : List (Val sorts)), Shut (M := withAnswers p others) T σ →
    Answered p others T σ (answers what args σ)

theorem Answered.none : Answered p answers T σ none := fun _ _ h => nomatch h

theorem Answered.error {what : Name} : Answered p answers T σ (some (.error what)) := fun _ _ h => nomatch h

theorem Answered.same (hs : Shut (M := withAnswers p answers) T σ) {v : Val sorts} (hv : v.refs = []) : Answered p answers T σ (some (.ok (v, σ))) := fun _ _ h => by
  cases h; exact ⟨.refl hs, fun t ht => by rw [hv] at ht; cases ht⟩

theorem Answered.ite {c : Prop} [Decidable c] {x y : Option (Except Name (Val sorts × Store))} (hx : Answered p answers T σ x) (hy : Answered p answers T σ y) :
    Answered p answers T σ (if c then x else y) := by split <;> assumption

theorem Answered.bind {α : Type} {o : Option α} {f : α → Option (Except Name (Val sorts × Store))} (hf : ∀ a, Answered p answers T σ (f a)) : Answered p answers T σ (o.bind f) := by
  cases o with
  | none => exact .none
  | some a => exact hf a

theorem no_refs {M : Model} {fs : List (Name × Value M)} (h : ∀ q ∈ fs, q.2.refs = []) : ∀ t ∈ Holds.refs fs, False := fun t ht => by
  obtain ⟨q, hq, ht⟩ := List.mem_flatMap.1 ht
  have : t ∈ q.2.refs := ht
  rw [h q hq] at this; cases this

theorem present_refs {M : Model} {fs : List (Name × Value M)} : ∀ t ∈ Holds.refs (present fs), t ∈ Holds.refs fs := by
  induction fs with
  | nil => exact fun _ h => h
  | cons q fs ih =>
    obtain ⟨f, v⟩ := q
    intro t ht
    rw [present] at ht
    split at ht
    · exact List.mem_append_right _ (ih t ht)
    · rcases List.mem_append.1 ht with ht | ht
      · exact List.mem_append_left _ ht
      · exact List.mem_append_right _ (ih t ht)

/-- A new Record without an address in it. -/
theorem Answered.alloc (hs : Shut (M := withAnswers p answers) T σ) {k : Name} {fs : List (Name × Val sorts)} (hf : ∀ q ∈ fs, q.2.refs = []) :
    Answered p answers T σ (some (.ok (.record (σ.alloc k fs).1, (σ.alloc k fs).2))) := fun _ _ h => by
  cases h
  have hc := exact_cells p answers
  exact ⟨.alloc (M := withAnswers p answers) hc hs fun t ht => (no_refs (M := withAnswers p answers) hf t (present_refs t ht)).elim,
    fun t ht => by cases List.mem_singleton.1 ht; exact .inr (has_alloc hc σ k fs)⟩

/-! ## Calendars -/

theorem isoDate_own (hs : Shut (M := withAnswers p answers) T σ) (day : Int) : Answered p answers T σ (some (.ok (Calendars.isoDate σ day))) := by
  unfold Calendars.isoDate
  split
  exact .alloc hs (by simp [Val.refs, Val.addRefs, Calendars.math])

/-- In these fields there is no address but `w`. -/
theorem only_refs {M : Model} {w : Ref} {fs : List (Name × Value M)} (h : ∀ q ∈ fs, q.2.refs = [] ∨ q.2 = .record w) : ∀ t ∈ Holds.refs fs, t = w := fun t ht => by
  obtain ⟨q, hq, ht⟩ := List.mem_flatMap.1 ht
  have ht : t ∈ q.2.refs := ht
  rcases h q hq with h | h
  · rw [h] at ht; cases ht
  · rw [h] at ht; exact List.mem_singleton.1 ht

/-- The second Record has the first one in it. -/
theorem calendarDate_own (hs : Shut (M := withAnswers p answers) T σ) (calendar : List Nat) (C : Calendars.Rule) (day : Int) :
    Answered p answers T σ (some (.ok (Calendars.calendarDate calendar C day σ))) := by
  have hc := exact_cells p answers
  have h₁ : Touches (M := withAnswers p answers) T σ (σ.alloc n%"Year-Week Record" [(n%"Week", .undefined), (n%"Year", .undefined)]).2 :=
    .alloc (M := withAnswers p answers) hc hs fun t ht => (no_refs (M := withAnswers p answers) (fun q hq => by
      rcases List.mem_cons.1 hq with rfl | hq
      · rfl
      · cases List.mem_singleton.1 hq; rfl) t (present_refs t ht)).elim
  have week := has_alloc hc σ n%"Year-Week Record" [(n%"Week", .undefined), (n%"Year", .undefined)]
  have second (fs : List (Name × Val sorts)) (hf : ∀ q ∈ fs, q.2.refs = [] ∨ q.2 = .record (σ.alloc n%"Year-Week Record" [(n%"Week", .undefined), (n%"Year", .undefined)]).1) :
      Answered p answers T σ (some (.ok (.record ((σ.alloc n%"Year-Week Record" [(n%"Week", .undefined), (n%"Year", .undefined)]).2.alloc n%"Calendar Date Record" fs).1,
        ((σ.alloc n%"Year-Week Record" [(n%"Week", .undefined), (n%"Year", .undefined)]).2.alloc n%"Calendar Date Record" fs).2))) := fun v τ h => by
    cases h
    have h₂ := Touches.alloc (M := withAnswers p answers) hc h₁.shut (k := n%"Calendar Date Record") (fs := fs) fun t ht => by
      rw [only_refs (M := withAnswers p answers) hf t (present_refs t ht)]; exact .inr week
    refine ⟨h₁.trans h₂, fun t ht => ?_⟩
    cases List.mem_singleton.1 ht
    have hn := has_alloc hc (σ.alloc n%"Year-Week Record" [(n%"Week", .undefined), (n%"Year", .undefined)]).2 n%"Calendar Date Record" fs
    exact .inr ⟨fun h => hn.1 (h₁.has _ h), hn.2⟩
  refine second _ fun q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left; simp only; split <;> rfl
  · left; simp only; split <;> rfl
  all_goals first | exact .inl rfl | exact .inr rfl

/-- spec 026 FR2: what lean-web answers about calendars has nothing of others in it. -/
instance calendars_own : Own Calendars.answer where
  own p others {T σ} what args hs := by
    unfold Calendars.answer
    split
    · split
      · exact .none
      · (repeat' split) <;> first
          | exact .none
          | exact isoDate_own hs _
          | exact calendarDate_own hs _ _ _
          | exact .same hs (by first | rfl | (split <;> rfl))
    · exact .none

/-! ## Time zones -/

open Intl.Zones

/-- A new List of values without an address in them. -/
theorem listOf_own (hs : Shut (M := withAnswers p answers) T σ) {vs : List (Val sorts)} (hv : ∀ v ∈ vs, v.refs = []) : Answered p answers T σ (some (.ok (listOf vs σ))) := fun _ _ h => by
  have hc := exact_cells p answers
  cases h
  have hn := has_alloc hc σ n%"List" []
  have h₁ : Touches (M := withAnswers p answers) T σ (σ.alloc n%"List" []).2 := .alloc (M := withAnswers p answers) hc hs fun t ht => by cases ht
  have h₂ := Touches.setElems (M := withAnswers p answers) hc h₁.shut (vs := vs) (.inr hn) fun t ht => by
    obtain ⟨v, hv', ht⟩ := List.mem_flatMap.1 ht
    have e : v.refs = [] := hv v hv'
    have : t ∈ v.refs := ht
    exact absurd this (e ▸ List.not_mem_nil)
  exact ⟨h₁.trans h₂, fun t ht => by cases List.mem_singleton.1 ht; exact .inr ⟨hn.1, h₂.has _ hn.2⟩⟩

/-- spec 026 FR2: what an implementation with time zones answers has nothing of others in it. -/
instance zoned_own (Z : Zoned) : Own Z.answers where
  own p others {T σ} what args hs := by
    have all {α : Type} {f : α → Val sorts} (hf : ∀ a, (f a).refs = []) (as : List α) : ∀ v ∈ as.map f, v.refs = [] := fun v hv => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hv; exact hf a
    unfold Zoned.answers
    -- by the operations, in their order there
    refine .ite ?_ (.ite ?_ (.ite ?_ (.ite (.same hs rfl) (.ite (listOf_own hs (all (fun _ => rfl) _)) (.ite ?_ (.ite (.same hs rfl) (.ite (.ite .none .error) (.ite ?_ .none))))))))
    · split
      · exact .bind fun _ => .same hs rfl
      · exact .none
    · split
      · exact .bind fun _ => .bind fun _ => listOf_own hs (all (fun _ => rfl) _)
      · exact .none
    · split
      · exact .bind fun _ => .same hs (by split <;> rfl)
      · exact .none
    · split
      · exact .bind fun _ => .same hs rfl
      · exact .none
    · split
      · refine .bind fun _ => ?_
        split
        · exact .bind fun _ => listOf_own hs fun v hv => by cases List.mem_singleton.1 hv; rfl
        · exact .none
      · exact .none

/-- The same of what a profile answers about time zones. -/
instance zones_own (p : Profile) : Own (Intl.Zones.answers p) where
  own q others _ _ what args hs := by
    unfold Intl.Zones.answers
    cases ofProfile p with
    | none => exact .none
    | some Z =>
      refine .ite ?_ .none
      split
      · exact Own.own q others what args hs
      · exact .error

/-- An implementation that answers nothing. -/
instance none_own : Own fun _ _ _ => none := ⟨fun _ _ _ _ _ _ _ => .none⟩

/-- spec 026 FR2: what the exact model answers changes only what it was given. -/
theorem answers_inside (p : Profile) (answers : Answers) [h : Own answers] : AnswersInside (withAnswers p answers) := fun {T σ τ what args v} hs _ hv => by
  have h₁ := h.own p answers what args hs
  have h₂ := calendars_own.own p answers what args hs
  change (match answers what args σ with | some answer => some answer | none => Calendars.answer what args σ) = some (.ok (v, τ)) at hv
  cases ha : answers what args σ with
  | some x => rw [ha] at hv h₁; exact h₁ v τ hv
  | none => rw [ha] at hv; exact h₂ v τ hv

end Facts.Memory
