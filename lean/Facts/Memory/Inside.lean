import Facts.Memory.Steps

/-!
# No step gets further than what is there

`came` (spec 026 FR2): when nothing leads out of some objects, and the activations, the contexts and the host have only these, then a step changes no other object, and after it only these and new
ones can be got to.
-/

namespace Facts.Memory

open Ecma Ecma.Machine

section
variable {M : Model}

/-- What the implementation answers changes only what it was given, and has nothing else in it but what is new. -/
def AnswersInside (M : Model) : Prop := ∀ {T : Ref → Prop} {σ τ : M.Store} {what : Name} {args : List (Value M)} {v : Value M}, Shut T σ → (∀ t ∈ Holds.refs args, T t) →
  M.implementation what args σ = some (.ok (v, τ)) → Touches T σ τ ∧ ∀ t ∈ v.refs, AndNew T σ τ t

variable {T : Ref → Prop} {σ τ υ : M.Store}

/-- What could be got to still can be when no object goes away. -/
theorem AndNew.later (h : ∀ r, Has τ r → Has υ r) {t : Ref} (ht : AndNew T σ τ t) : AndNew T σ υ t := ht.imp id fun hn => ⟨hn.1, h t hn.2⟩

/-- What somebody can get to who has only these objects at first. -/
def Reach.from (hM : CellLaws M) (hA : AnswersInside M) (T : Ref → Prop) (σ₀ : M.Store) : Reach M where
  laws := hM
  Good := Touches T σ₀
  Has := AndNew T σ₀
  cell hσ hr hx := hσ.cells hr hx
  alloc {σ k fs} hσ hf := by
    have h := Touches.alloc hM (k := k) hσ.shut hf
    have hn := has_alloc hM σ k fs
    exact ⟨hσ.trans h, .inr ⟨fun hr => hn.1 (hσ.has _ hr), hn.2⟩, fun _ => .later h.has⟩
  change hσ hr hf hτ :=
    have h := Touches.change hσ.shut hr hf hτ
    ⟨hσ.trans h, fun _ => .later h.has⟩
  answers hσ ha h := by
    have h := hA hσ.shut ha h
    exact ⟨hσ.trans h.1, fun _ => .later h.1.has, fun t ht => andNew_trans (T := T) hσ.has h.1.has ▸ h.2 t ht⟩

variable {H : HostOps M} [Holds H.State]

/-- spec 026 FR2: a step gets only to what was there and to what is new, and changes nothing else. -/
theorem came (hM : CellLaws M) (hA : AnswersInside M) (hH : Reach.HostKeeps H) {P : Machine.Program} {c : Config M H} (hf : ∀ r ∈ Holds.refs c.frames, T r) (hs : Shut T c.store)
    (hw : (world c).Has T) : Came T c (Machine.step P H c) := by
  have self : ∀ {r}, T r → AndNew T c.store c.store r := .inl
  have h := Reach.step_ends (G := .from hM hA T c.store) (P := P) hH ⟨.refl hs, fun r hr => self (hf r hr), fun r hr => self (hw.context r hr), self hw.agent, fun r hr => self (hw.host r hr)⟩
  have all {d : Config M H} (hd : (Reach.from hM hA T c.store).Fine d) : (∀ r ∈ Holds.refs d.frames, AndNew T c.store d.store r) ∧ Stays T (world c) (world d) :=
    ⟨hd.frames, hd.good, hd.context, hd.agent, hd.host⟩
  revert h
  cases Machine.step P H c with
  | next d => exact fun h => all h.1
  | needs _ k => exact fun h x d hx => all (h x d hx).1
  | done v d => exact fun h => ⟨h.2.2, (all h.1).2⟩
  | stop => exact fun _ => trivial

end

end Facts.Memory
