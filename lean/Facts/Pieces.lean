import Facts.Alone
import Facts.Step

/-!
# A call with unknowns that is run alone

A sort calls its comparison, and `map` its function, again and again, from activations that nobody has to know. Such a call can be run alone, without what is below it and without a
host (`Facts.Alone`), also where something is unknown. When it ends there with a value, the real run ends it alike, whatever values the unknowns have, wherever its cells are, and with
any activations below that make no difference (`quiet`, spec 025 FR5). It asks for no choice, and the real host keeps what it kept.
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model}

/-- What a call gives that is run alone, if it ends within `n` steps, and the store that it leaves. Nobody may look for garbage, since what is below could hold some of it. -/
def Knowledge.ends (K : Knowledge M.toSorts) (P : Machine.Program) : (n : Nat) → Config M nobody → Option (Value M × List Ref × M.Store)
  | 0, _ => none
  | n + 1, c => match nextAsks P c .garbage with
    | true => none
    | false => match K.step P nobody c with
      | .next c => K.ends P n c
      | .done v c => some (v, c.context, c.store)
      | _ => none

variable {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {P : Machine.Program} {H : HostOps M}

/-- The real host keeps what it keeps, and both runs take one step for one. -/
def Still {State : Type} (j : Nat) (h : State) (k k' : Nat) (_ : Unit) (t : State) : Prop := k' = k + j ∧ t = h

theorem still_goes (nb : F.both = false) (j : Nat) (h : H.State) : HostGoes nobody H (fun _ _ _ _ => True) F R (Still j h) :=
  fun _ _ _ _ => .stop fun both => Bool.noConfusion (both.symm.trans nb)

/-- spec 025 FR5: where a call ends that is run alone, the real run comes to its end as well, with the value that it has there. The activation below it gets that in its local. -/
theorem ends_sound (hs : Fills M F R) (hF : F.Knows K) (nb : F.both = false) {a : AlgId} {pc : Nat} {L : Locals M} {dst : Nat} {below : List (Frame M.toSorts)}
    (hq : quiet P (.alg a pc L dst :: below) = true) (h : H.State) (j : Nat) : ∀ {n : Nat} {c : Config M nobody} {d : Config M H} {v : Value M} {cx : List Ref} {σ : M.Store},
    K.ends P n c = some (v, cx, σ) → Under F R (Still j h) c d →
    ∃ k τ, R σ τ ∧ ∀ m cs, run (k + m) P H (d.over (.alg a pc L dst :: below)) cs =
      run m P H ⟨.alg a pc (setLocal L (returnsTo d.frames 0) (F.val v)) dst :: below, cx.map F.addr, d.agent, τ, h, d.steps + k⟩ cs
  | 0, _, _, _, _, _, he, _ => by cases he
  | n + 1, c, d, v, cx, σ, he, hu => by
    unfold Knowledge.ends at he
    split at he
    · cases he
    next no =>
    have goes := step_goes P hs hF (still_goes nb j h) (fun ⟨e, e'⟩ => ⟨by omega, e'⟩) hu fun both => Bool.noConfusion (both.symm.trans nb)
    -- the real step asks what the other one does, since it is the same instruction
    have asks (q : Asked) : nextAsks P d q = nextAsks P c q := by
      unfold nextAsks
      rw [hu.frames]
      cases c.frames with
      | nil => rfl
      | cons f _ => cases f <;> rfl
    have over := step_over (c := d) (below := .alg a pc L dst :: below) fun q hq' => quiet_about hq q fun e => by subst e; rw [asks, no] at hq'; cases hq'
    split at he
    · next c' hc =>
      obtain ⟨d', hd, hu'⟩ := goes.next _ hc
      rw [hd] at over
      generalize hy : step P H (d.over (.alg a pc L dst :: below)) = y at over
      cases over with
      | next same =>
      obtain ⟨k, τ, hR, rest⟩ := ends_sound hs hF nb hq h j he hu'
      obtain ⟨hk, _⟩ := hu.host
      obtain ⟨hk', _⟩ := hu'.host
      obtain ⟨agent, hstep⟩ : d'.agent = d.agent ∧ d'.steps = d.steps + 1 := by have := counted_step P d; rwa [hd] at this
      refine ⟨k + 1, τ, hR, fun m cs => ?_⟩
      rw [show k + 1 + m = k + m + 1 by omega]
      have one : run (k + m + 1) P H (d.over (.alg a pc L dst :: below)) cs = run (k + m) P H (d'.over (.alg a pc L dst :: below)) cs := by
        simp only [run, hy]
      rw [one, rest, same, agent, hstep, show d.steps + 1 + k = d.steps + (k + 1) by omega]
    · next v' c' hc =>
      cases he
      obtain ⟨d', hd, hu'⟩ := goes.done _ _ hc
      rw [hd] at over
      generalize hy : step P H (d.over (.alg a pc L dst :: below)) = y at over
      cases over
      obtain ⟨agent, hstep⟩ : d'.agent = d.agent ∧ d'.steps = d.steps + 1 := by have := counted_step P d; rwa [hd] at this
      refine ⟨1, d'.store, hu'.store, fun m cs => ?_⟩
      rw [Nat.add_comm 1 m]
      simp only [run, hy, returnValue, deliver, hu'.context, agent, hstep, hu'.host.2]
    · cases he

end Facts
