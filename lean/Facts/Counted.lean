import Ecma.Machine.Run

/-!
# A step is one step

Whatever a step does, the run has taken one step more after it, and its agent is the same one (spec 020 FR5).
-/

namespace Facts

open Ecma Ecma.Machine

/-- What a step gives has this agent and, when it isn't a stop, this number of steps. -/
def Counted {M : Model} {H : HostOps M} (ag : Ref) (k : Nat) : StepResult M H → Prop
  | .next c | .done _ c => c.agent = ag ∧ c.steps = k
  | .needs _ f => ∀ x c, f x = some c → c.agent = ag ∧ c.steps = k
  | .stop _ c => c.agent = ag

section
variable {M : Model} {H : HostOps M} (alg : AlgId) (pc : Nat) (L : Locals M) (dst : Nat) (fs : List (Frame M.toSorts)) (cx : List Ref) (ag : Ref) (h : H.State) (k : Nat) (p : Notation.StepPath)

theorem counted_return (v : Value M) (σ : M.Store) : Counted (H := H) ag k (returnValue dst fs cx ag h k v σ) := by
  unfold returnValue; split <;> exact ⟨rfl, rfl⟩

/-- Goes through the cases of what an instruction does. -/
macro "counts" : tactic => `(tactic| (repeat' split) <;> first | exact ⟨rfl, rfl⟩ | rfl | exact counted_return ..)

theorem counted_exec (E : Env M) (σ : M.Store) (i : Instr) : Counted (H := H) ag k (exec alg pc L dst fs cx ag k p H h E σ i) := by
  cases i with
  | eval => simp only [exec]; unfold putIn goOnWith stopHere; counts
  | ret => simp only [exec]; unfold returned stopHere; counts
  | returnIfAbrupt => simp only [exec]; unfold unwrapped goOnWith stopHere; counts
  | mustBeNormal => simp only [exec]; unfold normalOnly goOnWith stopHere; counts
  | setField => simp only [exec]; unfold putInField goOn stopHere; counts
  | setElem => simp only [exec]; unfold putInList goOn stopHere; counts
  | act => simp only [exec]; unfold actOn acted goOn stopHere; counts
  | call d f args =>
    simp only [exec]
    unfold callWith
    split
    · split
      · unfold refused goOnWith stopHere; counts
      · unfold enter
        split
        · split
          · unfold asked; split
            · split
              · unfold started stopHere; counts
              · unfold goOnWith; counts
            · unfold stopHere; counts
          · unfold answered
            split
            · unfold goOnWith; counts
            · unfold started stopHere; counts
            · intro x c hc
              dsimp only at hc
              split at hc <;> cases hc
              exact ⟨rfl, rfl⟩
            · rfl
          · unfold stopHere; counts
        · unfold stopHere; counts
    · unfold stopHere; counts
  | jump => exact ⟨rfl, rfl⟩
  | loop => exact ⟨rfl, rfl⟩
  | next => simp only [exec]; unfold nextOf stopHere; counts
  | nextSuch => simp only [exec]; unfold nextFound stopHere; counts
  | first => simp only [exec]; unfold firstFound stopHere; counts
  | search => simp only [exec]; unfold searched goOnWith stopHere; counts
  | branch => simp only [exec]; unfold branchOn stopHere; counts
  | assert => simp only [exec]; unfold assertThat stopHere; counts
  | resume => simp only [exec]; unfold resumeWith runContext stopHere; counts
  | suspend => simp only [exec]; unfold suspendWith stopHere; counts
  | unsupported => rfl

end

/-- spec 020 FR5: a step is one step, and the agent stays. -/
theorem counted_step {M : Model} {H : HostOps M} (P : Machine.Program) (c : Config M H) : Counted c.agent (c.steps + 1) (step P H c) := by
  obtain ⟨fs, cx, ag, σ, h, k⟩ := c
  rcases fs with _ | ⟨f, fs⟩
  · rfl
  cases f with
  | resumed => rfl
  | alg a pc L dst =>
    show Counted ag (k + 1) (runLine P H a pc L dst fs cx ag σ h k (fetch P a pc))
    cases fetch P a pc with
    | none => rfl
    | some l =>
      obtain ⟨p, i⟩ := l
      simp only [runLine]
      have he := counted_exec (H := H) a pc L dst fs cx ag h (k + 1) p ⟨P, fs, cx, ag⟩ σ i
      generalize exec a pc L dst fs cx ag (k + 1) p H h ⟨P, fs, cx, ag⟩ σ i = x at he
      unfold seenByProgram
      split
      · split
        · rw [show (_ : Ref) = ag from he]; exact counted_return ..
        · exact he
      · exact he

end Facts
