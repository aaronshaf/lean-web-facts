import Facts.Memory.Shortcuts

/-!
# A step goes no further than what the configuration has

`step_ends` (spec 026 FR2): what is in the activations, the contexts and the host after a step was there before, or can be got to from there, or is new. That needs the same of the host
(`HostKeeps`).
-/

namespace Facts.Memory.Reach

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {H : HostOps M} [Holds H.State] {G : Reach M} {σ τ υ : M.Store}

/-! ## Configurations -/

/-- All that a configuration has can be got to. -/
structure Fine (G : Reach M) (c : Config M H) : Prop where
  good : G.Good c.store
  frames : G.In c.store c.frames
  context : G.All c.store c.context
  agent : G.Has c.store c.agent
  host : G.In c.store c.host

/-- What a step comes to from the store `σ`. A program can go on after a stop at a limit. -/
def Ends (G : Reach M) (σ : M.Store) : StepResult M H → Prop
  | .next c | .stop _ c => G.Fine c ∧ G.Later σ c.store
  | .needs _ k => ∀ x c, k x = some c → G.Fine c ∧ G.Later σ c.store
  | .done v c => G.Fine c ∧ G.Later σ c.store ∧ G.In c.store v

theorem Ends.before {r : StepResult M H} (h : G.Ends τ r) (hl : G.Later σ τ) : G.Ends σ r := by
  cases r with
  | next | stop => exact ⟨h.1, hl.trans h.2⟩
  | needs => exact fun x c hc => ⟨(h x c hc).1, hl.trans (h x c hc).2⟩
  | done => exact ⟨h.1, hl.trans h.2.1, h.2.2⟩

/-- What a host answers from the store `σ` goes no further. -/
def HostAnswers (G : Reach M) (σ : M.Store) : HostAnswer M H.State H.Choice → Prop
  | .value v τ h => G.Goes σ τ ∧ G.In τ v ∧ G.In τ h
  | .call _ args τ h => G.Goes σ τ ∧ G.In τ args ∧ G.In τ h
  | .choose answer => ∀ x v τ h, answer x = some (v, τ, h) → G.Goes σ τ ∧ G.In τ v ∧ G.In τ h
  | .stop _ => True

variable (H) in
/-- The host keeps no object that it can't get to, and gives none away. -/
def HostKeeps : Prop := ∀ (G : Reach M) (a : AlgId) (args : List (Value M)) (k : Nat) (σ : M.Store) (h : H.State), G.Good σ → G.In σ args → G.In σ h → G.HostAnswers σ (H.op a args k σ h)

/-! ## What a step has -/

section
variable {alg : AlgId} {pc : Nat} {L : Locals M} {dst : Nat} {fs : List (Frame M.toSorts)} {cx : List Ref} {ag : Ref} {h : H.State} {k : Nat} {p : StepPath} {P : Machine.Program}

/-- The locals and all that is around them can be got to. -/
structure Ready (G : Reach M) (L : Locals M) (fs : List (Frame M.toSorts)) (cx : List Ref) (ag : Ref) (h : H.State) (σ : M.Store) : Prop where
  good : G.Good σ
  locals : G.Here σ L
  frames : G.In σ fs
  context : G.All σ cx
  agent : G.Has σ ag
  host : G.In σ h

theorem Ready.later (r : G.Ready L fs cx ag h σ) (hg : G.Goes σ τ) : G.Ready L fs cx ag h τ :=
  ⟨hg.1, hg.2.in r.locals, hg.2.in r.frames, hg.2.all r.context, hg.2.has r.agent, hg.2.in r.host⟩

theorem Ready.around (r : G.Ready L fs cx ag h σ) : G.Around σ ⟨P, fs, cx, ag⟩ := ⟨r.frames, r.context, r.agent⟩

theorem activation_in {a : AlgId} {pc dst : Nat} (hL : G.Here σ L) (hf : G.In σ fs) : G.In σ (Frame.alg a pc L dst :: fs) := by rw [in_cons, in_activation]; exact ⟨hL, hf⟩

theorem Ready.fine (r : G.Ready L fs cx ag h σ) {pc : Nat} : G.Fine (H := H) ⟨.alg alg pc L dst :: fs, cx, ag, σ, h, k⟩ :=
  ⟨r.good, activation_in r.locals r.frames, r.context, r.agent, r.host⟩

theorem Ready.stops (r : G.Ready L fs cx ag h σ) {why : Fault} : G.Ends σ (stopHere (H := H) alg pc L dst fs cx ag h k p why σ) := ⟨r.fine, .refl σ⟩

theorem Ready.fails (r : G.Ready L fs cx ag h σ) : G.Ends σ (assertionFailed (H := H) alg pc L dst fs cx ag h k p σ) := ⟨r.fine, .refl σ⟩

theorem Ready.goes (r : G.Ready L fs cx ag h σ) : G.Ends σ (goOn (H := H) alg pc L dst fs ag h k cx σ) := ⟨r.fine, .refl σ⟩

theorem Ready.with (r : G.Ready L fs cx ag h σ) {d : Nat} {v : Value M} (hv : G.In σ v) : G.Ends σ (goOnWith (H := H) alg pc L dst fs cx ag h k d v σ) :=
  ⟨Ready.fine ⟨r.good, setLocal_in r.locals hv, r.frames, r.context, r.agent, r.host⟩, .refl σ⟩

theorem deliver_in {v : Value M} (hv : G.In σ v) : ∀ {fs gs : List (Frame M.toSorts)} {d : Nat}, G.In σ fs → deliver fs d v = some gs → G.In σ gs
  | [], _, _, _, h => by cases h
  | .alg a pc L d' :: fs, gs, d, hf, h => by
    unfold deliver at h; cases h
    rw [in_cons, in_activation] at hf
    exact activation_in (setLocal_in hf.1 hv) hf.2
  | .resumed c d' :: fs, gs, d, hf, h => by
    unfold deliver at h
    rw [in_cons] at hf
    exact deliver_in hv hf.2 h

theorem returnValue_ends {v : Value M} (hσ : G.Good σ) (hf : G.In σ fs) (hc : G.All σ cx) (ha : G.Has σ ag) (hh : G.In σ h) (hv : G.In σ v) :
    G.Ends σ (returnValue (H := H) dst fs cx ag h k v σ) := by
  unfold returnValue
  split
  · next hd => exact ⟨⟨hσ, deliver_in hv hf hd, hc, ha, hh⟩, .refl σ⟩
  · exact ⟨⟨hσ, by rw [in_nil]; trivial, hc, ha, hh⟩, .refl σ, hv⟩

theorem Ready.returns (r : G.Ready L fs cx ag h σ) {v : Value M} (hv : G.In σ v) : G.Ends σ (returnValue (H := H) dst fs cx ag h k v σ) :=
  returnValue_ends r.good r.frames r.context r.agent r.host hv

/-! ## Instructions -/

section
variable (r : G.Ready L fs cx ag h σ)
include r

theorem putIn_ends {d : Nat} {x : Res M (Value M)} (hx : G.Gives σ x) : G.Ends σ (putIn (H := H) alg pc L dst fs cx ag h k p d x) := by
  cases x with
  | ok v τ => exact ((r.later ⟨hx.1, hx.2.1⟩).with hx.2.2).before hx.2.1
  | fail => exact (r.later hx).stops.before hx.2

theorem putInField_ends {f : Name} {x : Res M (List (Value M))} (hx : G.Gives σ x) : G.Ends σ (putInField (H := H) alg pc L dst fs cx ag h k p f x) := by
  cases x with
  | ok vs τ =>
    obtain ⟨hτ, hl, hv⟩ := hx
    have r := r.later ⟨hτ, hl⟩
    refine Ends.before ?_ hl
    have set {t : Ref} {v : Value M} (ht : G.Has τ t) (hv : G.In τ v) : G.Ends τ (goOn (H := H) alg pc L dst fs ag h k cx (M.setField τ t f v)) :=
      have h := setField_goes (f := f) hτ ht hv
      (r.later h).goes.before h.2
    unfold putInField
    split
    · next heq => cases heq; rw [in_cons, in_record, in_cons] at hv; exact set hv.1 hv.2.1
    · next heq =>
      cases heq; rw [in_cons, in_obj, in_cons] at hv
      split
      · exact set hv.1 hv.2.1
      · exact r.stops
    · next heq => cases heq; exact r.stops
    · next heq => cases heq
  | fail => exact (r.later hx).stops.before hx.2

omit r in
theorem elements_in {l : Value M} {t : Ref} (hl : G.In σ l) (h : elements? l = some t) : G.Has σ t := by
  cases l <;> first | (cases h; done) | (cases h; first | (rw [in_listRef] at hl; exact hl) | (rw [in_record] at hl; exact hl))

theorem putInList_ends {x : Res M (List (Value M))} (hx : G.Gives σ x) : G.Ends σ (putInList (H := H) alg pc L dst fs cx ag h k p x) := by
  cases x with
  | ok vs τ =>
    obtain ⟨hτ, hl, hv⟩ := hx
    have r := r.later ⟨hτ, hl⟩
    refine Ends.before ?_ hl
    unfold putInList
    split
    · next n _ _ heq =>
      cases heq; rw [in_cons, in_cons, in_cons] at hv
      split
      · next ht =>
        split
        · have h := setElem_goes (G := G) (i := n) hτ (elements_in hv.1 ht) hv.2.2.1
          exact (r.later h).goes.before h.2
        · exact r.stops
      · exact r.stops
    · next heq => cases heq; exact r.stops
    · next heq => cases heq
  | fail => exact (r.later hx).stops.before hx.2

theorem actOn_ends {a : Action} {x : Res M (List (Value M))} (hx : G.Gives σ x) : G.Ends σ (actOn (H := H) alg pc L dst fs cx ag h k p a ⟨P, fs, cx, ag⟩ x) := by
  cases x with
  | ok vs τ =>
    obtain ⟨hτ, hl, hv⟩ := hx
    have r := r.later ⟨hτ, hl⟩
    refine Ends.before ?_ hl
    have h := act_acts (G := G) (E := ⟨P, fs, cx, ag⟩) (cx := cx) hτ r.around hv r.context a
    show G.Ends τ (acted (H := H) alg pc L dst fs cx ag _ k p (Act.run a ⟨P, fs, cx, ag⟩ vs τ cx))
    revert h
    cases Act.run a ⟨P, fs, cx, ag⟩ vs τ cx with
    | ok υ cx' =>
      intro h
      have r := r.later ⟨h.1, h.2.1⟩
      exact (Ready.goes ⟨r.good, r.locals, r.frames, h.2.2, r.agent, r.host⟩).before h.2.1
    | fail => intro h; exact (r.later h).stops.before h.2
  | fail => exact (r.later hx).stops.before hx.2

theorem started_ends {q : Proc} {d : Nat} {x : Res M (List (Value M))} (hx : G.Gives σ x) : G.Ends σ (started (H := H) alg pc L dst fs cx ag h k p q d x) := by
  cases x with
  | ok vs τ =>
    have r := r.later ⟨hx.1, hx.2.1⟩
    exact ⟨⟨r.good, activation_in (initialLocals_in hx.2.2) (activation_in r.locals r.frames), r.context, r.agent, r.host⟩, hx.2.1⟩
  | fail => exact (r.later hx).stops.before hx.2

theorem asked_ends {q : Proc} {d : Nat} {x : Res M (List (Value M))} (hx : G.Gives σ x) : G.Ends σ (asked (H := H) alg pc L dst fs cx ag h k p P q d x) := by
  cases x with
  | ok vs τ =>
    have r := r.later ⟨hx.1, hx.2.1⟩
    refine Ends.before ?_ hx.2.1
    have h : G.Answers τ (q.known P cx ag vs τ) := by
      unfold Proc.known
      split
      · exact .none hx.1
      · exact answer_goes hx.1 r.context r.agent hx.2.2
    unfold asked
    simp only
    split
    · next υ hk =>
      rw [hk] at h
      obtain ⟨hυ, hl, _⟩ : G.Good υ ∧ G.Later τ υ ∧ _ := h
      exact (started_ends (r.later ⟨hυ, hl⟩) (x := .ok vs υ) ⟨hυ, .refl υ, hl.in hx.2.2⟩).before hl
    · next hk =>
      rw [hk] at h
      have r := r.later ⟨h.1, h.2.1⟩
      exact (r.with (h.2.2 _ rfl)).before h.2.1
  | fail => exact (r.later hx).stops.before hx.2

theorem answered_ends {d : Nat} {σ₀ : M.Store} {h₀ : H.State} (r₀ : G.Ready L fs cx ag h₀ σ₀) {x : HostAnswer M H.State H.Choice} (hl₀ : G.Later σ₀ σ) (hx : G.HostAnswers σ x) :
    G.Ends σ₀ (answered (H := H) alg pc L dst fs cx ag k p P d σ₀ h₀ x) := by
  cases x with
  | value v τ h' =>
    have r := r.later hx.1
    exact (Ready.with ⟨r.good, r.locals, r.frames, r.context, r.agent, hx.2.2⟩ hx.2.1).before (hl₀.trans hx.1.2)
  | call a args τ h' =>
    have r := r.later hx.1
    have r : G.Ready L fs cx ag h' τ := ⟨r.good, r.locals, r.frames, r.context, r.agent, hx.2.2⟩
    refine Ends.before ?_ (hl₀.trans hx.1.2)
    unfold answered
    simp only
    split
    · exact started_ends r (bindArgs_gives hx.1.1 hx.2.1)
    · exact r.stops
    · exact r.stops
  | choose answer =>
    intro x c hc
    simp only at hc
    split at hc
    · next v τ h' ha =>
      cases hc
      have hx := hx x v τ h' ha
      have r := r.later hx.1
      exact ⟨Ready.fine ⟨r.good, setLocal_in r.locals hx.2.1, r.frames, r.context, r.agent, hx.2.2⟩, hl₀.trans hx.1.2⟩
    · cases hc
  | stop why => exact ⟨r₀.fine, .refl σ₀⟩

/-- What a call runs, and with which arguments. -/
theorem resolve_in {f : Callee} {args : List (Value M)} {t : Target M} (ha : G.In σ args) (h : resolve ⟨P, fs, cx, ag⟩ σ f args = .ok t) : G.In σ t.args := by
  have hσ := r.good
  unfold resolve at h
  split at h
  · cases h; exact ha
  · split at h
    · split at h
      · cases h; exact ha
      · cases h
    · cases h
  · next m _ _ =>
    rw [in_cons, in_obj] at ha
    have hm := internalMethodOf_in (E := ⟨P, fs, cx, ag⟩) (m := m) hσ ha.1
    split at h
    · cases h; rw [in_cons, in_obj]; exact ha
    · next hc => cases h; rw [hc, in_closure] at hm; rw [in_append, in_cons, in_obj]; exact ⟨hm, ha⟩
    · cases h
  · split at h
    · cases h
    · cases h; rw [in_cons, in_closure] at ha; rw [in_append]; exact ha
  · cases h; rw [in_cons] at ha; exact ha.2
  · next op t n args =>
    rw [in_cons, in_node] at ha
    split at h
    · split at h
      · next r n' _ =>
        cases h
        have hf := field_in (f := evaluationOf n') hσ ha.1
        have target : G.In σ (.node t n' :: kidArgs t n'.kids r.kids ++ args) := by rw [List.cons_append, in_cons, in_node, in_append]; exact ⟨ha.1, kidArgs_in ha.1, ha.2⟩
        unfold ruleTarget
        simp only
        split
        · split
          · next hc => rw [hc, in_closure] at hf; exact hf
          · exact target
        · exact target
      · cases h
    · cases h
  · rw [in_cons, in_obj, in_cons, in_cons, in_listRef, in_cons] at ha
    have hb := field_in (f := n%"Behaviour") hσ ha.1
    have hl := elems_in hσ ha.2.2.1
    split at h
    · cases h; rw [in_cons, in_cons]; exact ⟨ha.2.1, ha.2.2.2.1, hl⟩
    · next hc =>
      cases h
      rw [hc, in_closure] at hb
      rw [in_append]
      refine ⟨hb, ?_⟩
      unfold behaviourArgs
      split
      · rw [in_cons, in_cons]; exact ⟨ha.2.1, ha.2.2.2.1, hl⟩
      · exact hl
    · cases h
  · cases h

theorem callWith_ends (hH : HostKeeps H) {d : Nat} {f : Callee} {x : Res M (List (Value M))} (hx : G.Gives σ x) :
    G.Ends σ (callWith alg pc L dst fs cx ag k p ⟨P, fs, cx, ag⟩ H h d f σ x) := by
  cases x with
  | ok vs τ =>
    have r' := r.later ⟨hx.1, hx.2.1⟩
    unfold callWith
    simp only
    split
    · next which _ =>
      refine Ends.before ?_ hx.2.1
      have he : G.Gives τ (callError ⟨P, fs, cx, ag⟩ which alg τ) := by
        unfold callError
        split
        · exact newError_gives hx.1 r'.around (by rw [in_cons, in_enum, in_nil]; exact ⟨trivial, trivial⟩)
        · exact ⟨hx.1, .refl τ⟩
      revert he
      cases callError ⟨P, fs, cx, ag⟩ which alg τ with
      | ok e υ => intro he; exact ((r'.later ⟨he.1, he.2.1⟩).with (by unfold thrownAt; rw [in_completion, in_enum]; exact ⟨he.2.2, trivial⟩)).before he.2.1
      | fail => intro he; exact (r'.later he).stops.before he.2
    · unfold enter
      split
      · next t ht =>
        have ha := resolve_in r' hx.2.2 ht
        split
        · exact (asked_ends r' (bindArgs_gives hx.1 ha)).before hx.2.1
        · exact answered_ends r' r hx.2.1 (hH G _ _ _ _ _ hx.1 ha r'.host)
        · exact r'.stops.before hx.2.1
      · exact r'.stops.before hx.2.1
  | fail => exact (r.later hx).stops.before hx.2

theorem returned_ends {x : Res M (Value M)} (hx : G.Gives σ x) : G.Ends σ (returned (H := H) alg pc L dst fs cx ag h k p x) := by
  cases x with
  | ok v τ => exact ((r.later ⟨hx.1, hx.2.1⟩).returns hx.2.2).before hx.2.1
  | fail => exact (r.later hx).stops.before hx.2

theorem unwrapped_ends {d : Nat} {x : Res M (Value M)} (hx : G.Gives σ x) : G.Ends σ (unwrapped (H := H) alg pc L dst fs cx ag h k p d x) := by
  cases x with
  | ok v τ =>
    obtain ⟨hτ, hl, hv⟩ := hx
    have r := r.later ⟨hτ, hl⟩
    refine Ends.before ?_ hl
    unfold unwrapped
    split
    · next heq =>
      cases heq
      split
      · rw [in_completion] at hv; exact r.with hv.1
      · exact r.returns hv
    · next heq => cases heq; exact r.stops
    · next heq => cases heq
  | fail => exact (r.later hx).stops.before hx.2

theorem normalOnly_ends {d : Nat} {x : Res M (Value M)} (hx : G.Gives σ x) : G.Ends σ (normalOnly (H := H) alg pc L dst fs cx ag h k p d x) := by
  cases x with
  | ok v τ =>
    obtain ⟨hτ, hl, hv⟩ := hx
    have r := r.later ⟨hτ, hl⟩
    refine Ends.before ?_ hl
    unfold normalOnly
    split
    · next heq =>
      cases heq
      split
      · rw [in_completion] at hv; exact r.with hv.1
      · exact r.stops
      · exact r.fails
    · next heq => cases heq; exact r.stops
    · next heq => cases heq
  | fail => exact (r.later hx).stops.before hx.2

/-! ## Generators -/

theorem runContext_ends {c : Ref} {d : Nat} {above : Option (List (Frame M.toSorts))} (hc : G.Has σ c) (ha : ∀ gs, above = some gs → G.In σ gs) :
    G.Ends σ (runContext (H := H) alg pc L dst fs cx ag h k p c d σ above) := by
  cases above with
  | none => exact r.stops
  | some gs =>
    have hs := setSuspended_goes (G := G) (fs := []) r.good hc (by rw [in_nil]; trivial)
    have r := r.later hs
    refine ⟨⟨hs.1, ?_, r.context, r.agent, r.host⟩, hs.2⟩
    rw [in_append, in_cons, in_resumed]
    exact ⟨hs.2.in (ha gs rfl), hs.2.has hc, activation_in r.locals r.frames⟩

theorem resumeWith_ends {d : Nat} {x : Res M (List (Value M))} (hx : G.Gives σ x) : G.Ends σ (resumeWith (H := H) alg pc L dst fs cx ag h k p d x) := by
  cases x with
  | ok vs τ =>
    obtain ⟨hτ, hl, hv⟩ := hx
    have r := r.later ⟨hτ, hl⟩
    refine Ends.before ?_ hl
    unfold resumeWith
    split
    · next c v _ heq =>
      cases heq
      rw [in_cons, in_record, in_cons] at hv
      have hs := suspended_in hτ hv.1
      split
      · next he => rw [he, in_cons] at hs; exact runContext_ends r hv.1 fun gs hg => deliver_in hv.2.1 hs.2 hg
      · next he => rw [he] at hs; exact runContext_ends r hv.1 fun gs hg => by cases hg; exact hs
      · exact runContext_ends r hv.1 nofun
    · next heq => cases heq; exact r.stops
    · next heq => cases heq
  | fail => exact (r.later hx).stops.before hx.2

omit r in
theorem split_in : ∀ {fs above : List (Frame M.toSorts)} {q : List (Frame M.toSorts) × Ref × Nat × List (Frame M.toSorts)}, G.In σ fs → G.In σ above → split fs above = some q →
    G.In σ q.1 ∧ G.Has σ q.2.1 ∧ G.In σ q.2.2.2
  | [], _, _, _, _, h => by cases h
  | .resumed c d :: fs, above, q, hf, ha, h => by
    unfold Machine.split at h; cases h
    rw [in_cons, in_resumed] at hf
    exact ⟨by rw [in_reverse]; exact ha, hf.1, hf.2⟩
  | .alg a pc L d :: fs, above, q, hf, ha, h => by
    unfold Machine.split at h
    rw [in_cons] at hf
    exact split_in hf.2 (by rw [in_cons]; exact ⟨hf.1, ha⟩) h

theorem suspendWith_ends {d : Nat} {x : Res M (List (Value M))} (hx : G.Gives σ x) : G.Ends σ (suspendWith (H := H) alg pc L dst fs cx ag h k p d x) := by
  cases x with
  | ok vs τ =>
    obtain ⟨hτ, hl, hv⟩ := hx
    have r := r.later ⟨hτ, hl⟩
    refine Ends.before ?_ hl
    unfold suspendWith
    split
    · next caller v c _ heq =>
      cases heq
      rw [in_cons, in_cons, in_cons, in_record, in_record] at hv
      split
      · next above c' d' below _ hs =>
        have hs := split_in r.frames (by rw [in_nil]; trivial) hs
        split
        · have h := setSuspended_goes (G := G) (fs := .resumed c d :: .alg alg (pc + 1) L dst :: above) hτ hv.2.2.1 (by rw [in_cons, in_resumed]; exact ⟨hv.2.2.1, activation_in r.locals hs.1⟩)
          have r := r.later h
          exact (returnValue_ends h.1 (h.2.in hs.2.2) r.context r.agent r.host (h.2.in hv.2.1)).before h.2
        · exact r.stops
      · exact r.stops
    · next heq => cases heq; exact r.stops
    · next heq => cases heq
  | fail => exact (r.later hx).stops.before hx.2

/-! ## Conditions and loops -/

theorem branchOn_ends {skip : Nat} {x : Res M Bool} (hx : G.Keeps σ x) : G.Ends σ (branchOn (H := H) alg pc L dst fs cx ag h k p skip x) := by
  rcases x with ⟨_ | _, τ⟩ | _
  · exact ⟨(r.later hx).fine, hx.2⟩
  · exact ⟨(r.later hx).fine, hx.2⟩
  · exact (r.later hx).stops.before hx.2

theorem assertThat_ends {x : Res M Bool} (hx : G.Keeps σ x) : G.Ends σ (assertThat (H := H) alg pc L dst fs cx ag h k p x) := by
  rcases x with ⟨_ | _, τ⟩ | _
  · exact (r.later hx).fails.before hx.2
  · exact (r.later hx).goes.before hx.2
  · exact (r.later hx).stops.before hx.2

theorem nextOf_ends {x y skip : Nat} {rest : Value M} (hr : G.In σ rest) : G.Ends σ (nextOf (H := H) alg pc L dst fs cx ag h k p x y skip σ rest) := by
  unfold nextOf
  split
  · next hv => have hv := visit_in hr hv; exact Ready.with ⟨r.good, setLocal_in r.locals hv.2, r.frames, r.context, r.agent, r.host⟩ hv.1
  · exact ⟨r.fine, .refl σ⟩
  · exact r.stops

theorem nextFound_ends {skip : Nat} {x : Res M (Sought × Locals M)} (hx : G.Comes σ x) : G.Ends σ (nextFound (H := H) alg pc L dst fs cx ag h k p skip x) := by
  cases x with
  | ok y τ =>
    obtain ⟨s, L'⟩ := y
    have r := r.later hx.1
    have r : G.Ready L' fs cx ag h τ := ⟨r.good, hx.2, r.frames, r.context, r.agent, r.host⟩
    cases s <;> exact ⟨r.fine, hx.1.2⟩
  | fail => exact (r.later hx).stops.before hx.2

theorem firstFound_ends {skip : Nat} {x : Res M (Bool × Locals M)} (hx : G.Comes σ x) : G.Ends σ (firstFound (H := H) alg pc L dst fs cx ag h k p skip x) := by
  cases x with
  | ok y τ =>
    obtain ⟨s, L'⟩ := y
    have r := r.later hx.1
    have r : G.Ready L' fs cx ag h τ := ⟨r.good, hx.2, r.frames, r.context, r.agent, r.host⟩
    cases s <;> exact ⟨r.fine, hx.1.2⟩
  | fail => exact (r.later hx).stops.before hx.2

theorem searched_ends {what : Search} {d y : Nat} {x : Res M (Option (Value M))} (hx : G.Finds σ x) : G.Ends σ (searched (H := H) alg pc L dst fs cx ag h k p what d y x) := by
  cases x with
  | ok found τ =>
    have r := r.later hx.1
    refine Ends.before ?_ hx.1.2
    have hf : G.Here τ (setFound L y found) := by
      cases found with
      | none => exact r.locals
      | some v => exact setLocal_in r.locals (hx.2 v rfl)
    unfold searched
    simp only
    split
    · next v hv =>
      refine Ready.with ⟨r.good, hf, r.frames, r.context, r.agent, r.host⟩ ?_
      cases what <;> first | (cases hv; rw [in_bool]; trivial) | exact hx.2 v hv
    · exact r.fails
  | fail => exact (r.later hx).stops.before hx.2

/-- One instruction. -/
theorem exec_ends (hH : HostKeeps H) (i : Instr) : G.Ends σ (exec alg pc L dst fs cx ag k p H h ⟨P, fs, cx, ag⟩ σ i) := by
  have hE := r.around (P := P)
  cases i with
  | eval d e => exact putIn_ends r (eval_gives e hE r.locals r.good)
  | setField a f b => exact putInField_ends r (evalAll_gives _ hE r.locals r.good)
  | setElem a b c => exact putInList_ends r (evalAll_gives _ hE r.locals r.good)
  | act a es => exact actOn_ends r (evalArgs_gives es hE r.locals r.good)
  | call d f es => exact callWith_ends r hH (evalArgs_gives es hE r.locals r.good)
  | ret e => exact returned_ends r (eval_gives e hE r.locals r.good)
  | returnIfAbrupt d e => exact unwrapped_ends r (eval_gives e hE r.locals r.good)
  | mustBeNormal d e => exact normalOnly_ends r (eval_gives e hE r.locals r.good)
  | jump skip => exact ⟨r.fine, .refl σ⟩
  | loop back => exact ⟨r.fine, .refl σ⟩
  | branch t skip => exact branchOn_ends r (test_keeps t hE r.locals r.good)
  | next x y skip => exact nextOf_ends r (local_in r.locals)
  | nextSuch x y c skip => exact nextFound_ends r (seekNext_comes hE r.locals r.good)
  | first x y xs c skip => exact firstFound_ends r (lookForFirst_comes hE r.locals r.good)
  | search what d x xs c => exact searched_ends r (lookFor_finds hE r.locals r.good)
  | assert t => exact assertThat_ends r (test_keeps t hE r.locals r.good)
  | resume d c v => exact resumeWith_ends r (evalAll_gives _ hE r.locals r.good)
  | suspend d a b c => exact suspendWith_ends r (evalAll_gives _ hE r.locals r.good)
  | unsupported what => exact r.stops

end

/-! ## A step -/

theorem thrower_in : ∀ {fs gs : List (Frame M.toSorts)} {d : Nat}, G.In σ fs → thrower P fs = some (gs, d) → G.In σ gs
  | [], _, _, _, h => by cases h
  | .resumed .. :: _, _, _, _, h => by cases h
  | .alg a pc L d' :: fs, gs, d, hf, h => by
    rw [in_cons] at hf
    unfold thrower at h
    split at h
    · split at h
      · cases h; exact hf.2
      · exact thrower_in hf.2 h
      · cases h
    · cases h

theorem limitError_in {which : Name} {c : Config M H} {e : Value M} {gs : List (Frame M.toSorts)} {d : Nat} (hc : G.Fine c) (h : limitError P which c = some (e, τ, gs, d)) :
    G.Goes c.store τ ∧ G.In τ e ∧ G.In τ gs := by
  unfold limitError at h
  split at h
  · split at h
    · next error _ _ _ ht =>
      have hf := thrower_in hc.frames ht
      split at h
      · next he =>
        cases h
        have hg := newError_gives (G := G) (E := ⟨P, _, c.context, c.agent⟩) (args := [.enum error]) hc.good ⟨hf, hc.context, hc.agent⟩ (by rw [in_cons, in_enum, in_nil]; exact ⟨trivial, trivial⟩)
        rw [he] at hg
        exact ⟨⟨hg.1, hg.2.1⟩, by unfold thrownAt; rw [in_completion, in_enum]; exact ⟨hg.2.2, trivial⟩, hg.2.1.in hf⟩
      · cases h
    · cases h
  · cases h

theorem seenByProgram_ends {x : StepResult M H} (hx : G.Ends σ x) : G.Ends σ (seenByProgram P k x) := by
  unfold seenByProgram
  split
  · next which c =>
    split
    · next hl =>
      have hl := limitError_in hx.1 hl
      exact (returnValue_ends hl.1.1 hl.2.2 (hl.1.2.all hx.1.context) (hl.1.2.has hx.1.agent) (hl.1.2.in hx.1.host) hl.2.1).before (hx.2.trans hl.1.2)
    · exact hx
  · exact hx

/-- spec 026 FR2: after a step only what could be got to before, and what is new, can be. -/
theorem step_ends (hH : HostKeeps H) {c : Config M H} (hc : G.Fine c) : G.Ends c.store (Machine.step P H c) := by
  obtain ⟨fs, cx, ag, σ, h, k⟩ := c
  rcases fs with _ | ⟨f, fs⟩
  · exact ⟨hc, .refl σ⟩
  cases f with
  | resumed => exact ⟨hc, .refl σ⟩
  | alg alg pc L dst =>
    have hf := hc.frames
    rw [in_cons, in_activation] at hf
    have r : G.Ready L fs cx ag h σ := ⟨hc.good, hf.1, hf.2, hc.context, hc.agent, hc.host⟩
    show G.Ends σ (runLine P H alg pc L dst fs cx ag σ h k (fetch P alg pc))
    cases hl : fetch P alg pc with
    | none => exact ⟨r.fine, .refl σ⟩
    | some l =>
      obtain ⟨p, i⟩ := l
      exact seenByProgram_ends (exec_ends r hH i)

end

end Facts.Memory.Reach
