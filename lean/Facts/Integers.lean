import EcmaEngine.UntilCorrect
import Facts.Apart

/-!
# Unknown integers

The length of a String, an index, how often somebody clicked: an unknown integer lies between two others, and each answer to a question brings these closer together. What the bounds say is
not asked. A question about an integer is always whether it is less than a known one, and always of the same unknown, whatever was added to it. So two programs that compare in another way
ask the same: `n >= 10` and `n > 9`, `s.length - 1 < 4` and `s.length <= 4`, `s.length === 0` and `s === ""` (spec 025 FR6).

An integer is a mathematical value, or a Number that is one and not *-0*.
-/

namespace Facts

open Ecma Ecma.Machine
open EcmaEngine.ShortcutCorrect.Dates (view_int)
open EcmaEngine.ShortcutCorrect.Numbers (numLt_of_view eq_of_view)

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts}

/-- Two values in an order that doesn't depend on how they come: a known one second, and of two unknowns the one with the higher number. -/
def inOrder (v w : Value M) : List (Value M) :=
  match (match v, w with
    | .sym r, .sym s => Nat.ble r s
    | .real x, .real y => match marked x, marked y with
      | some r, some s => Nat.ble r s
      | _, _ => true
    | _, .sym _ | _, .real _ => false
    | _, _ => true) with
  | true => [v, w]
  | false => [w, v]

theorem inOrder_or (v w : Value M) : inOrder v w = [v, w] ∨ inOrder v w = [w, v] := by
  unfold inOrder
  split
  · exact .inl rfl
  · exact .inr rfl

/-! ## The integer that a value is -/

theorem wholeOf_iff {x : M.Number} {n : Int} : wholeOf x = some n ↔ M.numView x = .real n := by
  unfold wholeOf
  constructor
  · intro h
    split at h
    · next q hx =>
      split at h
      · next hq => cases h; rw [hx]; exact congrArg NumberView.real (Rat.ext rfl hq)
      · cases h
    · cases h
  · intro h
    rw [h]
    show (if (n : Rat).den = 1 then some (n : Rat).num else none) = some n
    rw [ite_eq_left (Rat.den_intCast n), Rat.num_intCast]

/-- The integer that a value is, if it is one. -/
def integerOf : Value M → Option Int
  | .math (.int n) => some n
  | .num x => wholeOf x
  | _ => none

theorem integerOf_cases {v : Value M} {n : Int} (h : integerOf v = some n) : v = .math (.int n) ∨ ∃ x, v = .num x ∧ M.numView x = .real n := by
  cases v with
  | math m => cases m <;> cases h; exact .inl rfl
  | num x => exact .inr ⟨x, rfl, wholeOf_iff.1 h⟩
  | _ => cases h

theorem integerOf_known {v : Value M} {n : Int} (h : integerOf v = some n) : F.val v = v := by
  rcases integerOf_cases h with rfl | ⟨x, rfl, _⟩ <;> rfl

/-- Each integer up to 2^53 is that of its Number (§6.1.6.1). -/
theorem integerOf_num {n : Int} (h : n.natAbs ≤ 2 ^ 53) : integerOf (.num (M.numOf (.int n)) : Value M) = some n := wholeOf_iff.2 (view_int h)

/-- Two values are Numbers, or both are mathematical values. -/
inductive OfOneKind : Value M → Value M → Prop where
  | numbers (x y : M.Number) : OfOneKind (.num x) (.num y)
  | integers (a b : Math) : OfOneKind (.math a) (.math b)

theorem less_value {v w : Value M} {m n : Int} (hv : integerOf v = some m) (hw : integerOf w = some n) (h : OfOneKind v w) :
    Op.less.value [v, w] = some (.bool (decide (m < n))) := by
  cases h with
  | numbers x y =>
    refine congrArg (fun b => some (Val.bool b)) (numLt_of_view (wholeOf_iff.1 hv) (wholeOf_iff.1 hw) ?_)
    rw [decide_eq_true_eq]
    exact Rat.intCast_lt_intCast
  | integers a b =>
    rcases integerOf_cases hv with e | ⟨_, e, _⟩ <;> cases e
    rcases integerOf_cases hw with e | ⟨_, e, _⟩ <;> cases e
    rfl

/-! ## Its bounds -/

/-- Whether each integer between two others has a Number of its own (§6.1.6.1). Up to 2^53 none is left out. -/
def areExact (least most : Option Int) : Bool :=
  match least, most with
  | some l, some m => decide (-9007199254740992 ≤ l) && decide (m ≤ 9007199254740992)
  | _, _ => false

theorem areExact_sound {l m : Option Int} {n : Int} (h : areExact l m = true) (hn : liesIn l m n = true) : n.natAbs ≤ 2 ^ 53 := by
  unfold areExact at h
  split at h
  · simp only [liesIn, Bool.and_eq_true, decide_eq_true_eq] at h hn
    omega
  · cases h

/-- The bounds of an integer, by what it is or by its shape. -/
def Knowledge.limits (K : Knowledge M.toSorts) (v : Value M) : Option (Option Int × Option Int) :=
  match integerOf v with
  | some n => some (some n, some n)
  | none => match K.of v with
    | some (.whole l m) | some (.integer l m) => some (l, m)
    | _ => none

theorem limits_sound (hF : F.Knows K) {v : Value M} {l m : Option Int} (h : K.limits v = some (l, m)) : ∃ n, integerOf (F.val v) = some n ∧ liesIn l m n = true := by
  unfold Knowledge.limits at h
  split at h
  · next n hn => cases h; exact ⟨n, by rw [integerOf_known hn, hn], liesIn_self n⟩
  · split at h
    · next hs =>
      cases h
      have has := hF.val_has hs
      generalize F.val v = w at has
      cases has with
      | whole x n hn hx => exact ⟨n, wholeOf_iff.2 hx, hn⟩
    · next hs =>
      cases h
      have has := hF.val_has hs
      generalize F.val v = w at has
      cases has with
      | integer n hn => exact ⟨n, rfl, hn⟩
    · cases h

/-- What has bounds hides nothing: it is an integer. -/
theorem limits_seen (hF : F.Knows K) {v : Value M} {b : Option Int × Option Int} (h : K.limits v = some b) : F.hides v = false := by
  refine hF.hides ?_
  unfold Knowledge.limits at h
  unfold Knowledge.isHidden
  split at h
  · next n hn => rcases integerOf_cases hn with rfl | ⟨x, rfl, _⟩ <;> rfl
  · split at h
    · next hs => rw [hs]
    · next hs => rw [hs]
    · cases h

/-- A known integer as a value of the kind that an unknown one has. Beyond 2^53 two integers can have one Number. -/
def likewise (v : Value M) (c : Int) : Option (Value M) :=
  match v with
  | .real _ | .math _ => some (.math (.int c))
  | _ => match Nat.ble c.natAbs 9007199254740992 with
    | true => some (.num (M.numOf (.int c)))
    | false => none

theorem likewise_sound {v w : Value M} {c n : Int} (hh : F.hides v = false) (hv : integerOf (F.val v) = some n) (h : likewise v c = some w) :
    F.val w = w ∧ integerOf w = some c ∧ OfOneKind (F.val v) w := by
  have number (h : (match Nat.ble c.natAbs 9007199254740992 with | true => some (.num (M.numOf (.int c)) : Value M) | false => none) = some w) {x : M.Number}
      (e : F.val v = .num x) : F.val w = w ∧ integerOf w = some c ∧ OfOneKind (F.val v) w := by
    split at h
    · next hc => cases h; rw [Nat.ble_eq] at hc; rw [e]; exact ⟨rfl, integerOf_num hc, .numbers _ _⟩
    · cases h
  cases v with
  | math m => cases h; exact ⟨rfl, rfl, .integers _ _⟩
  | real x =>
    cases h
    rcases F.real_cases hh with e | ⟨m, e⟩ <;> rw [e] at hv ⊢
    · cases hv
    · exact ⟨rfl, rfl, .integers _ _⟩
  | num x => exact number h rfl
  | sym r =>
    obtain ⟨⟨w', hl⟩, e⟩ := F.val_sym_lang r
    rw [e] at hv
    rcases integerOf_cases hv with e' | ⟨x, e', _⟩
    · cases e'; cases hl
    · exact number h (e.trans e')
  | _ => cases hv

/-- What was answered when it was asked whether an integer is less than a known one. -/
def Knowledge.wasBelow (K : Knowledge M.toSorts) (v : Value M) (c : Int) : Option Bool :=
  match likewise v c with
  | some w => match K.make .less [v, w] with
    | some (.bool b) => some b
    | _ => none
  | none => none

theorem wasBelow_sound (hF : F.Knows K) {v : Value M} {c n : Int} {b : Bool} (hh : F.hides v = false) (hv : integerOf (F.val v) = some n) (h : K.wasBelow v c = some b) : decide (n < c) = b := by
  unfold Knowledge.wasBelow at h
  split at h
  case h_2 => cases h
  next w hw =>
  split at h
  case h_2 => cases h
  next hm =>
  cases h
  obtain ⟨e, hc, kind⟩ := likewise_sound hh hv hw
  have := hF.made _ _ _ _ hm (by rw [List.map_cons, List.map_cons, List.map_nil, e]; exact less_value hv hc kind)
  exact (Val.bool.inj this).symm

/-- A lower bound that is not less than an integer, and an upper bound that is not greater. -/
def raised (l : Option Int) (c : Int) : Option Int := some (match l with | some l => max l c | none => c)
def lowered (m : Option Int) (c : Int) : Option Int := some (match m with | some m => min m c | none => c)

theorem liesIn_iff {l m : Option Int} {n : Int} : liesIn l m n = true ↔ (∀ a, l = some a → a ≤ n) ∧ ∀ b, m = some b → n ≤ b := by
  cases l <;> cases m <;> simp [liesIn]

theorem liesIn_raised {l m : Option Int} {n c : Int} (h : liesIn l m n = true) (hc : c ≤ n) : liesIn (raised l c) m n = true := by
  rw [liesIn_iff] at h ⊢
  refine ⟨fun a e => ?_, h.2⟩
  cases e
  cases l with
  | none => exact hc
  | some l => have := h.1 l rfl; show max l c ≤ n; omega

theorem liesIn_lowered {l m : Option Int} {n c : Int} (h : liesIn l m n = true) (hc : n ≤ c) : liesIn l (lowered m c) n = true := by
  rw [liesIn_iff] at h ⊢
  refine ⟨h.1, fun b e => ?_⟩
  cases e
  cases m with
  | none => exact hc
  | some m => have := h.2 m rfl; show n ≤ min m c; omega

/-- The bounds of an integer, closer together where answers said so. -/
def Knowledge.byAnswers (K : Knowledge M.toSorts) (v : Value M) (l m : Option Int) : Option Int × Option Int :=
  (match (K.near v).1 with
    | some c => match K.wasBelow v c with
      | some false => raised l c
      | _ => l
    | none => l,
   match (K.near v).2 with
    | some c => match K.wasBelow v c with
      | some true => lowered m (c - 1)
      | _ => m
    | none => m)

theorem byAnswers_sound (hF : F.Knows K) {v : Value M} {n : Int} (hh : F.hides v = false) (hv : integerOf (F.val v) = some n) {l m : Option Int} (h : liesIn l m n = true) :
    liesIn (K.byAnswers v l m).1 (K.byAnswers v l m).2 n = true := by
  have lower : liesIn (K.byAnswers v l m).1 m n = true := by
    show liesIn (match (K.near v).1 with | some c => (match K.wasBelow v c with | some false => raised l c | _ => l) | none => l) m n = true
    split
    · split
      · next hb => exact liesIn_raised h (Int.not_lt.1 (of_decide_eq_false (wasBelow_sound hF hh hv hb)))
      · exact h
    · exact h
  show liesIn _ (match (K.near v).2 with | some c => (match K.wasBelow v c with | some true => lowered m (c - 1) | _ => m) | none => m) n = true
  split
  · split
    · next hb => exact liesIn_lowered lower (by have := of_decide_eq_true (wasBelow_sound hF hh hv hb); omega)
    · exact lower
  · exact lower

/-! ## Strings that are empty -/

/-- Whether a String is empty, when that is known. -/
def Knowledge.isEmpty (K : Knowledge M.toSorts) (s : Value M) : Told M.toSorts Bool :=
  match s, K.isOther (K.partsOf s) [] with
  | .str s, _ => .ok (M.strUnits s).isEmpty
  | _, true => .ok false
  | s, false => K.answer (.same .value) [s, .str (M.strOfUnits [])]

theorem isEmpty_sound (hF : F.Knows K) {v : Value M} {s : M.Str} (hv : F.val v = .str s) {b : Bool} (h : K.isEmpty v = .ok b) : decide ((M.strUnits s).length = 0) = b := by
  have empty : M.strUnits (M.strOfUnits []) = [] := EcmaEngine.StringCorrect.strUnits_empty
  unfold Knowledge.isEmpty at h
  split at h
  · cases h; cases hv
    cases M.strUnits s <;> rfl
  · next v _ _ _ ho =>
    cases h
    have hs : Spells [F.val v] (M.strUnits s) := by rw [hv, ← List.append_nil (M.strUnits s)]; exact .cons s .nil
    have ne := isOther_sound hF (partsOf_spells hF hs) ho
    exact decide_eq_false fun e => ne (List.eq_nil_of_length_eq_zero e)
  · have said := hF.answer h (by rw [List.map_cons, List.map_cons, List.map_nil, hv]; rfl)
    rw [← said, Bool.eq_iff_iff, decide_eq_true_eq]
    show _ ↔ M.strIs s (M.strOfUnits []) = true
    rw [M.laws.strIs_iff, empty]
    exact List.length_eq_zero_iff

/-- The bounds of the length of a String, closer together when it is known whether that is empty. -/
def Knowledge.byLength (K : Knowledge M.toSorts) (v : Value M) (l m : Option Int) : Option Int × Option Int :=
  match K.madeOf v with
  | some (.length, [s]) => match K.isText s, K.isEmpty s with
    | true, .ok true => (l, lowered m 0)
    | true, .ok false => (raised l 1, m)
    | _, _ => (l, m)
  | _ => (l, m)

theorem length_sound (hF : F.Knows K) {v w : Value M} (h : K.madeOf v = some (.length, [w])) (hw : K.isText w = true) :
    ∃ s, F.val w = .str s ∧ F.val v = .math (.int (M.strUnits s).length) := by
  obtain ⟨s, hs⟩ := isText_sound hF hw
  refine ⟨s, hs, ?_⟩
  rw [← M.laws.strLength_eq]
  exact hF.madeOf h (by rw [List.map_cons, List.map_nil, hs]; rfl)

theorem byLength_sound (hF : F.Knows K) {v : Value M} {n : Int} (hv : integerOf (F.val v) = some n) {l m : Option Int} (h : liesIn l m n = true) :
    liesIn (K.byLength v l m).1 (K.byLength v l m).2 n = true := by
  unfold Knowledge.byLength
  split
  · next s hm =>
    split
    · next ht he =>
      obtain ⟨s, hs, e⟩ := length_sound hF hm ht
      rw [e] at hv; cases hv
      have := of_decide_eq_true (isEmpty_sound hF hs he)
      exact liesIn_lowered h (by omega)
    · next ht he =>
      obtain ⟨s, hs, e⟩ := length_sound hF hm ht
      rw [e] at hv; cases hv
      have := of_decide_eq_false (isEmpty_sound hF hs he)
      exact liesIn_raised h (by omega)
    · exact h
  · exact h

/-- The bounds of an integer, with all that is known of it. -/
def Knowledge.bounds (K : Knowledge M.toSorts) (v : Value M) : Option (Option Int × Option Int) :=
  (K.limits v).map fun (l, m) => let (l, m) := K.byAnswers v l m; K.byLength v l m

theorem bounds_sound (hF : F.Knows K) {v : Value M} {l m : Option Int} (h : K.bounds v = some (l, m)) : ∃ n, integerOf (F.val v) = some n ∧ liesIn l m n = true := by
  unfold Knowledge.bounds at h
  cases hl : K.limits v with
  | none => rw [hl] at h; cases h
  | some b =>
    obtain ⟨l', m'⟩ := b
    rw [hl] at h
    have h : K.byLength v (K.byAnswers v l' m').1 (K.byAnswers v l' m').2 = (l, m) := Option.some.inj h
    obtain ⟨n, hn, h'⟩ := limits_sound hF hl
    have := byLength_sound hF hn (byAnswers_sound hF (limits_seen hF hl) hn h')
    rw [h] at this
    exact ⟨n, hn, this⟩

theorem bounds_seen (hF : F.Knows K) {v : Value M} {b : Option Int × Option Int} (h : K.bounds v = some b) : F.hides v = false := by
  unfold Knowledge.bounds at h
  cases hl : K.limits v with
  | none => rw [hl] at h; cases h
  | some b => exact limits_seen hF hl

/-! ## The unknown that is asked about -/

/-- The unknown that says which integer another one is. A Number can come of a mathematical value, and the other way round, and both are asked the same. -/
def Knowledge.root (K : Knowledge M.toSorts) (v : Value M) : Value M :=
  match K.madeOf v with
  | some (.toNumber, [.real x]) => match K.limits (.real x) with
    | some (l, m) => match areExact l m with
      | true => .real x
      | false => v
    | none => v
  | some (.toMath, [.sym r]) => match K.limits (.sym r) with
    | some _ => .sym r
    | none => v
  | _ => v

/-- An unknown mathematical value that is an integer is one. -/
theorem real_integer {x : RealTerm} {n : Int} (hh : F.hides (.real x) = false) (h : integerOf (F.val (.real x)) = some n) : F.val (.real x) = .math (.int n) := by
  rcases integerOf_cases h with e | ⟨y, e, _⟩
  · exact e
  · rcases F.real_cases hh with e' | ⟨m, e'⟩ <;> rw [e'] at e <;> cases e

theorem sym_integer {r : Ref} {n : Int} (h : integerOf (F.val (.sym r)) = some n) : ∃ x, F.val (.sym r) = .num x ∧ M.numView x = .real n := by
  obtain ⟨⟨w, hl⟩, e⟩ := F.val_sym_lang r
  rw [e] at h ⊢
  rcases integerOf_cases h with e' | h
  · cases e'; cases hl
  · exact h

theorem root_sound (hF : F.Knows K) {v : Value M} {n : Int} (hv : integerOf (F.val v) = some n) : integerOf (F.val (K.root v)) = some n := by
  unfold Knowledge.root
  split
  · next x hm =>
    split
    · next l m hl =>
      split
      · next he =>
        obtain ⟨k, hk, hb⟩ := limits_sound hF hl
        have e := hF.madeOf hm (by rw [List.map_cons, List.map_nil, real_integer (limits_seen hF hl) hk]; rfl)
        rw [e, integerOf_num (areExact_sound he hb)] at hv
        rw [hk]; exact hv
      · exact hv
    · exact hv
  · next r hm =>
    split
    · next b hl =>
      obtain ⟨l, m⟩ := b
      obtain ⟨k, hk, _⟩ := limits_sound hF hl
      obtain ⟨x, e, hx⟩ := sym_integer hk
      have e := hF.madeOf hm (w := .math (.int k)) (by rw [List.map_cons, List.map_nil, e]; simp only [Op.value, numMath_whole hx, Option.map_some])
      rw [e] at hv
      rw [hk]; exact hv
    · exact hv
  · exact hv

/-- An integer as an unknown and what is added to it. One that is known is added to nothing. -/
def Knowledge.place (K : Knowledge M.toSorts) (v : Value M) : Option (Value M) × Int :=
  match integerOf v with
  | some n => (none, n)
  | none => match K.madeOf v with
    | some (.sum, [.real x, .math (.int n)]) => match K.limits (.real x) with
      | some _ => (some (.real x), n)
      | none => (some v, 0)
    | _ => (some v, 0)

/-- What a place says of an integer. -/
def IsAt (F : Filling M.toSorts) (p : Option (Value M) × Int) (n : Int) : Prop :=
  match p with
  | (none, k) => n = k
  | (some b, k) => integerOf (F.val b) = some (n - k)

theorem place_sound (hF : F.Knows K) {v : Value M} {n : Int} (hv : integerOf (F.val v) = some n) : IsAt F (K.place v) n := by
  have itself : IsAt F (some v, 0) n := by show integerOf (F.val v) = some (n - 0); rw [Int.sub_zero]; exact hv
  unfold Knowledge.place
  split
  · next k hk => rw [integerOf_known hk, hk] at hv; cases hv; exact rfl
  · split
    · next x k hm =>
      split
      · next b hl =>
        obtain ⟨l, m⟩ := b
        obtain ⟨j, hj, _⟩ := limits_sound hF hl
        rw [hF.madeOf hm (w := .math (.int (j + k))) (by rw [List.map_cons, List.map_cons, List.map_nil, real_integer (limits_seen hF hl) hj]; rfl)] at hv
        cases hv
        show integerOf (F.val (.real x)) = some (j + k - k)
        rw [hj, Int.add_sub_cancel]
      · exact itself
    · exact itself

/-! ## Comparisons -/

/-- Whether an unknown integer is less than a known one, when that is known. Whether the length of a String is less than 1 is whether the String is empty. -/
def Knowledge.isBelow (K : Knowledge M.toSorts) (v : Value M) (c : Int) : Told M.toSorts Bool :=
  match K.bounds v with
  | none => .error none
  | some (l, m) => match isAtLeast l m c with
    | some yes => .ok !yes
    | none => match likewise v c, K.madeOf v with
      | some w, some (.length, [s]) => match decide (c = 1) && K.isText s with
        | true => K.isEmpty s
        | false => K.answer .less [v, w]
      | some w, _ => K.answer .less [v, w]
      | none, _ => .error none

theorem isBelow_sound (hF : F.Knows K) {v : Value M} {n c : Int} {b : Bool} (hv : integerOf (F.val v) = some n) (h : K.isBelow v c = .ok b) : decide (n < c) = b := by
  have asked (hh : F.hides v = false) {w : Value M} (hw : likewise v c = some w) (h : K.answer .less [v, w] = .ok b) : decide (n < c) = b := by
    obtain ⟨e, hc, kind⟩ := likewise_sound hh hv hw
    exact hF.answer h (by rw [List.map_cons, List.map_cons, List.map_nil, e]; exact less_value hv hc kind)
  unfold Knowledge.isBelow at h
  split at h
  · cases h
  · next l m hb =>
    obtain ⟨k, hk, hl⟩ := bounds_sound hF hb
    have hh := bounds_seen hF hb
    rw [hv] at hk; cases hk
    split at h
    · next yes hy =>
      cases h
      rw [← isAtLeast_sound hl hy, ← decide_not]
      exact decide_eq_decide.2 Int.not_le.symm
    · split at h
      · next w s hw hm =>
        split at h
        · next hc =>
          rw [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨rfl, ht⟩ := hc
          obtain ⟨t, hs, e⟩ := length_sound hF hm ht
          rw [e] at hv; cases hv
          rw [← isEmpty_sound hF hs h]
          exact decide_eq_decide.2 (by omega)
        · exact asked hh hw h
      · next hw _ => exact asked hh hw h
      · cases h

/-- The same for the unknown of a place, which can be another one with the other sign. -/
def Knowledge.isUnder (K : Knowledge M.toSorts) (v : Value M) (c : Int) : Told M.toSorts Bool :=
  match K.madeOf v with
  | some (.minus, [.real x]) => match K.limits (.real x) with
    | some _ => (K.isBelow (K.root (.real x)) (1 - c)).map not
    | none => K.isBelow (K.root v) c
  | _ => K.isBelow (K.root v) c

/-- What a result is made of, when it was made. -/
theorem map_ok {ε α β : Type} {f : α → β} {x : Except ε α} {b : β} (h : x.map f = .ok b) : ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error => cases h
  | ok a => cases h; exact ⟨a, rfl, rfl⟩

theorem isUnder_sound (hF : F.Knows K) {v : Value M} {n c : Int} {b : Bool} (hv : integerOf (F.val v) = some n) (h : K.isUnder v c = .ok b) : decide (n < c) = b := by
  unfold Knowledge.isUnder at h
  split at h
  · next x hm =>
    split at h
    · next b' hl =>
      obtain ⟨l, m⟩ := b'
      obtain ⟨k, hk, _⟩ := limits_sound hF hl
      obtain ⟨b', hb, rfl⟩ := map_ok h
      rw [hF.madeOf hm (w := .math (.int (-k))) (by rw [List.map_cons, List.map_nil, real_integer (limits_seen hF hl) hk]; rfl)] at hv
      cases hv
      rw [← isBelow_sound hF (root_sound hF hk) hb, ← decide_not]
      exact decide_eq_decide.2 (by omega)
    · exact isBelow_sound hF (root_sound hF hv) h
  · exact isBelow_sound hF (root_sound hF hv) h

/-- The bounds of an integer, by those of the unknown in its place. -/
def Knowledge.span (K : Knowledge M.toSorts) (v : Value M) : Option (Option Int × Option Int) :=
  match K.place (K.root v) with
  | (none, n) => some (some n, some n)
  | (some b, n) => match K.madeOf b with
    | some (.minus, [.real x]) => (K.bounds (K.root (.real x))).bind fun (l, m) => match K.limits (.real x) with
      | some _ => some (m.map (n - ·), l.map (n - ·))
      | none => none
    | _ => (K.bounds (K.root b)).map fun (l, m) => (l.map (· + n), m.map (· + n))

theorem span_sound (hF : F.Knows K) {v : Value M} {n : Int} {p : Option Int × Option Int} (hv : integerOf (F.val v) = some n) (h : K.span v = some p) : liesIn p.1 p.2 n = true := by
  have at_ := place_sound hF (root_sound hF hv)
  unfold Knowledge.span at h
  split at h
  · next k e => rw [e] at at_; cases h; rw [show n = k from at_]; exact liesIn_self k
  · next b k e =>
    rw [e] at at_
    have at_ : integerOf (F.val b) = some (n - k) := at_
    split at h
    · next x hm =>
      cases hb : K.bounds (K.root (.real x)) with
      | none => rw [hb] at h; cases h
      | some p =>
        obtain ⟨l', m'⟩ := p
        cases hl : K.limits (.real x) with
        | none => rw [hb] at h; simp only [Option.bind_some, hl] at h; cases h
        | some q =>
          rw [hb] at h
          simp only [Option.bind_some, hl] at h
          cases h
          obtain ⟨j, hj, _⟩ := limits_sound hF hl
          rw [hF.madeOf hm (w := .math (.int (-j))) (by rw [List.map_cons, List.map_nil, real_integer (limits_seen hF hl) hj]; rfl)] at at_
          have at_ : -j = n - k := Option.some.inj at_
          obtain ⟨j', hj', hb'⟩ := bounds_sound hF hb
          rw [root_sound hF hj] at hj'; cases hj'
          rw [liesIn_iff] at hb' ⊢
          refine ⟨fun a e => ?_, fun b e => ?_⟩
          · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 e; have := hb'.2 c hc; omega
          · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 e; have := hb'.1 c hc; omega
    · cases hb : K.bounds (K.root b) with
      | none => rw [hb] at h; cases h
      | some p =>
        obtain ⟨l', m'⟩ := p
        rw [hb] at h; cases h
        obtain ⟨j, hj, hb'⟩ := bounds_sound hF hb
        rw [root_sound hF at_] at hj; cases hj
        rw [liesIn_iff] at hb' ⊢
        refine ⟨fun a e => ?_, fun b e => ?_⟩
        · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 e; have := hb'.1 c hc; omega
        · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 e; have := hb'.2 c hc; omega

/-- Whether all integers between two bounds are less than those between two others, when that is so for all, or for none. -/
def areBefore (a b : Option Int × Option Int) : Option Bool :=
  match (match a.2, b.1 with | some m, some l => decide (m < l) | _, _ => false), (match a.1, b.2 with | some l, some m => decide (m ≤ l) | _, _ => false) with
  | true, _ => some true
  | false, true => some false
  | false, false => none

theorem areBefore_sound {p q : Option Int × Option Int} {n k : Int} (hn : liesIn p.1 p.2 n = true) (hk : liesIn q.1 q.2 k = true) {b : Bool} (h : areBefore p q = some b) :
    decide (n < k) = b := by
  rw [liesIn_iff] at hn hk
  unfold areBefore at h
  split at h
  · next hd =>
    cases h
    split at hd
    · next m l hm hl => have := hn.2 m hm; have := hk.1 l hl; have := of_decide_eq_true hd; exact decide_eq_true (by omega)
    · cases hd
  · next hd =>
    cases h
    split at hd
    · next l m hl hm => have := hn.1 l hl; have := hk.2 m hm; have := of_decide_eq_true hd; exact decide_eq_false (by omega)
    · cases hd
  · cases h

/-- Whether an integer is less than a known one, when that is known. -/
def Knowledge.isLessThan (K : Knowledge M.toSorts) (v : Value M) (c : Int) : Told M.toSorts Bool :=
  match K.place (K.root v) with
  | (none, n) => .ok (decide (n < c))
  | (some b, n) => K.isUnder b (c - n)

theorem isLessThan_sound (hF : F.Knows K) {v : Value M} {n c : Int} {b : Bool} (hv : integerOf (F.val v) = some n) (h : K.isLessThan v c = .ok b) : decide (n < c) = b := by
  have hn := place_sound hF (root_sound hF hv)
  unfold Knowledge.isLessThan at h
  split at h
  · next k e => rw [e] at hn; cases h; rw [show n = k from hn]
  · next d k e => rw [e] at hn; rw [← isUnder_sound hF hn h]; exact decide_eq_decide.2 (by omega)

/-- Whether an integer is less than another one, when that is known. -/
def Knowledge.isBefore (K : Knowledge M.toSorts) (v w : Value M) : Told M.toSorts Bool :=
  match K.place (K.root v), K.place (K.root w) with
  | (none, n), (_, _) => (K.isLessThan w (n + 1)).map not
  | (some _, _), (none, m) => K.isLessThan v m
  | (some b, n), (some c, m) => match areOne b c with
    | true => .ok (decide (n < m))
    | false => match K.span v, K.span w with
      | some a, some b => match areBefore a b with
        | some yes => .ok yes
        | none => K.answer .less [v, w]
      | _, _ => K.answer .less [v, w]

theorem isBefore_sound (hF : F.Knows K) {v w : Value M} {n m : Int} (hv : integerOf (F.val v) = some n) (hw : integerOf (F.val w) = some m) (kind : OfOneKind (F.val v) (F.val w))
    {b : Bool} (h : K.isBefore v w = .ok b) : decide (n < m) = b := by
  have hn := place_sound hF (root_sound hF hv)
  have hm := place_sound hF (root_sound hF hw)
  have asked (h : K.answer .less [v, w] = .ok b) : decide (n < m) = b := hF.answer h (by rw [List.map_cons, List.map_cons, List.map_nil]; exact less_value hv hw kind)
  unfold Knowledge.isBefore at h
  split at h
  · next k _ _ e _ =>
    rw [e] at hn
    have hn : n = k := hn
    obtain ⟨b', hb, rfl⟩ := map_ok h
    rw [← isLessThan_sound hF hw hb, hn, ← decide_not]
    exact decide_eq_decide.2 (by omega)
  · next _ _ j _ e' =>
    rw [e'] at hm
    rw [← isLessThan_sound hF hv h, show m = j from hm]
  · next c k d j e e' =>
    rw [e] at hn; rw [e'] at hm
    have hn : integerOf (F.val c) = some (n - k) := hn
    have hm : integerOf (F.val d) = some (m - j) := hm
    split at h
    · next ho =>
      cases h
      rw [areOne_eq ho, hm] at hn
      have hn := Option.some.inj hn
      exact decide_eq_decide.2 (by omega)
    · split at h
      · next a a' ha ha' =>
        split at h
        · next yes hy => cases h; exact areBefore_sound (span_sound hF hv ha) (span_sound hF hw ha') hy
        · exact asked h
      · exact asked h

/-- Whether the unknown of a place is a known integer, when that is known: whether it is less, and whether it is less than the next one. -/
def Knowledge.isJust (K : Knowledge M.toSorts) (v : Value M) (c : Int) : Told M.toSorts Bool :=
  match K.isUnder v c with
  | .ok true => .ok false
  | .ok false => K.isUnder v (c + 1)
  | .error q => .error q

theorem isJust_sound (hF : F.Knows K) {v : Value M} {n c : Int} {b : Bool} (hv : integerOf (F.val v) = some n) (h : K.isJust v c = .ok b) : decide (n = c) = b := by
  unfold Knowledge.isJust at h
  split at h
  · next hb => cases h; have := of_decide_eq_true (isUnder_sound hF hv hb); exact decide_eq_false (by omega)
  · next hb =>
    have := of_decide_eq_false (isUnder_sound hF hv hb)
    rw [← isUnder_sound hF hv h]; exact decide_eq_decide.2 (by omega)
  · cases h

/-- Whether two integers are the same one, when that is known. For two unknowns that can be the same there is no answer here. -/
def Knowledge.isEqual (K : Knowledge M.toSorts) (v w : Value M) : Told M.toSorts Bool :=
  match K.place (K.root v), K.place (K.root w) with
  | (none, n), (none, m) => .ok (decide (n = m))
  | (some b, n), (none, m) => K.isJust b (m - n)
  | (none, n), (some c, m) => K.isJust c (n - m)
  | (some b, n), (some c, m) => match areOne b c with
    | true => .ok (decide (n = m))
    | false => match K.span v, K.span w with
      | some a, some b => match areBefore a b with
        | some true => .ok false
        | _ => match areBefore b a with
          | some true => .ok false
          | _ => .error none
      | _, _ => .error none

theorem isEqual_sound (hF : F.Knows K) {v w : Value M} {n m : Int} (hv : integerOf (F.val v) = some n) (hw : integerOf (F.val w) = some m) {b : Bool} (h : K.isEqual v w = .ok b) :
    decide (n = m) = b := by
  have hn := place_sound hF (root_sound hF hv)
  have hm := place_sound hF (root_sound hF hw)
  unfold Knowledge.isEqual at h
  split at h
  · next k j e e' =>
    rw [e] at hn; rw [e'] at hm
    cases h
    rw [show n = k from hn, show m = j from hm]
  · next c k j e e' =>
    rw [e] at hn; rw [e'] at hm
    have hm : m = j := hm
    rw [← isJust_sound hF hn h, hm]
    exact decide_eq_decide.2 (by omega)
  · next k c j e e' =>
    rw [e] at hn; rw [e'] at hm
    have hn : n = k := hn
    rw [← isJust_sound hF hm h, hn]
    exact decide_eq_decide.2 (by omega)
  · next c k d j e e' =>
    rw [e] at hn; rw [e'] at hm
    have hn : integerOf (F.val c) = some (n - k) := hn
    have hm : integerOf (F.val d) = some (m - j) := hm
    split at h
    · next ho =>
      cases h
      rw [areOne_eq ho, hm] at hn
      have hn := Option.some.inj hn
      exact decide_eq_decide.2 (by omega)
    · split at h
      · next a a' ha ha' =>
        have hn := span_sound hF hv ha
        have hm := span_sound hF hw ha'
        split at h
        · next hy => cases h; have := of_decide_eq_true (areBefore_sound hn hm hy); exact decide_eq_false (by omega)
        · split at h
          · next hy => cases h; have := of_decide_eq_true (areBefore_sound hm hn hy); exact decide_eq_false (by omega)
          · cases h
      · cases h

/-! ## An integer that answers made known -/

/-- The value, or the Number, the String or the integer that an unknown is known to be. -/
def Knowledge.exactly (K : Knowledge M.toSorts) (v : Value M) : Value M :=
  match v with
  | .sym _ | .real _ => match K.limits v, K.span v with
    | some _, some (some l, some m) => match decide (l = m), likewise v l with
      | true, some w => w
      | _, _ => K.actual v
    | _, _ => K.actual v
  | _ => v

theorem exactly_eq (hF : F.Knows K) (v : Value M) : F.val (K.exactly v) = F.val v := by
  have said (v : Value M) : F.val (match K.limits v, K.span v with
      | some _, some (some l, some m) => match decide (l = m), likewise v l with | true, some w => w | _, _ => K.actual v
      | _, _ => K.actual v) = F.val v := by
    split
    · next b l m hl hs =>
      split
      · next w hd hw =>
        obtain ⟨n, hn, _⟩ := limits_sound hF hl
        have lies := span_sound hF hn hs
        obtain ⟨e, hc, kind⟩ := likewise_sound (limits_seen hF hl) hn hw
        have same : n = l := by
          simp only [liesIn, Bool.and_eq_true, decide_eq_true_eq] at lies hd
          omega
        subst same
        rw [e]
        generalize F.val v = u at hn kind
        cases kind with
        | numbers x y => exact congrArg Val.num (eq_of_view (wholeOf_iff.1 hc) (wholeOf_iff.1 hn))
        | integers a b =>
          rcases integerOf_cases hn with e | ⟨_, e, _⟩ <;> cases e
          rcases integerOf_cases hc with e | ⟨_, e, _⟩ <;> cases e
          rfl
      · exact hF.actual v
    · exact hF.actual v
  cases v with
  | sym r => exact said _
  | real x => exact said _
  | _ => rfl

end Facts
