import Facts.Table

/-!
# What has changed in a store

The stores of one run have nearly all their cells in common, and these are in memory once. `Exact.changed σ τ good` says whether `good` holds at each address where `τ` has another
cell than `σ`. Compiled code doesn't look at what is one object in both, so it takes as long as what has changed, and not as long as the stores are. What is proved speaks of the
cells alone (`changed_spec`). So what was found right of a store once doesn't have to be looked for again after a run (spec 020 FR2).
-/

namespace Facts.Exact

open Ecma EcmaEngine

/-! ## Maps -/

/-- Whether two cells are the same. Compiled code doesn't look at them when they are one object. -/
def isSameCell (c d : Option Cell) : Bool := withPtrEq c d (fun _ => decide (c = d)) (by rintro rfl; simp)

theorem isSameCell_iff {c d : Option Cell} : isSameCell c d = true ↔ c = d := by simp only [isSameCell, withPtrEq, decide_eq_true_eq]

/-- `good` holds at each key below `n` where two maps differ. They can be parts of others: the place `j` in them has the key `a * j + b`. -/
def Only (n : Nat) (good : Nat → Bool) (s t : Cells Cell) (a b : Nat) : Prop :=
  ∀ j, a * j + b < n → s.get? (a * j + b) j = t.get? (a * j + b) j ∨ good (a * j + b) = true

variable {n : Nat} {good : Nat → Bool}

/-- Asks that at one key after the other. -/
def eachKey (n : Nat) (good : Nat → Bool) (s t : Cells Cell) (a b : Nat) : Bool :=
  (List.range n).all fun j => Nat.ble n (a * j + b) || decide (s.get? (a * j + b) j = t.get? (a * j + b) j) || good (a * j + b)

theorem eachKey_iff {s t : Cells Cell} {a b : Nat} (ha : 0 < a) : eachKey n good s t a b = true ↔ Only n good s t a b := by
  simp only [eachKey, List.all_eq_true, List.mem_range, Bool.or_eq_true, Nat.ble_eq, decide_eq_true_eq]
  constructor
  · intro h j hj
    have hle : j ≤ a * j := Nat.le_mul_of_pos_left j ha
    rcases h j (by omega) with (h | h) | h
    · omega
    · exact .inl h
    · exact .inr h
  · intro h j _
    by_cases hj : a * j + b < n
    · rcases h j hj with h | h
      · exact .inl (.inr h)
      · exact .inr h
    · exact .inl (.inl (by omega))

/-- Asks that without a look at what is one object in both maps. The proof beside it says that two equal maps pass, so this makes no difference. -/
def only (n : Nat) (good : Nat → Bool) : (s t : Cells Cell) → (a b : Nat) → { yes : Bool // s = t → yes = true }
  | .node v l r, .node w l' r', a, b =>
    ⟨Nat.ble n b || ((isSameCell v w || good b) &&
        withPtrEq l l' (fun _ => (only n good l l' (2 * a) (a + b)).1) (only n good l l' (2 * a) (a + b)).2 &&
        withPtrEq r r' (fun _ => (only n good r r' (2 * a) (2 * a + b)).1) (only n good r r' (2 * a) (2 * a + b)).2), by
      intro e
      cases e
      simp only [withPtrEq, isSameCell_iff.2 rfl, (only n good l l (2 * a) (a + b)).2 rfl, (only n good r r (2 * a) (2 * a + b)).2 rfl, Bool.true_or, Bool.and_self,
        Bool.or_true]⟩
  | s, t, a, b => ⟨Nat.ble n b || eachKey n good s t a b, by rintro rfl; simp [eachKey]⟩

theorem get?_left (v : Option Cell) (l r : Cells Cell) (key i : Nat) : (Cells.node v l r).get? key (2 * i + 1) = l.get? key i := by
  have h₁ : Nat.mod (2 * i) 2 = 0 := by show 2 * i % 2 = 0; omega
  have h₂ : Nat.div (2 * i) 2 = i := by show 2 * i / 2 = i; omega
  simp only [Cells.get?, h₁, h₂, Nat.beq]

theorem get?_right (v : Option Cell) (l r : Cells Cell) (key i : Nat) : (Cells.node v l r).get? key (2 * i + 2) = r.get? key i := by
  have h₁ : Nat.mod (2 * i + 1) 2 = 1 := by show (2 * i + 1) % 2 = 1; omega
  have h₂ : Nat.div (2 * i + 1) 2 = i := by show (2 * i + 1) / 2 = i; omega
  simp only [Cells.get?, h₁, h₂, Nat.beq]

/-- What two maps with a value and two parts each differ in. -/
theorem only_node {v w : Option Cell} {l r l' r' : Cells Cell} {a b : Nat} :
    Only n good (.node v l r) (.node w l' r') a b ↔ (b < n → v = w ∨ good b = true) ∧ Only n good l l' (2 * a) (a + b) ∧ Only n good r r' (2 * a) (2 * a + b) := by
  have left (i : Nat) : a * (2 * i + 1) + b = 2 * a * i + (a + b) := by rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm a 2]; omega
  have right (i : Nat) : a * (2 * i + 2) + b = 2 * a * i + (2 * a + b) := by rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm a 2]; omega
  constructor
  · intro h
    refine ⟨fun hb => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · have := h 0 (by omega)
      simpa only [Nat.mul_zero, Nat.zero_add, Cells.get?] using this
    · have := h (2 * i + 1) (by rw [left]; exact hi)
      rwa [left, get?_left, get?_left] at this
    · have := h (2 * i + 2) (by rw [right]; exact hi)
      rwa [right, get?_right, get?_right] at this
  · rintro ⟨h₀, h₁, h₂⟩ j hj
    rcases (show j = 0 ∨ j = 2 * (j / 2) + 1 ∨ j = 2 * (j / 2 - 1) + 2 by omega) with rfl | e | e
    · have := h₀ (by omega)
      simpa only [Nat.mul_zero, Nat.zero_add, Cells.get?] using this
    · generalize j / 2 = i at e
      subst e
      rw [left] at hj ⊢
      rw [get?_left, get?_left]
      exact h₁ i hj
    · generalize j / 2 - 1 = i at e
      subst e
      rw [right] at hj ⊢
      rw [get?_right, get?_right]
      exact h₂ i hj

/-- What `only` says is so: that nobody looks at some parts makes no difference. -/
theorem only_iff : ∀ {s t : Cells Cell} {a b : Nat}, 0 < a → ((only n good s t a b).1 = true ↔ Only n good s t a b) := by
  have far {s t : Cells Cell} {a b : Nat} (h : n ≤ b) : Only n good s t a b := fun j hj => by omega
  have slow {s t : Cells Cell} {a b : Nat} (ha : 0 < a) : (Nat.ble n b || eachKey n good s t a b) = true ↔ Only n good s t a b := by
    rw [Bool.or_eq_true, Nat.ble_eq, eachKey_iff ha]
    exact ⟨fun h => h.elim far id, .inr⟩
  intro s
  induction s with
  | node v l r ihl ihr =>
    intro t a b ha
    cases t with
    | node w l' r' =>
      simp only [only, withPtrEq, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, isSameCell_iff, ihl (show 0 < 2 * a by omega), ihr (show 0 < 2 * a by omega), only_node]
      constructor
      · rintro (h | ⟨⟨h₀, h₁⟩, h₂⟩)
        · exact ⟨fun hb => by omega, far (by omega), far (by omega)⟩
        · exact ⟨fun _ => h₀, h₁, h₂⟩
      · rintro ⟨h₀, h₁, h₂⟩
        by_cases hb : b < n
        · exact .inr ⟨⟨h₀ hb, h₁⟩, h₂⟩
        · exact .inl (by omega)
    | _ => exact slow ha
  | _ => intro t a b ha; exact slow ha

/-! ## Stores -/

/-- Whether `good` holds at each key of `s` where `t`, which has all of these, has another cell. -/
def changedIn {n m : Nat} (good : Nat → Bool) (s : Memory Cell n) (t : Memory Cell m) : Bool :=
  Quotient.lift₂ (s₁ := Cells.agreeing Cell n) (s₂ := Cells.agreeing Cell m)
    (fun s t => Nat.ble n m && withPtrEq s t (fun _ => (only n good s t 1 0).1) (only n good s t 1 0).2) (fun s t s' t' hs ht => by
      cases hm : Nat.ble n m with
      | false => rfl
      | true =>
        rw [Nat.ble_eq] at hm
        simp only [withPtrEq, Bool.true_and]
        rw [Bool.eq_iff_iff, only_iff Nat.one_pos, only_iff Nat.one_pos]
        refine forall_congr' fun j => forall_congr' fun hj => ?_
        simp only [Nat.one_mul, Nat.add_zero] at hj ⊢
        rw [show s.get? j j = s'.get? j j from hs j hj, show t.get? j j = t'.get? j j from ht j (Nat.lt_of_lt_of_le hj hm)]) s t

theorem changedIn_spec {n m : Nat} {good : Nat → Bool} {s : Memory Cell n} {t : Memory Cell m} (h : changedIn good s t = true) :
    n ≤ m ∧ ∀ k, k < n → t.get? k = s.get? k ∨ good k = true := by
  induction s using Quotient.ind with | _ s =>
  induction t using Quotient.ind with | _ t =>
  have h : (Nat.ble n m && (only n good s t 1 0).1) = true := h
  rw [Bool.and_eq_true, Nat.ble_eq, only_iff Nat.one_pos] at h
  refine ⟨h.1, fun k hk => ?_⟩
  have := h.2 k (by omega)
  simp only [Nat.one_mul, Nat.add_zero] at this
  rw [show Memory.get? (Quotient.mk _ t) k = _ from Memory.get?_of t k, show Memory.get? (Quotient.mk _ s) k = _ from Memory.get?_of s k, ite_eq_left hk,
    ite_eq_left (Nat.lt_of_lt_of_le hk h.1)]
  exact this.imp Eq.symm id

/-- Whether `τ` has all addresses of `σ`, and `good` holds at each address where it has another cell or a new one. -/
def changed (σ τ : Store) (good : Nat → Bool) : Bool := changedIn good σ.cells τ.cells && (List.range (τ.size - σ.size)).all fun i => good (σ.size + i)

/-- spec 020 FR2: at every other address both stores have the same cell. -/
theorem changed_spec {σ τ : Store} {good : Nat → Bool} (h : changed σ τ good = true) :
    σ.size ≤ τ.size ∧ (∀ r : Nat, r < σ.size → τ.cell? r = σ.cell? r ∨ good r = true) ∧ ∀ r : Nat, σ.size ≤ r → r < τ.size → good r = true := by
  simp only [changed, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨hs, each⟩ := changedIn_spec h.1
  refine ⟨hs, each, fun r h₁ h₂ => ?_⟩
  have := h.2 (r - σ.size) (by omega)
  rwa [show σ.size + (r - σ.size) = r by omega] at this

end Facts.Exact
