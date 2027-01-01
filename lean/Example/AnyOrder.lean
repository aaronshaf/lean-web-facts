import Facts.Ground
import Facts.Said

/-!
An answer of a server has two fields that the page reads, and maybe others. Nobody knows the order. One cell that says something of these two names only stands for all such objects: the
fields can be in either order, and others can be between them. Where all names are said the order counts, since a program can ask for it (spec 027 FR5).
-/

namespace Example.AnyOrder

open Ecma Ecma.Machine EcmaEngine EcmaEngine.Pairs Facts Facts.Exact

def t (s : String) : Text := .ofUnits (s.toList.map Char.toNat)
def yes : Property sorts := .data ⟨.bool true, rfl⟩ true true true
def no : Property sorts := .data ⟨.bool false, rfl⟩ true true true
def key (s : String) : Key sorts := .str (t s)

/-- Something is said of `a` and `b` only. -/
def F : Filling sorts := Filling.allBut (S := sorts) fun _ => some fun s => !(s.units == (t "a").units || s.units == (t "b").units)
/-- All names are said. -/
def All : Filling sorts := Filling.allBut (S := sorts) fun _ => none

/-- The object has `a`, which is *true*, and `b`, which is *false*. -/
def small : Props := [(key "a", yes), (key "b", no)]

/-- Whether an object gives the same for the two names. -/
def finds (qs : Props) : Bool := ["a", "b"].all fun n => decide (lookup Hashed.same (F.key (key n)) qs = (lookup Hashed.same (key n) small).map F.property)
#guard finds [(key "a", yes), (key "b", no)]
#guard finds [(key "b", no), (key "a", yes)]
#guard finds [(key "x", yes), (key "b", no), (key "y", no), (key "a", yes)]
#guard !finds [(key "b", no)]
#guard !finds [(key "a", no), (key "b", no)]
#guard !finds [(key "a", no), (key "b", yes)]

/-- Where all is said the order counts. -/
example : ¬ SameProps All 0 small [(key "b", no), (key "a", yes)] := fun h => by
  have := h.all fun _ => rfl
  revert this; decide +kernel

/-- Where something is unsaid it doesn't. -/
theorem any_order : SameProps F 0 small [(key "x", yes), (key "b", no), (key "y", no), (key "a", yes)] where
  found k hk := by
    cases k with
    | sym s => rfl
    | str s =>
      have hk : (!(s.units == (t "a").units || s.units == (t "b").units)) = false := hk
      simp only [Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq] at hk
      have of (u : Text) (h : s.units = u.units) : s = u := Text.units_inj.1 h
      rcases hk with h | h
      · rw [of _ h]; decide +kernel
      · rw [of _ h]; decide +kernel
  symbols s q hq := by revert hq; simp [key]
  all h := by have := h (t "x"); revert this; decide +kernel

end Example.AnyOrder
