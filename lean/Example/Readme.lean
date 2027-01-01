import Facts.Shape

/-! The example of the README. -/

open Ecma Ecma.Machine Ecma.Notation Facts

/-- Some number is no object, whichever it is. -/
example : Shape.number.isA .object = some false := rfl

/-- Whether it is 3 depends on the number, so there is no answer. -/
example : Shape.number.isA (.lit (.number (.rational 3 1))) = none := rfl

/-- What a shape answers is so for every value that has it, in every store. -/
example {M : Model} {v : Value M} (h : Shape.number.Has v) (E : Env M) (σ : M.Store) : isAIn false E σ .object v = false :=
  Shape.isA_sound h E σ rfl
