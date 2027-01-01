import Facts.Memory.Gives

/-!
# Each primitive goes no further than what it has

`run_gives`: whatever a primitive gives was in its operands, or can be got to from there, or is new (spec 026 FR2). One of them is left out, the search for garbage: that gives what nobody can
get to any more.
-/

namespace Facts.Memory.Reach

open Ecma Ecma.Machine

variable {M : Model} {G : Reach M} {σ : M.Store} {E : Env M}

set_option hygiene false in
/-- A theorem for each of these. -/
local macro "each" ids:ident* : command => do
  let cmds ← ids.mapM fun id => do
    let f := Lean.mkIdentFrom id (`Ecma.Machine.Prim ++ id.getId)
    let name := Lean.mkIdentFrom id (id.getId.appendAfter "_gives")
    `(command| @[grind ←] theorem $name {args : List (Value M)} (hσ : G.Good σ) (hE : G.Around σ E) (ha : G.In σ args) : G.Gives σ ($f E args σ) := by unfold $f; gives)
  return ⟨Lean.mkNullNode cmds⟩

each
  abs activeFunction add agentRecord allButLast allCodePoints allCodeUnits anyEmptyCell approximate approximatePower asciiLowercase attributeValue base64 bitAnd bitOr bitString32
  bitXor boundValue byteCount bytesAt bytesOfBase64 canonicalPropertyValue characterIndex characterRange charactersWithProperty charSet charSetDifference charSetElements
  charSetIntersection charSetUnion childOf children clamp closest closestDigits closestInteger codePoint codePointCount codePointCountExcluding codePoints codeUnitAt codeUnits
  codeUnitsAsCodePoints complement32 component convert copy covered currentRealm cycle dateTimeString digits div drop elementsWithProperty emptyNode enclosing escapedPattern
  evaluatedNode executionContexts extraWordCharacters fieldNamed first floatFromBytes floatToBytes floor globalProperties goalSymbol implementationChoice indexOf indirection
  integersFromTo integerToBytes integral intrinsicNamed itemsIn join last leadingOnes leadingZeros legacyFunctionsAndLabelled listConcat listLength listOf listSeparator
  localeCompare longestPrefix lowercaseHex max min modulo monthStart mul nativeFunctionSource neg newBuiltinFunction newCodeContext newContext newDataBlock newError newObject
  newPrivateName newRecord newSymbol newWrapper nodesIn normalize numberOf numericValue occurrences ofBitString32 onlyCharacter onlyElement ownArrayIndexKeys ownProperty
  ownStringKeys ownSymbolKeys parent parseDate pi pow propertyDescriptor propertyName radixDigitsEnd radixString realFunction replaceAll replicate reverse roundDownDigits
  roundUpDigits runningContext secondContext seenAsCaller shiftLeft32 shiftLeftBigInt shiftRightSigned32 shiftRightZero32 shortestDecimal shortestDigits signedFromBytes
  simpleCaseFolding singleCharacters slotsOf sortedBy sortedStrings sourceText stringConcat stringLength stringsByLength sub substring substringFrom sumOfSquares symbolRegistry
  tableValue take toBigInt toExtendedMath toLowercase toMath toNumber topScriptContext toString toUppercase trim truncate unfoldedCodePoints unsignedFromBytes uppercaseHex
  utf8Decode utf8Encode yearOfTime

section
variable {args : List (Value M)} (hσ : G.Good σ) (hE : G.Around σ E) (ha : G.In σ args)
include hσ ha

@[grind ←] theorem entries_gives : G.Gives σ (Machine.Prim.entries E args σ) := by
  unfold Machine.Prim.entries
  split
  · next r =>
    rw [in_cons, in_record] at ha
    split
    · next fs hf =>
      have h := pairs_gives (fs := fs) hσ (allFieldsOf_in hσ ha.1 hf)
      exact (newList_gives h.1.1 h.2).before h.1.2
    · trivial
  · trivial

omit ha in
@[grind ←] theorem integerInRadix_gives : G.Gives σ (Machine.Prim.integerInRadix E args σ) := by
  unfold Machine.Prim.integerInRadix
  split
  · simp only
    split
    · grind
    · trivial
  · trivial

@[grind ←] theorem newSharedDataBlock_gives : G.Gives σ (Machine.Prim.newSharedDataBlock E args σ) := by
  unfold Machine.Prim.newSharedDataBlock
  have h := newBlock_gives (G := G) (kind := n%"Shared Data Block") (args := args) hσ
  split
  · next r τ hb =>
    rw [hb] at h
    obtain ⟨hτ, hl, hr⟩ := h
    rw [in_record] at hr
    have h₁ := alloc_goes (G := G) (k := n%"List") (fs := []) hτ (by rw [in_nil]; trivial)
    have h₂ := setElems_goes (G := G) (vs := List.replicate (M.length (M.alloc τ n%"List" []).2 r) (.rest [])) h₁.1.1 h₁.2
      (in_replicate (by rw [in_rest, in_nil]; trivial))
    have h₃ := setField_goes (G := G) (f := n%"Writes") (v := .list (M.alloc τ n%"List" []).1) h₂.1 (h₂.2.has (h₁.1.2.has hr)) (by rw [in_listRef]; exact h₂.2.has h₁.2)
    have later := (h₁.1.2.trans h₂.2).trans h₃.2
    exact ⟨h₃.1, hl.trans later, by rw [in_record]; exact later.has hr⟩
  · exact h

omit ha in
@[grind ←] theorem timeZoneName_gives : G.Gives σ (Machine.Prim.timeZoneName E args σ) := by
  unfold Machine.Prim.timeZoneName
  split
  · split
    · next v τ h => exact G.answers hσ (by simp [Holds.refs]) h
    · trivial
    · grind
  · trivial

@[grind ←] theorem asked_gives {x : Name} : G.Gives σ (Machine.Prim.asked x E args σ) := by
  unfold Machine.Prim.asked
  split
  · next v τ h => exact G.answers hσ ha h
  · trivial
  · trivial

omit hσ ha in
@[grind ←] theorem notYet_gives {x : Name} : G.Gives σ (Machine.Prim.notYet x E args σ) := trivial

omit hσ ha in
@[grind ←] theorem lowered_gives : G.Gives σ (Machine.Prim.lowered E args σ) := trivial

include hE in
/-- spec 026 FR2: what a primitive gives comes from its operands. -/
theorem run_gives (p : Notation.Prim) (hp : p ≠ .garbage) : G.Gives σ (Machine.Prim.run p E args σ) := by
  cases p <;> first | exact absurd rfl hp | (unfold Machine.Prim.run; grind)

end

end Facts.Memory.Reach
