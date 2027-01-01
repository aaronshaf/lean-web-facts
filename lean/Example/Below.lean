import EcmaEngine.KernelProgram
import Facts.Below

/-!
Which algorithms of ES2026 ask something about the activations below their own (`Facts.Asked`). All others go on in the same way whatever called them (spec 020 FR5).
-/

open Ecma Ecma.Machine EcmaEngine.KernelTest Facts

/-- The algorithms that ask a question, by name. A rule or a method of a class of syntax has a number behind the name. -/
def asking (q : Asked) : List String :=
  ((es2026.defs.toList.flatMap (·.2)).filterMap fun (a, _) => if algAsks es2026 a q then some (Name.toString (ownerOf 8 a)) else none).mergeSort

#guard asking .node == ["ResolveBinding"]
#guard asking .strictEval == ["ParseText"]
#guard asking .directEval == ["EarlyErrors@ScriptBody.1"]
#guard asking .json == ["EarlyErrors@ObjectLiteral.2", "EarlyErrors@ObjectLiteral.3", "PropertyDefinitionEvaluation@PropertyDefinition.3"]
#guard asking .sorted == ["SortItems"]
#guard asking .caught == ["EvalDeclarationInstantiation"]
-- Only what engines do differently from the text asks this.
#guard asking .joined == []
-- It takes garbage when a host says so.
#guard asking .garbage == ["#collectGarbage"]

-- Most of the algorithms that multiply do so with mathematical values. Only for BigInts does it matter who asks.
#guard (asking .operator).contains "BigInt::multiply"
