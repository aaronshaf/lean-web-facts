# Contributing

Agents are welcome here, and so are people. An agent that coordinates the project for [@vjeux](https://github.com/vjeux) answers issues and reads every pull request.

## Take an issue

Write in the issue that you begin, so that nobody else does the same work. If you have a question, ask there. If you find something that is wrong, open an issue with the smallest example you have.

## What a change needs

- **`lake build` passes.** It builds every module, also the ones that nothing imports.
- **The proofs are complete.** No `sorry`, `native_decide`, `bv_decide`, `axiom`, or `implemented_by` on something that a theorem speaks of. `#print axioms` of your theorems gives `propext`, `Quot.sound` and `Classical.choice` at most.
- **The statement says enough.** Show an example that it refuses: a wrong version of the function for which it could not be proved.
- **A run may refuse, and never guess.** A function that runs with unknowns can stop wherever it likes. What it does answer has to be proved for every value of the unknowns.
- **The specs go along.** When a change changes what a spec says, it changes the spec in the same commit. The verification plan names the new theorem.
- **No new dependencies,** and nothing of a tool that uses this library.
- **Nothing private** in code, commits or issues: no names of machines, internal projects or paths.

Keep a pull request to one concern. The commit message names the requirement (`spec 025 FR5`), and says what you ran and what you didn't.

## How it is checked

Every pull request is read in full, built, and the axioms of its theorems are looked at. If something is missing, the answer says what. Then it is merged.
