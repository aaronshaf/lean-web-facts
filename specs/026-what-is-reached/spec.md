**ID**: `026-what-is-reached` · **Created**: 2027-01-01 · **Status**: Draft · **Decider**: vjeux · **Owner**: facts · **Builds on**: spec 020; lean-web spec 011

# What a piece of a run can get to

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

A function can change only what it can get to: its arguments, its variables, what is in those, and what it makes. Everybody takes that for granted, and every tool that moves a piece of a program, or leaves one out, needs it. React Compiler skips a piece of a component when its inputs are the same as in the last render, and may do so only when nobody else has changed anything of it since. This spec says it of every step of lean-web's machine, for every program.

## Requirements

- **FR1 — What is in a cell.** `Facts.Memory` MUST say which addresses are in a value, a property, a binding, an activation and a cell of the store, and that each operation of the store changes the cell that it is about, and no other one. That is a structure of laws that a model has to keep, and a theorem for lean-web's exact model.
- **FR2 — No step gets further.** Take any set of objects with no way out of it: what is in one of them is one of them. When the activations, the contexts, the agent and the host have only these, then a step MUST leave every other object as it was, and after it those again MUST have only these and new ones. That holds for all primitives, actions, expressions, conditions and instructions, for the answers that are known without the steps, for CreateIntrinsics, and for the search for garbage, which finds only what somebody holds weakly.
- **FR3 — What is asked of others.** What the steps can't say has to be shown by whoever brings it: an implementation (`Facts.Memory.AnswersInside`) and a host (`Facts.Memory.Reach.HostKeeps`) MUST neither keep nor give away an object that they didn't get. For lean-web's calendars and for the time zones of its engines there MUST be a theorem.
- **FR5 — More garbage.** A store that has the cells of another one where they were, and maybe others behind them, MUST be related to it as a world with its cells elsewhere is (spec 020 FR2), when nothing leads out of the first one. So no step can tell whether somebody has left more behind.
- **FR6 — What a run with unknowns doesn't name.** A run with unknowns (spec 020 FR8) stands for real ones, and those can have cells of which it says nothing. While both go along, no step of the real run MUST change one of these. So whoever follows a run with an unknown in the place of a function can keep the function's variables in such cells.
- **FR4 — What is refused.** For an implementation and a host that do something else there MUST be an example that isn't one of these.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `class Facts.Memory.Holds`, `structure Facts.Memory.CellLaws`, `theorem Facts.Memory.exact_cells` | proof |
| FR2 | `theorem Facts.Memory.came`, which is `theorem Facts.Memory.Reach.step_ends` for one set; its parts are `run_gives` (primitives), `act_acts` (actions), `eval_gives`, `test_keeps`, `answer_goes` (answers without the steps), `createIntrinsics_keeps`, `garbage_in` and `collect_goes` in `Facts.Memory.Reach` | proof |
| FR3 | `theorem Facts.Memory.answers_inside`, `instance Facts.Memory.zones_own` | proof |
| FR5 | `theorem Facts.Memory.more` for the exact store; `theorem Facts.step_goes` goes on from there | proof |
| FR6 | `theorem Facts.Memory.kept_fills`, with `theorem Facts.Memory.answers_add` for lean-web's answers; `theorem Facts.step_goes` goes on from there | proof |
| FR4 | `lean/Example/Memory.lean` | conformance |

## Decision log

### DEC-1 — For any notion of what can be reached

The lemmas speak of a `Facts.Memory.Reach`: which objects somebody can get to in a store, and in which stores that makes sense, with the few things that have to hold when something is made or changed. So one proof serves for all such notions, and a new primitive in lean-web needs one new lemma.

### DEC-3 — What is there

An object is there when the store has given out its address. In a store that a run makes there is a cell at each of these. lean-web's type of stores doesn't say so, but then nothing here needs to ask for it.

### DEC-2 — A stop counts, too

A program can go on after a limit: where the stack is full it gets an error that it can catch. So the lemmas say of the store behind a fault what they say of any other one.
