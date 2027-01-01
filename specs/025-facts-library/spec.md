**ID**: `025-facts-library` · **Created**: 2026-12-31 · **Status**: Draft · **Decider**: vjeux · **Owner**: facts · **Builds on**: spec 020; lean-web spec 011

# Facts: what is proved of every run of a program

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

vjeux, Dec 31 2026: "Please write it in a way that we can build a really good library for a lot of use cases down the line." The minifier is the first user of `Facts`. Others could be a compiler that chooses data structures by what is known of the values, or a tool that finds code that never runs. So `Facts` says what holds of runs, and nothing of what somebody does with it.

## Requirements

- **FR1 — Apart.** The library MUST know nothing of the tools that use it. lean-web is its only dependency.
- **FR2 — A run with unknowns may refuse.** A function that runs with unknowns MUST be allowed to refuse any step, and then nothing is said. What it does give MUST hold for every value that the unknowns can have.
- **FR3 — Kinds of facts.** What is known of an unknown is a `Facts.Shape`: a Number, a Number that is an integer and neither *-0* nor *NaN*, a String that is not longer than so many code units, or an integer that is a mathematical value. An integer can have a least and a greatest value. A new shape MUST need only its answers to a fixed list of questions, each with a proof. In a run, an unknown value of the language has a Symbol in its place, and an unknown mathematical value a real number that no step makes.
- **FR4 — Terms.** What is computed of unknowns SHOULD be an entry in a table of terms (the count, the count plus 1, the text of that), so that two runs that compute the same term show the same for every value. Whoever makes the table is not trusted. Strings that are put together in another order of steps are the same String, so a concatenation MUST be looked up in a normal form: the parts of its parts, known Strings side by side as one, and no empty String. So are the two Numbers of a sum, a product, and of `&`, `^` and `|`: always in the same order. An integer that is a mathematical value is an unknown with a known integer added to it, so that `n + 1 - 1` is `n`. What is known of a term SHOULD say between which integers it lies, if it is one: a count from 0 to 2^53 stays one when 1 is added to it, since the Number of 2^53 + 1 is that of 2^53 (`Facts.Bounds`).
- **FR5 — Summaries.** What an algorithm of the standard returns for unknown arguments MUST be a theorem about its steps, stated once for each algorithm, for any program that has these steps. What it leaves behind in the store is garbage.
- **FR6 — Cases.** Where the next step depends on an unknown, such as whether the count is more than 10, a run MUST be done once for each answer, and the answer is one thing more that is known there. A tree of `Facts.Cases` says which questions are asked and which terms are computed on the way to each leaf. What a check finds right at every leaf MUST be a theorem for every value of the unknowns. Whoever makes the tree is not trusted. Two programs that want to know the same SHOULD ask the same: whether two values are the same is one question for all comparisons that say the same of them, in whichever order the values come. Where an answer says which Number or String an unknown is, the run MUST go on with that one in its place, and what surely isn't the same SHOULD NOT be asked: the text of a Number is not the name of a method. So a list that is read at an unknown index has one leaf for each of its elements, and one where there is none (`Facts.Apart`). Where a run stops, `Facts.Lacking` says what it would have to know. About an integer there is one kind of question, whether it is less than a known one, and it is asked of the same unknown whatever was added to it: `n >= 10` and `n > 9` are one question, and so are `s.length === 0` and `s === ""`. Each answer is a bound of the integer, and what the bounds say MUST NOT be asked (`Facts.Integers`, `Facts.Quantities`). The length of an unknown String is such an integer. So are the places where the parts of a concatenation begin, and nothing has to be asked for what is cut out of it but whether the places are in the String (`Facts.Lengths`).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `lakefile.toml` has one `require` | review |
| FR2 | `inductive Facts.Alike`, `theorem Facts.eval_alike`, `theorem Facts.test_alike`, `theorem Facts.act_alike`, `theorem Facts.step_goes`, `theorem Facts.needs_calls` (what can happen where a run waits); in lean-js-minifier `lake exe minify-check click tests/click/list.js tests/click/list/*.js` (yes to a page that counts in a list, whose keys are parsed as numbers on the way, written shorter and with a loop; no to one that adds before it counts, and one with a longer list), and the same with `tests/click/parameters.js tests/click/parameters/*.js` (yes to functions with parameters, whose arguments a generator binds, and one that a list calls; no to one that passes the count of before, and one that takes another argument) | proof, conformance |
| FR3 | `theorem Facts.Shape.isA_sound`, `theorem Facts.Filling.Knows.val_has` | proof |
| FR4 | `theorem Facts.Op.shape_sound`, `theorem Facts.Filling.Knows.withTerms`, `theorem Facts.join_sound`, `theorem Facts.join_gives`, `theorem Facts.trim_gives`, `theorem Facts.ofNumbers_sound`, `theorem Facts.numberOf_has`; in lean-js-minifier `tests/click/counter/same-template.js`, `same-pieces.js` and `other-space.js` | proof, conformance |
| FR5 | `theorem Facts.Summary.all_right` (the text of a Number from `theorem Facts.string_of_number`, the operations on Numbers from `Facts.Calculating`, the functions of Math from `Facts.Rounding`, the comparisons from `Facts.Comparing`), `theorem Facts.Exact.follow_sound`; that the page has these steps: `theorem Minify.Click.has_steps`; in lean-js-minifier `lake exe minify-check click tests/click/operators.js tests/click/operators/*.js` (yes to a page that calculates with a Number of the last click, written shorter, and with the Numbers in another order; no to one that shifts with `>>` in place of `>>>`, one that divides the other way round, and one that leaves out a sign), and the same with `tests/click/rounding.js tests/click/rounding/*.js` (yes to a page that rounds with functions of Math, written shorter; no to one that rounds another way, and one that leaves out `Math.abs`) | proof, conformance |
| FR6 | `theorem Facts.Filling.Knows.assume`, `theorem Facts.Cases.goTo_sound`, `theorem Facts.Cases.goTo_same`; of the questions `theorem Facts.comparedUnknown_sound`, `theorem Facts.isOrdered_sound`, `theorem Facts.isBefore_sound`, `theorem Facts.isEqual_sound`, `theorem Facts.bounds_sound`, `theorem Facts.isOneOfByValue_sound`, `theorem Facts.compareOrderByValue_says`, `theorem Facts.lengthOf_sound`, `theorem Facts.substring_sound`, `theorem Facts.areApart_sound`, `theorem Facts.isKey_sound`, `theorem Facts.Summary.less_right` and `theorem Facts.Summary.truth_right`; of what an answer says `theorem Facts.Filling.Knows.actual`, `theorem Facts.exactly_eq`. TODO a script with a condition in `tests/click` | proof |

## Decision log

### DEC-2 — A repository of its own

vjeux, Dec 31 2026: "Can you split the repo into two, lean-web-facts and lean-js-minifier". The numbers of the two specs are those that they had there, since the code names them.

### DEC-1 — A library of its own

vjeux, Dec 31 2026, on helpers for the proofs: "No, keep it going. Please write it in a way that we can build a really good library for a lot of use cases down the line."
