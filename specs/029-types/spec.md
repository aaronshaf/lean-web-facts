**ID**: `029-types` · **Created**: 2027-01-01 · **Status**: Draft · **Decider**: vjeux · **Owner**: blocks · **Builds on**: spec 025, spec 026, spec 028

# Types that hold in every run

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

vjeux, Jan 1 2027: "How many facts did we added? Do we have a full type system now?" There is the layer below one. A run with unknowns says what a program does for every value of the unknowns, one state after the other. It costs as much as the program has states.

A type says one thing of a variable or a property that holds in every run, at every time: it is a Number; it is one of these three texts; it is an object that was made at this place, and nobody changes it after the function that made it has returned. To find such types costs as much as the program has lines. Nobody writes them down: they are found, and then checked. TypeScript believes what people write. Here the check has a theorem.

## Requirements

- **FR1 — What a type is.** A type MUST be a set of values of lean-web's machine, given as data: kinds of values with what is known of them (`Facts.Shape`), single values, objects by the place that makes them, functions by their text, and unions. Of an object it MUST say what each property can have, which ones are always there, and whether somebody writes them later.
- **FR2 — For the whole program.** A **typing** has a type for each variable, each property of the objects of each place, each parameter and each result. `def Facts.Types.check` MUST decide whether every step of the program keeps it, by going once through each algorithm of the program with the types in the place of values.
- **FR3 — One theorem.** `theorem Facts.Types.check_sound` MUST say: when the check says yes of a typing and a start, then in every configuration that the program can come to, whatever is chosen, each variable and each property has a value of its type. It MUST be proved by the machine's primitives and instructions, one case for each, so that it holds for getters, Proxies, built-in functions and everything else that is steps of the standard.
- **FR4 — Who finds them is not trusted.** The search starts with what it sees and widens until the check says yes. A type that is too wide costs a fact, and never makes one wrong.
- **FR5 — Where more is known for a while.** Behind `if (x !== null)` the type of `x` is smaller there. What a test says MUST be used as long as nobody can have written the variable or the property since.
- **FR6 — Facts.** What a user gets is a statement with a proof: this call never throws; this property is always there; this function has no effect; nobody changes an object of this place after this point; this branch never runs. For lean-react-compiler the last but one MUST be strong enough for its rule that nobody changes what a render has made.
- **FR7 — What comes from outside has a type, too.** An answer of a server is a JSON value (spec 027), and nothing more unless somebody says so. So a field of a field that is read without a test is an error that the check reports, with the place.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 to FR7 | TODO | proof, conformance |

## Decision log

### DEC-1 — Beside the runs, not in their place

A run with unknowns knows more: that a flag is set exactly when a count is above 3. A typing is cheaper and holds for programs with states without an end. A certificate for a page (spec 027) SHOULD be able to use the types for what it doesn't follow, such as the code of a library. Coordinator's decision, Jan 1 2027.
