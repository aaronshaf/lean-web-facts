# lean-web-facts

What holds in **every run** of a JavaScript program, proved in Lean. The semantics is that of [lean-web](https://github.com/vjeux/lean-web), which runs the steps of ECMA-262 themselves.

Running a program says what it does for one input. Here a value in a run can be *unknown*: the count is some number. Then one run says what the program does for every number.

```js
clickCount = clickCount + 1;
button.textContent = "Clicked " + clickCount + " times";
```

With A for the count, one run of these two lines gives:

```
A + 1                        is B
the text of B                is C
"Clicked " + C + " times"    is D
the button shows D, and the count is B
```

Put 41 in the place of A. Then B is 42, C is "42" and D is "Clicked 42 times", and that is what lean-web's machine does with 41. `theorem Facts.step_goes` says so for every step of the machine and every value. Where a step has to look at the value, as in `count > 10`, the run is done once for each answer. Where nothing is proved, the run stops, and nothing is claimed.

[lean-js-minifier](https://github.com/vjeux/lean-js-minifier) uses this to prove that a shorter script does the same as the original. It is a library of its own so that other tools that need to know what a program can do can use it, too.

## What is there

All of it is in [lean/Facts](lean/Facts).

- **Unknown values** (`Filling`, `Shape`, `Knows`): an unknown is some Number, some integer between two others, or some String with at most so many code units. A shape answers what the standard asks of a value (is it an object? a String?) when the answer is the same for all. An unknown can also be any value, and a field can hide anything at all. A run goes on with these as long as no step looks at them: a function is called although nothing is known of its [[Environment]] ([lean/Example/Hidden.lean](lean/Example/Hidden.lean)).
- **Names of which nothing is said** (`Filling.unsaid`): two programs have other global variables, so their global objects have other properties. They are one object, and a run goes on until a step asks for one of these names, or for all names ([lean/Example/Unsaid.lean](lean/Example/Unsaid.lean)). The same goes for the variables of an Environment Record.
- **Functions with other code** (`Filling.secret`): an object, a Record or an execution context can keep the fields to itself that only the function's own code uses, such as [[ECMAScriptCode]] and [[Environment]]. So a function and what a tool made of it are one object, until a step looks at one of these fields ([lean/Example/Secret.lean](lean/Example/Secret.lean)).
- **Two objects that are one in the other run** (`Filling.shared`, `Sharing`): one program makes an object each time, and another one keeps the first and takes it again. A run goes on with both as long as it only reads them, and stops at a step that changes one of them or asks whether they are the same ([lean/Example/Sharing.lean](lean/Example/Sharing.lean)).
- **The machine with unknowns** (`Carried`, `Actions`, `Questions`, `Step`): each of lean-web's 200 primitives, 46 actions and 74 predicates has a theorem. A new primitive in lean-web stops the build here until it has one.
- **Terms** (`Terms`, `Concat`): what is computed of unknowns. Two runs that compute the same term have the same value, whatever the unknowns are.
- **Integers** (`Integers`, `Quantities`, `Bounds`, `Lengths`): an unknown integer lies between two others, and each answer to a question brings these closer together. So `n >= 10` and `n > 9` are one question, a count stays between 0 and 2^53, and the length of an unknown String and what is cut out of it are known well enough to go on.
- **Summaries** (`Summary`, `Text`): what an algorithm of the standard returns for every Number, so that a run doesn't have to go through its steps: the operators on Numbers but `**`, comparisons, ToBoolean, ToString, and `Math.floor`, `ceil`, `round`, `trunc`, `abs` and `sqrt`.
- **Cases** (`Cases`): one run for each answer to a question about an unknown, and the theorem that puts them together.
- **Following a run** (`Follow`, `Within`, `Table`, `Compose`): until the program waits for something from outside. Where the cells are in memory, and what garbage lies between them, makes no difference.
- **Two runs of the machine itself** (`Relate`): where nothing is unknown, the step with unknowns is lean-web's own. So two runs from the same state do the same with the same choices, wherever their cells are and whatever garbage is between them. Both stop where one does, for the same reason.
- **What called it** (`Below`): a piece of a run, such as the call of a function, goes on in the same way whatever called it. Few algorithms of the standard ask for that, and a check finds them: ResolveBinding wants to know which Parse Node is being evaluated, and a text can be that of a direct `eval` ([lean/Example/Below.lean](lean/Example/Below.lean)).
- **What it can get to** (`Memory/`): a step changes only what the activations, the contexts and the host have a way to, and gives away nothing else. So an object that only others have is as it was after the call, whatever the function does ([lean/Example/Memory.lean](lean/Example/Memory.lean)).
- **Calls that are run alone** (`Alone`, `Pieces`, `Calls`): a sort calls its comparison many times. When one run of that call changes nothing that was there, it says what every later call gives, in any run of the page ([lean/Example/Calls.lean](lean/Example/Calls.lean)).
- **What has changed** (`Changed`, `Ground`): a page has 23,000 cells before its first script, and a click changes a few. A check looks only at these.
- **lean-web's page** (`Web/`): the operations that the web's standards ask of a host, with microtasks, tasks and timers.
- **Calls that are run once** (`Alone`, `Pieces`, `Calls`): a call that changes nothing of what was there gives the same value whenever it comes, so one run stands for all later ones ([lean/Example/Calls.lean](lean/Example/Calls.lean)).
- **Syntax** (`Syntax/`): a typed syntax tree for all of ES2026 with Annex B, read from lean-web's parse, and printed as the shortest text that means the same. It has no theorems: what was printed can be parsed again and compared.

Every theorem rests on `propext`, `Quot.sound` and `Classical.choice` alone, and on lean-web's model of JavaScript being right.

## What is missing

Nothing can be said yet of an unknown that is a BigInt or an object, so a run stops where a step looks at one. Many built-in functions stop a run when they get an unknown. Three larger things are begun or planned:

- **What comes from outside** ([spec 027](specs/027-from-outside/spec.md)): timers, answers of a server and typed text beside clicks, in every order, on a page that lean-web loads itself. With that a page can be proved to break for no answer, or an answer is shown that breaks it.
- **States without an end** ([spec 028](specs/028-without-an-end/spec.md)): lists of any length, and loops over them that are run once for all elements.
- **Types that hold in every run** ([spec 029](specs/029-types/spec.md)): found by a search, checked by a theorem, for every variable and property of a program.

 The [issues](https://github.com/vjeux/lean-web-facts/issues) say what would help next, and [CONTRIBUTING.md](CONTRIBUTING.md) how to go about it.

## Use it from Lean

In your `lakefile.toml`, with the [lean-toolchain](lean-toolchain) of this repository or Lean's own release of the same version:

```toml
[[require]]
name = "lean-web-facts"
git = "https://github.com/vjeux/lean-web-facts"
rev = "main"
```

```lean
import Facts.Shape

open Ecma Ecma.Machine Ecma.Notation Facts

/-- Some number is no object, whichever it is. -/
example : Shape.number.isA .object = some false := rfl

/-- Whether it is 3 depends on the number, so there is no answer. -/
example : Shape.number.isA (.lit (.number (.rational 3 1))) = none := rfl

/-- What a shape answers is so for every value that has it, in every store. -/
example {M : Model} {v : Value M} (h : Shape.number.Has v) (E : Env M) (σ : M.Store) : isAIn false E σ .object v = false :=
  Shape.isA_sound h E σ rfl
```

The build checks this example ([lean/Example/Readme.lean](lean/Example/Readme.lean)).

To read a program, change it and print it:

```lean
import Facts.Syntax.Print
import Facts.Syntax.Read
import Facts.Syntax.Walk

open Facts Facts.Syntax

/-- The tree of a script. -/
def read (text : String) : Except String Script := do
  let src := Source.ofString text
  match parseScript src with
  | .error e => .error (reprStr e)
  | .ok tree => viewOf src tree

/-- Each product of two numbers as one number. -/
def multiplied : Script → Script := mapped fun
  | .binary .mul (.num x) (.num y) => .num (x * y)
  | e => e
```

`print (multiplied p)` makes `var answer=42;print(answer)` of `var answer = ( 6 * 7 ) ; print( answer ) ;`. The build runs that, too ([lean/Example/Syntax.lean](lean/Example/Syntax.lean)).

## Build it

You need [elan](https://github.com/leanprover/elan), which brings Lean.

```
git clone https://github.com/vjeux/lean-web-facts && cd lean-web-facts
lake build
```

The specs say what has to hold: [relations between runs](specs/020-machine-relations/spec.md), [what the library is](specs/025-facts-library/spec.md), [what a piece of a run can get to](specs/026-what-is-reached/spec.md), and [syntax and printing](specs/050-syntax-and-printing/spec.md).

MIT licensed.
