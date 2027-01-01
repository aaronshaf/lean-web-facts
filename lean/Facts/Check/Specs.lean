import Facts.Check.Axioms

/-!
# Names that a verification plan uses

`facts-check specs [folder]` reads every `specs/**/*.md` (or `folder`) and fails when a name the verification plan writes as `theorem Facts…`, `def Facts…` or `inductive Facts…` is
not there. A name after `TODO` is still to be proved, and is not looked at. Libraries may be given after the folder.
-/

open Lean

namespace Facts.Check.Specs

/-- Names of one piece of a verification plan. A piece with `TODO` is still to be proved. -/
def namesInPiece (piece : String) : Array Name := Id.run do
  if (piece.splitOn "TODO").length > 1 then return #[]
  let mut out := #[]
  for kind in ["theorem ", "def ", "inductive ", "abbrev "] do
    let mut rest := piece
    while (rest.splitOn kind).length > 1 do
      match rest.splitOn kind with
      | _ :: later =>
        let body := kind.intercalate later
        let name := (body.takeWhile fun c => c.isAlphanum || c == '.' || c == '_').toString
        if (name.startsWith "Facts." || name.startsWith "Example.") && !name.endsWith "." then
          out := out.push name.toName
        rest := (body.drop name.length).toString
      | _ => rest := ""
  return out

/-- Names of one line of a verification plan. A cell that still has a `TODO` is not looked at. -/
def namesInLine (line : String) : Array Name :=
  (line.splitOn "|").foldl (init := #[]) fun all cell =>
    if (cell.splitOn "TODO").length > 1 then all
    else (cell.splitOn ";").foldl (init := all) fun all piece => all ++ namesInPiece piece

/-- The verification plan of a spec, or the whole file when there is none. -/
def planOf (text : String) : String :=
  match text.splitOn "## Verification plan" with
  | _ :: plan :: _ =>
    match plan.splitOn "\n## " with
    | body :: _ => body
    | [] => plan
  | _ => text

/-- Names of a markdown file. -/
def namesIn (text : String) : Array Name :=
  (planOf text).splitOn "\n" |>.foldl (init := #[]) fun all line => all ++ namesInLine line

/-- Every markdown file under `root`. -/
def markdown (root : System.FilePath) : IO (Array System.FilePath) := do
  if !(← root.isDir) then
    if root.extension == some "md" then return #[root]
    return #[]
  let mut stack := #[root]
  let mut out := #[]
  while !stack.isEmpty do
    let dir := stack.back!
    stack := stack.pop
    for entry in (← dir.readDir) do
      if ← entry.path.isDir then
        stack := stack.push entry.path
      else if entry.path.extension == some "md" then
        out := out.push entry.path
  return out

/-- Whether `n` is a theorem or a definition of `env`. -/
def present (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.thmInfo _) | some (.defnInfo _) | some (.inductInfo _) | some (.opaqueInfo _) => true
  | _ => false

/-- Read `folder` and check the names of `libraries`. -/
def check (folder : String) (libraries : List String) : IO UInt32 := do
  match ← Facts.Check.Axioms.load libraries with
  | .error missing => Facts.Check.Axioms.fail missing
  | .ok (_, env) => do
    let files ← markdown folder
    let mut missing := #[]
    let mut seen := 0
    for path in files do
      for n in namesIn (← IO.FS.readFile path) do
        seen := seen + 1
        unless present env n do
          missing := missing.push s!"{path}: {n} is not a theorem or a definition"
    if !missing.isEmpty then return ← Facts.Check.Axioms.fail missing
    IO.println s!"{seen} names of {files.size} files are theorems or definitions"
    return 0

end Facts.Check.Specs
