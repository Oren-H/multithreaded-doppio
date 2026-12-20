import Leap.AsmReader.Lines

/-!
# The instruction forms that the assembly uses

`lake env lean --run checker/forms/Forms.lean checker/asm Leap/AsmReader/allowed-instructions.tsv` prints one row
for each instruction form that the files of `checker/asm/MANIFEST` use: the mnemonic, the operand kinds, the number
of instruction lines of that form, and the operation of Kraken that gives the form its meaning (the `semantics`
column of the allowed list). A form is a row of the allowed list: a mnemonic with the kinds of its operands.

Every line is classified by the reader's own functions (`AsmRead.classify`, `AsmRead.lexInstr`,
`AsmRead.formKeys`), the ones `asm_text` checks each line with, so the rows are the forms the reader let through.
A line that matches no allowed row, or more than one, ends the run with an error.
-/

open AsmRead

def main (args : List String) : IO UInt32 := do
  let [dir, allowedPath] := args | do
    IO.eprintln "usage: Forms.lean <folder of the assembly files with their MANIFEST> <allowed-instructions.tsv>"
    return 2
  let atext ← IO.FS.readFile allowedPath
  -- the allowed rows: key ↦ the operation that gives the form its meaning
  let mut sem : Std.HashMap String String := {}
  for l in atext.splitOn "\n" do
    match l.splitOn "\t" with
    | mn :: ops :: st :: s :: _ => if st == "allowed" then sem := sem.insert (mn ++ "\t" ++ ops) s
    | _ => pure ()
  let manifest ← IO.FS.readFile (dir ++ "/MANIFEST")
  let mut uses : Std.HashMap String Nat := {}
  let mut files := 0
  let mut total := 0
  for row in manifest.splitOn "\n" do
    let ws := (row.splitOn " ").filter (· ≠ "")
    let [_, name] := ws | continue
    files := files + 1
    let text ← IO.FS.readFile (dir ++ "/" ++ name)
    let mut inRodata := false
    let mut n := 0
    for raw in text.splitOn "\n" do
      n := n + 1
      match classify inRodata raw with
      | .error e => IO.eprintln s!"{name}:{n}: {e}"; return 1
      | .ok .rodata => inRodata := true
      | .ok (.instr s) =>
        match lexInstr s.toList with
        | .error e => IO.eprintln s!"{name}:{n}: {e}"; return 1
        | .ok lx =>
          match (formKeys lx).filter sem.contains with
          | [k] => uses := uses.insert k (uses.getD k 0 + 1); total := total + 1
          | ks => IO.eprintln s!"{name}:{n}: '{s}' matches {ks.length} allowed rows"; return 1
      | .ok _ => pure ()
  let rows := (uses.toList.toArray.qsort (fun a b => a.1 < b.1)).toList
  IO.println "mnemonic\toperands\tuses\tsemantics"
  for (k, c) in rows do
    IO.println s!"{k}\t{c}\t{sem.getD k "?"}"
  let mns := (rows.map (fun (k, _) => (k.splitOn "\t").head!)).eraseDups
  let opsUsed := (rows.map (fun (k, _) => sem.getD k "?")).eraseDups
  IO.eprintln s!"{files} files, {total} instructions, {rows.length} forms, {mns.length} mnemonics, {opsUsed.length} operations"
  return 0
