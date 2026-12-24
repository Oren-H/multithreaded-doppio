/-
DecoderTest.lean: the decoder of Doppio/Bytes/Decode.lean against GNU as and Kraken's parser.

FORMS_LINES names a folder with lines.S (one instruction to a line) and lines.bin (the bytes GNU as made of them). For each
line: what `decode` reads at its place has to be what Kraken's parser reads in the line (`resolve`: constants as numbers), and
the instruction has to end where the next one begins (lines.off). An instruction that the decoder refuses is listed apart: its
table has the rows that occur in the binary, and a refusal makes a theorem unprovable, never false. A test: nothing rests on it.
-/
import Doppio.Bytes.Walk
import Kraken.X64.Parser
open Doppio.Bytes

@[instance_reducible] def noLabels' : Kraken.Labels := ⟨fun _ => none⟩

def main' : IO Unit := do
  let some dir ← IO.getEnv "FORMS_LINES" | throw <| IO.userError "FORMS_LINES is not set"
  let lines := ((← IO.FS.readFile (dir ++ "/lines.S")).splitOn "\n").filter (· ≠ "") |>.toArray
  let bytes ← IO.FS.readBinFile (dir ++ "/lines.bin")
  let offs := (((← IO.FS.readFile (dir ++ "/lines.off")).splitOn "\n").filterMap String.toNat?).toArray.push bytes.size
  unless offs.size == lines.size + 1 do throw <| IO.userError "lines.off does not fit lines.S"
  let mut agree := 0
  let mut bad := 0
  let mut refused : Std.HashMap String Nat := {}
  for k in [0 : (lines.size + 255) / 256] do
    let part := lines.extract (256 * k) (256 * (k + 1))
    let prog := (← Kraken.X64.Parser.parse ("\n".intercalate part.toList)).toArray
    unless prog.size == part.size do throw <| IO.userError s!"block {k}: {prog.size} directives for {part.size} lines"
    for j in [0 : part.size] do
      let some (.instr i) := prog[j]? | throw <| IO.userError s!"not an instruction: {part[j]!}"
      let o := offs[256 * k + j]!
      let bs := (List.range 15).map fun j => ((bytes[o + j]?).map UInt8.toNat).getD 0
      match decode bs with
      | none =>
        let key := (part[j]!.splitOn " ").head! ++ s!" (first bytes {bs.take 3 |>.map fun b => String.ofList (Nat.toDigits 16 b)})"
        let key := if (part[j]!.splitOn " ").head! == "pushq" then "pushq imm32 (opcode 68)" else key
        refused := refused.insert key (refused.getD key 0 + 1)
      | some (dec, n) =>
        if @resolve noLabels' ⟨Int64.ofNat o, Int64.ofNat (o + n)⟩ i == some dec && o + n == offs[256 * k + j + 1]! then agree := agree + 1
        else
          bad := bad + 1
          if bad ≤ 10 then IO.println s!"DIFFERS at {o}: {part[j]!}: {repr dec}, {n} bytes"
  IO.println s!"decoder test: {lines.size} instructions, {bytes.size} bytes: {agree} agree, {bad} differ, {refused.fold (fun n _ m => n + m) 0} refused"
  for (k, n) in refused.toList do IO.println s!"  refused: {n}  {k}"
  IO.println (if bad == 0 then "PASS" else "FAIL")

#eval main'
