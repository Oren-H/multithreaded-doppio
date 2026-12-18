module

public import Kraken.X64.Syntax

/-!
# The reader's dump: the declared programs as text, one directive per line

`AsmRead.writeDump path S.code S.lines S.rodata S.rodataLines`
(run with `#eval` in a file that imports the module declaring `S`) writes one line per directive:
`<code|rodata>\t<file>:<line>\t<repr>[\tsrcw=<W>]`, `<repr>` the derived `Repr` of Kraken's `Directive` on one
line (a `byteArray` is written `Kraken.Directive.byteArray <b0> <b1> ...`, since Kraken's own `Repr ByteArray`
prints no bytes). The derived `Repr` does not print the implicit source width `w'` of `movzx`/`movsx`; for
those the fourth column `srcw=W8|W16|W32` gives it. The dump is made from the DECLARED constants, so a comparison
of it with another reading of the text tests exactly the programs the theorems name.
-/


@[expose] public section

namespace AsmRead

def directiveLine (d : Directive) : String :=
  match d with
  | .byteArray a => "Kraken.Directive.byteArray" ++ String.join (a.toList.map (fun b => s!" {b}"))
  | d => (Std.Format.pretty (repr d) 1000000000).replace "\n" " "

/-- The source width of `movzx`/`movsx`, which the derived `Repr` leaves out (an implicit argument). -/
def srcWidth : Directive → Option Width
  | .instr (.regular _ _ (@Operation.movzx _ w' _ _)) => some w'
  | .instr (.regular _ _ (@Operation.movsx _ w' _ _)) => some w'
  | _ => none

def extraCol (d : Directive) : String :=
  match srcWidth d with
  | some w => "\tsrcw=" ++ (Std.Format.pretty (repr w) 1000).replace "Width." ""
  | none => ""

def dumpLines (part : String) (p : Program) (pos : List (String × Nat)) : List String :=
  (p.zip pos).map fun (d, (f, l)) => s!"{part}\t{f}:{l}\t{directiveLine d}{extraCol d}"

def writeDump (path : String) (code : Program) (lines : List (String × Nat)) (rodata : Program)
    (rodataLines : List (String × Nat)) : IO Unit := do
  unless code.length == lines.length && rodata.length == rodataLines.length do
    throw <| IO.userError "writeDump: programs and positions differ in length"
  IO.FS.writeFile path ("\n".intercalate (dumpLines "code" code lines ++ dumpLines "rodata" rodata rodataLines) ++ "\n")

end AsmRead
