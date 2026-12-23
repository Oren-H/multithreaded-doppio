module

public import Kraken.X64.Syntax

open Kraken.X64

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
