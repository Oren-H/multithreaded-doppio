import ConLecheX86.F2.Prove.F11.G4.P0bCode
import X86WP.Compose
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP

namespace ConLecheX86.F2.Prove.F11.G4.P0bCuts
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P0bCuts

open ConLecheX86.F2.Prove.F11.G4.P0bCode in
/-- `ib_class_gen_rule`'s blocks, spelled out. -/
abbrev gCode : Program :=
  g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++
    g18 ++ g19

theorem gCode_of [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.G4.P0bCode.code k) :
    XInfixAt gCode (k + ConLecheX86.F2.Prove.F11.G4.P0bCode.ccode.length) :=
  infix_append_right (a := ConLecheX86.F2.Prove.F11.G4.P0bCode.ccode) (b := ConLecheX86.F2.Prove.F11.G4.P0bCode.gcode) hk

end ConLecheX86.F2.Prove.F11.G4.P0bCuts
