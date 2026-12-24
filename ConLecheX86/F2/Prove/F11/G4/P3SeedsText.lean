import ConLecheX86.F2.Prove.F11.G4.P3Seeds
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F11.G4.P3.ClassSeedsProof

open_if_ns ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P3
open ConLecheX86.Prove.F11.G4T
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4T ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P3
open ConLecheX86.F2.Prove.F11.G4.P3.ClassSeeds
open ConLecheX86.Prove.F11.G4.P3.ClassSeeds (NctxRO Args TmajSeedRO msSeedRO cells regs KeyMade SeedsMade seedsEnd SeedsGaps out sig)
open ConLecheX86.Prove.F11.G4.P3.ClassesNfsProof (wpS_exP wpS_callA am_bind_ok allLive_ext ro_HsRO addr_succ)

theorem code_eq_text2 : ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.code = ConLecheX86.Text.F2.fn.ib_class_seeds := by rfl

end ConLecheX86.F2.Prove.F11.G4.P3.ClassSeedsProof
