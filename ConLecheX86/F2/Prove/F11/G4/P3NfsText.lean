import ConLecheX86.F2.Prove.F11.G4.P3Nfs
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfsProof

open_if_ns ConLecheX86.Prove.F11.G4.P3.ClassesNfsProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P3
open ConLecheX86.Prove.F11.G4T
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4T ConLecheX86.F2.Prove.F11.G4.P3
open ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfs
open ConLecheX86.Prove.F11.G4.P3.ClassesNfs (Args cells acc regs out sig)

theorem code_eq_text : ConLecheX86.Prove.F11.G4.P3.ClassesNfsProof.code = ConLecheX86.Text.F2.fn.ib_classes_nfs := by rfl

end ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfsProof
