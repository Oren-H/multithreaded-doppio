import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P6.MinorTy

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P6

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_class_minor_ty := by rfl

end ConLecheX86.F2.Prove.F11.G4.P6.MinorTy

namespace ConLecheX86.F2.Prove.F11.G4.P6.PrefixBinders

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P6

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_class_prefix_binders := by rfl

end ConLecheX86.F2.Prove.F11.G4.P6.PrefixBinders
