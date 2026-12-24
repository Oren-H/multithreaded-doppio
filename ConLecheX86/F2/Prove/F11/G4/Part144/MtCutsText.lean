import ConLecheX86.F2.Prove.F11.G4.Part144.MtCuts
import ConLecheX86.F2.Prove.F11.G4.P6SpecText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy

open_if_ns ConLecheX86.Prove.F11.G4.Part144.MinorTy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144 ConLecheX86.Prove.F11.G4.Part144.MinorTy
open ConLecheX86.Prove.F11.G4.P6
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P6
open ConLecheX86.F2.Prove.F11.G4.Part144.Mt

theorem code_eq_text : mtCodeF2 = ConLecheX86.Text.F2.fn.ib_class_minor_ty :=
  F2.Prove.F11.G4.P6.MinorTy.code_eq_text

end ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy
