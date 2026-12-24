import ConLecheX86.F2.Prove.F11.G4.P1MotVar
import ConLecheX86.F2.Prove.F11.G4.PiecesCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P1

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P1
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4.PiecesCode (code code_eq_text)
open ConLecheX86.Prove.F11.G4T.MinorSlot (slotArrRO slotCellsRO SlotCellsRO slotCellsRO_eq RdRO RdCellsRO
  slotKind RdFits)
variable [XHost] (T : TierI)

theorem ib_gen_mot_var_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_pieces k)
    (nm : Nat)
    (hsv : (slotVarC T nm).Meets 0 (Kraken.Labels.label! "ib_gen_slot_var")) :
    (motVarC T (nm + 16)).Meets 0 (Kraken.Labels.label! "ib_gen_mot_var") :=
  motVar_meets_code T (code_eq_text ▸ hk) nm hsv

end ConLecheX86.F2.Prove.F11.G4.P1
