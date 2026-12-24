import ConLecheX86.F2.Prove.F11.G4.P1MotiveTy
import ConLecheX86.F2.Prove.F11.G4.PiecesCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil)

namespace ConLecheX86.F2.Prove.F11.G4.P1

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P1
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4.PiecesCode (code code_eq_text)
open ConLecheX86.Prove.F11.G4.P2 (RoomHas InRoom TmLiveD GLive majSig MajA motSig MotA frame7
  wpS_sat_ex wpS_sat_pure wpS_sat_ent end_any')
open ConLecheX86.F2.Prove.F11.G4.P2 (majorIC motiveTyIC)
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdCellsRO slotArrRO slotCellsRO SlotCellsRO)
variable [XHost]
variable (T : TierI)

theorem ib_gen_motive_ty_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_pieces k)
    (nd nm nM : Nat) (hnm : nm + 48 ≤ nd) (hnM : nM + 48 ≤ nd) (_hnb : 32 ≤ nd)
    (_hno : ∀ S B (x : KImg T.V), SepProp.NoRO (KCells T.V S B x))
    (htm : (tmajAtC T nm).Meets 0 (Kraken.Labels.label! "ib_tmaj_at"))
    (hmj : (majorIC T nM).Meets 0 (Kraken.Labels.label! "ib_gen_major"))
    (hso : (ConLecheX86.F2.Prove.F11.G4.mkSortK T nd).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hpi : (ConLecheX86.F2.Prove.F11.G4.mkPiK T nd).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (hbd : (bindC T).Meets 0 (Kraken.Labels.label! "ib_gen_binders"))
    (hct : (ConLecheX86.F2.Prove.F11.G4.closeTeleIC T nd).Meets 0 (Kraken.Labels.label! "ib_close_tele")) :
    (motiveTyIC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_motive_ty") :=
  motiveTy_meets_code T (code_eq_text ▸ hk) nd nm nM hnm hnM htm hmj hso hpi hbd hct

end ConLecheX86.F2.Prove.F11.G4.P1
