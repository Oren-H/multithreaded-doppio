import ConLecheX86.F2.Prove.F9.BasisNamesOk
import ConLecheX86.F2.Prove.F9.BasisNamesSpecText
import ConLecheX86.Prove.F9.BasisReservedText
import ConLecheX86.Prove.F9.BasisHitAtText
import ConLecheX86.F2.Tie
import ConLecheX86.Compose.CutTieC3

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open_if_ns ConLecheX86.Model.Builtin
open ConLecheX86.Link
open ConLecheX86.Prove.Store (StoreCells2 StoreImg2 StoreImgOK2)
open ConLecheX86.Prove.F9.Pin
open_if_ns ConLecheX86.Prove.F9.PinsB
open_if_ns ConLecheX86.F2.Prove.F9.PinsB
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd RecAt DeclAt BlockAt declTag u32At)
open ConLecheX86.Prove.F9.Exh (exh meets_of_exh)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1 end_mem exit_tail outcome_tail ends_tail)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F9.BasisNames

open_if_ns ConLecheX86.Prove.F9.BasisNames
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9
variable [XHost]

theorem basis_names_ok_text_eq :
    ConLecheX86.Text.F2.fn.basis_names_ok = ConLecheX86.Text.F9A2.fn.basis_names_ok :=
  ConLecheX86.F2.Tie.Checker5_basis_names_ok_f2.trans ConLecheX86.Compose.CutTieC3.F9A2_basis_names_ok_c3

section HitW

open ConLecheX86.Prove.F9.BasisHitAt
open ConLecheX86.Prove.F9.BlkMember (memW nTC rd_word ult_ofNat ne_ofNat eq_ofNat hdr_fields)

/-- **`basis_hit_at` meets `hitW`**: the code the reader reads from the pinned text, placed anywhere in any host program. -/
theorem hitW_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.basis_names_ok k) :
    hitW.Meets 0 (Kraken.Labels.label! "basis_hit_at") := by
  rw [basis_names_ok_text_eq, BasisHitAt.code_in_text] at hk
  exact ConLecheX86.Prove.F9.BasisNames.hitW_meets_code hk.append_right.append_left

end HitW

theorem basis_names_ok_meets_x {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.basis_names_ok k)
    (hP : (exh ConLecheX86.F2.Prove.F9.PinList.pinListC).Meets 0 (Kraken.Labels.label! "pin_list_ok")) :
    (exh basisNamesC).Meets 0 (Kraken.Labels.label! "basis_names_ok") :=
  basisNames_meets_code (infix_of_file hk) (hitW_meets hk) (BasisReserved.basis_reserved_meets (basis_names_ok_text_eq ▸ hk)) hP

/-- **The C form**, from the X form by `meets_of_exh`. -/
theorem basis_names_ok_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.basis_names_ok k)
    (hP : (exh ConLecheX86.F2.Prove.F9.PinList.pinListC).Meets 0 (Kraken.Labels.label! "pin_list_ok")) :
    basisNamesC.Meets 0 (Kraken.Labels.label! "basis_names_ok") :=
  meets_of_exh (basis_names_ok_meets_x hk hP)

end ConLecheX86.F2.Prove.F9.BasisNames
