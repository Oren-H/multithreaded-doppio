import ConLecheX86.F2.Prove.F11.Leaf.StructDoms
import ConLecheX86.F2.Prove.F11.Leaf.StructDomsCodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F11
open ConLecheX86.Prove.F7 hiding KAcc KArgs KAt KCells KGeom KImg KRep KView rmC
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Leaf.StructDoms

open ConLecheX86.Prove.F11.Leaf
open ConLecheX86.F2.Prove.F11.Leaf.StructDomsCode (code)
open ConLecheX86.Prove.F7.Whnf (FrameCells FrameS frame_rel t_of_s sub40_toNat area_split40 ret_mem_b)
open ConLecheX86.Prove.F11.Leaf.StructDoms
open ConLecheX86.F2.Roots.ViewE (tag8_2 fields_of_view2)

section Proof

variable [XHost] (T : TierI)

/-- **`ib_check_struct_doms` meets its contract `structDomsG T nd`**, on every host that holds the text, at every placement `k`,
for every need `nd ≥ 48`, when `defeq` meets its knot contract at `T.V`, rank `knotFuel`. The statement of
`Stated.ib_check_struct_doms_meets`. -/
theorem ib_check_struct_doms_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_struct_doms k)
    (nd : Nat) (hnd : 48 ≤ nd)
    (hdq : (defeqC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "defeq")) :
    (structDomsG T nd).Meets 0 (Kraken.Labels.label! "ib_check_struct_doms") :=
  structDoms_meets_code T (ConLecheX86.F2.Prove.F11.Leaf.StructDomsCode.code_eq_text ▸ hk) hnd hdq

end Proof

end ConLecheX86.F2.Prove.F11.Leaf.StructDoms
