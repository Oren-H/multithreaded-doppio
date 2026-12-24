import ConLecheX86.F2.Prove.F11.Blk.WithSort
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Blk

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk
open_if_ns ConLecheX86.F2.Prove.F11

namespace WithSort

open_if_ns ConLecheX86.Prove.F11.Blk.WithSort

theorem code_eq_text : ConLecheX86.Prove.F11.Blk.WithSort.code = ConLecheX86.Text.F2.fn.ib_with_sort := by rfl

variable [XHost] (T : TierI)

theorem ib_with_sort_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_with_sort k)
    (nd na nz nq : Nat) (hna : 32 + na ≤ nd) (hnz : 32 + nz ≤ nd) (hnq : 32 + nq ≤ nd)
    (hA : (ConLecheX86.F2.Prove.F11.G2.allocIC T na).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hZ : (ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK T nz).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hQ : (lvlEquivK T nq).Meets 0 (Kraken.Labels.label! "lvl_equiv")) :
    (Drv.withSortIC T nd).Meets 0 (Kraken.Labels.label! "ib_with_sort") :=
  ws_meets_code T (code_eq_text ▸ hk) nd na nz nq hna hnz hnq hA hZ hQ

end WithSort

end ConLecheX86.F2.Prove.F11.Blk
