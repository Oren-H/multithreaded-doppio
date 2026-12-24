import ConLecheX86.F2.Prove.Lvl.ZwwMeets
import ConLecheX86.F2.Prove.Lvl.ZwwCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Prove.Lvl.Zeroness (split8 split24 any_of tagNe zo_param zo_max inter_nv inter_iz_nv inter_iz_iz)
open ConLecheX86.F2.Prove.Lvl.Zeroness (lnode kids_units)

namespace ConLecheX86.F2.Prove.Lvl.Zww

open ConLecheX86.Prove.Lvl.Zww (hasZ allZ nn_max nn_succ hasZ_param hasZ_max allZ_zero allZ_succ allZ_param allZ_max hasW allW zeroWhereZero_eq view_of_decodeL)
variable [XHost]

theorem lvl_zww_has_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.lvl_zero_where_zero k) :
    hasC.Meets 0 (Kraken.Labels.label! "lvl_zww_has") :=
  has_meets_code (XInfixAt.append_right (XInfixAt.append_right (XInfixAt.append_right (code_at hk))))

/-- **`lvl_zww_all` meets its contract** (reservation 0, guarded): for level handles `u` (`edi`, level `l`) and
`v` (`esi`, level `m` not `never`, `zeronessOf m = ifAllZero ps`), `rax = (allW m l).toNat`: `1` iff
`zeronessOf l = ifAllZero qs` with every name of `qs` in `ps`. -/
theorem lvl_zww_all_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.lvl_zero_where_zero k) :
    allC.Meets 0 (Kraken.Labels.label! "lvl_zww_all") :=
  all_meets_code (XInfixAt.append_left (XInfixAt.append_right (code_at hk)))
    (go_meets_code (XInfixAt.append_left (XInfixAt.append_right (XInfixAt.append_right (code_at hk))))
      (lvl_zww_has_meets hk))

/-- **`lvl_zero_where_zero` meets its contract.** The code the reader reads from the pinned text, placed anywhere in any host program, meets `zwwC` (reservation 0; its own frame needs
`lo + 32 ≤ rsp`), given `lvl_zeroness`'s contract (`Zeroness.lvl_zeroness_meets`): for level handles `s` (`edi`)
and `u` (`esi`) of the store in memory, the call returns `rax = (Level.zeroWhereZero [[s]] [[u]]).toNat` with
the System V registers kept and the memory as it was (the stack area's contents any), or gives up at
`cl_exhausted` (`GiveUpAt`). -/
theorem lvl_zero_where_zero_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.lvl_zero_where_zero k)
    (hz : Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness")) :
    zwwC.Meets 0 (Kraken.Labels.label! "lvl_zero_where_zero") :=
  zww_meets_code (XInfixAt.append_left (code_at hk)) hz (lvl_zww_all_meets hk)

end ConLecheX86.F2.Prove.Lvl.Zww
