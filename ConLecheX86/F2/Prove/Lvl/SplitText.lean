import ConLecheX86.F2.Prove.Lvl.Split
import ConLecheX86Text.Version29

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.F5c (LPLists StackCells StackFit)
open ConLecheX86.F2.Prove.F5c (SubstArgs)
open ConLecheX86.F2.Prove.Lvl.SubstM (lvlSubstMC OnePair)

namespace ConLecheX86.F2.Prove.Lvl.Split

open ConLecheX86.Prove.Lvl.Leq (split56 frame56 toNat_sub_k)
open ConLecheX86.Prove.Lvl.LvlC (IsL lo32 hi32 dec32 cSlack LArg ocode
  callEntry_rsp' callEntry_r14' callEntry_r15' callEntry_rdi callEntry_rsi callEntry_rdx callEntry_rcx rsp_split8)
open ConLecheX86.F2.Prove.Lvl.LvlC ConLecheX86.F2.Prove.Lvl.LeqModel
open ConLecheX86.F2.Prove.Lvl.Leq (St mkLZeroVC byc_param byc_split24 bycW bycW_cells byc_lists_ok byc_regs byc_zext)
open ConLecheX86.F2.Prove.Lvl.Pivot (pC PArgs pcode pcode_some pivot_some)
variable [XHost]

set_option maxRecDepth 16384 in
/-- The blocks are the reader's reading of `lvl_leq_split.s`. -/
theorem code_eq_text : code ++ Pivot.code = ConLecheX86.Text.Version29.fn.lvl_leq_split := by rfl

/-- `split_meets_file` for the code read from the pinned text. -/
theorem lvl_leq_split_meets_of {k : Nat} {V : Tables2} (hk : XInfixAt ConLecheX86.Text.Version29.fn.lvl_leq_split k)
    (hcore : (leqCoreC V).Meets 0 (Kraken.Labels.label! "lvl_leq_core"))
    (hsimp : (simpC V).Meets 0 (Kraken.Labels.label! "lvl_simplify"))
    (hsubst : (lvlSubstMC V).Meets 0 (Kraken.Labels.label! "lvl_subst_m"))
    (hzero : (mkLZeroVC V).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hsucc : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc")) :
    (splitC V).Meets 0 (Kraken.Labels.label! "lvl_leq_split") :=
  split_meets_file (code_eq_text ▸ hk) hcore hsimp hsubst hzero hsucc

end ConLecheX86.F2.Prove.Lvl.Split
