import ConLecheX86.F2.Prove.F11.NestState.TblKeep
import ConLecheX86.F2.Prove.F11.NestState.KeyIn

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.NestSt.Tbl

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestSt
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Nest (NsCells NsAcc NfsChain)
open ConLecheX86.Prove.F11.NestState.Code (code code_eq_text)
variable [XHost]

/-- The same at the reader's reading of the pinned text. -/
theorem ib_nest_tbl_meets_keep_text {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_state k)
    (halloc : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) (T : TierI) :
    (tblKC T).Meets 0 (Kraken.Labels.label! "ib_nest_tbl") :=
  tblK_meets_code T (ConLecheX86.F2.Prove.F11.NestSt.code_eq_f2 ▸ hk) halloc

end ConLecheX86.F2.Prove.F11.NestSt.Tbl
