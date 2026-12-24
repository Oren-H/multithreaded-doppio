import ConLecheX86.F2.Prove.F11.NestState.DsClosedKeep
import ConLecheX86.F2.Prove.F11.NestState.KeyIn

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F11.NestSt

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestSt
open X86WP (XHost XInfixAt)

theorem ib_nest_ds_closed_meets_keep [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_state k)
    (T : TierI) (nd : Nat) (hnd : nd + 64 ≤ cStackSlack)
    (hfr : (fvarRangeK T nd).Meets 0 (Kraken.Labels.label! "ib_fvar_range")) :
    (dsClosedKC T).Meets 0 (Kraken.Labels.label! "ib_nest_ds_closed") :=
  DsClosed.ds_closed_meets_keep_code T (ConLecheX86.F2.Prove.F11.NestSt.code_eq_f2 ▸ hk) nd hnd hfr

end ConLecheX86.F2.Prove.F11.NestSt
