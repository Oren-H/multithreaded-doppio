import ConLecheX86Text.Version30
import ConLecheX86.Prove.F1.PsNatRun
import ConLecheX86.Prove.F1.PsNatB1Run
import AsmRead
import ConLecheX86.Prove.F1.SkipWs
import ConLecheX86.Prove.F1.PiKey
import ConLecheX86.Prove.F1.PiBool
import ConLecheX86.Prove.F1.PiDesc
import ConLecheX86.Prove.F1.PvUnsafe
import ConLecheX86.Prove.F1.PvFlags
import ConLecheX86.Prove.F1.PvNParams
import ConLecheX86.Prove.F1.PvNamesEq
import ConLecheX86.Prove.F1.PvFlat
import ConLecheX86.Prove.F1.PvAlls
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F1.SkipWs
import ConLecheX86.F2.Prove.F1.PiKey
import ConLecheX86.F2.Prove.F1.Gap.OpId
import ConLecheX86.F2.Prove.F1.Gap.PsIdText
import ConLecheX86.F2.Prove.F1.Gap.NatListIdText
import ConLecheX86.F2.Prove.F1.Gap.Obj.KnotText
import ConLecheX86.Prove.F1.PsNatB1RunText
import ConLecheX86.Prove.F1.PiBoolText
import ConLecheX86.Prove.F1.PvNParamsText
import ConLecheX86.Prove.F1.PvFlagsText
import ConLecheX86.Prove.F1.PvUnsafeText
import ConLecheX86.Prove.F1.PvFlatText
import ConLecheX86.Prove.F1.PvAllsText
import ConLecheX86.Prove.F1.PiDescText

open Kraken.X64

namespace ConLecheX86.F2.Compose.Values

open Kraken.X64.Parser X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F1

/-! ## The ties: the program's file and the reader's are one text -/

set_option maxRecDepth 100000 in
theorem tie_f1_pi_desc : ConLecheX86.Text.F2.fn.pi_desc = ConLecheX86.Text.F1Ind.fn.pi_desc := rfl
set_option maxRecDepth 100000 in
theorem tie_f1_pg_ind : ConLecheX86.Text.F2.fn.pg_ind = ConLecheX86.Text.Version30.fn.pg_ind := rfl

/-! ## The four leaves of the reader -/

theorem f1_ps_nat_of : ∀ [XHost] {k : Nat}, XInfixAt ConLecheX86.Text.Version30.fn.ps_nat k →
    PsNat.psNatC.Meets 0 (Kraken.Labels.label! "ps_nat") := fun hk => PsNatB1.ps_nat_meets hk

theorem f1_ps_skip_ws_of : ∀ [XHost] {k : Nat}, XInfixAt ConLecheX86.Text.Version30.fn.ps_skip_ws k →
    SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws") :=
  fun hk => ConLecheX86.F2.Prove.F1.SkipWs.ps_skip_ws_meets hk

/-! ## The three leaves of the inductive reader -/

theorem f1_pi_key_of : ∀ [XHost] {k : Nat}, XInfixAt ConLecheX86.Text.Version30.fn.pi_key k →
    Key.keyC.Meets 0 (Kraken.Labels.label! "pi_key") := fun hk => ConLecheX86.F2.Prove.F1.Key.pi_key_meets hk

theorem f1_pi_bool_of : ∀ [XHost] {k : Nat}, XInfixAt ConLecheX86.Text.Version30.fn.pi_bool k →
    piBoolC.Meets 0 (Kraken.Labels.label! "pi_bool") := fun hk => pi_bool_meets hk

theorem f1_pi_desc_of : ∀ [XHost] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.pi_desc k →
    Desc.descC.Meets 0 (Kraken.Labels.label! "pi_desc") := fun hk => Desc.pi_desc_meets (tie_f1_pi_desc ▸ hk)

/-! ## The numbers' reader, the list of numbers, the descriptors' reader -/

theorem f1_ps_id_of : ∀ [XHost] {k : Nat}, XInfixAt ConLecheX86.Text.Version30.fn.ps_id k →
    ConLecheX86.F2.Prove.F1.Gap.mskOffC.Meets 32 (Kraken.Labels.label! "msk_off") →
    ConLecheX86.F2.Prove.F1.Gap.psIdC.Meets 80 (Kraken.Labels.label! "ps_id") := fun hk hm => ConLecheX86.F2.Prove.F1.Gap.PsId.ps_id_meets hk hm

/-- `ps_id` at an operand. -/
theorem f1_ps_id_opr_of : ∀ [XHost] {k : Nat}, XInfixAt ConLecheX86.Text.Version30.fn.ps_id k →
    ConLecheX86.F2.Prove.F1.Gap.mskOffC.Meets 32 (Kraken.Labels.label! "msk_off") →
    ConLecheX86.F2.Prove.F1.Gap.psIdOprC.Meets 40 (Kraken.Labels.label! "ps_id") := fun hk hm => ConLecheX86.F2.Prove.F1.Gap.PsId.ps_id_opr_meets hk hm

theorem f1_pi_natlist_of : ∀ [XHost] {k : Nat}, XInfixAt ConLecheX86.Text.Version30.fn.pi_natlist k →
    SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws") →
    ConLecheX86.F2.Prove.F1.Gap.psIdOprC.Meets 40 (Kraken.Labels.label! "ps_id") →
      ConLecheX86.F2.Prove.F1.Gap.idListC.Meets 88 (Kraken.Labels.label! "pi_natlist") :=
  fun hk hw hi => ConLecheX86.F2.Prove.F1.Gap.NatListId.pi_natlist_meets hk hw ((ConLecheX86.F2.Prove.F1.Gap.op_meets hi).mono_room (by decide) (by decide))

/-- `pg_ind`, over `pi_obj`, `pi_objlist`, `pi_natlist` at their places. -/
theorem f1_pg_ind_of : ∀ [XHost] {k0 k1 k2 k3 k4 : Nat}, XInfixAt ConLecheX86.Text.F2.fn.pg_ind k0 →
    XInfixAt ConLecheX86.Text.Version30.fn.pi_obj k1 → XInfixAt ConLecheX86.Text.Version30.fn.pi_objlist k2 →
    XInfixAt ConLecheX86.Text.Version30.fn.pi_natlist k3 → XInfixAt ConLecheX86.Text.F2.fn.pi_desc k4 →
    SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws") →
    Key.keyC.Meets 0 (Kraken.Labels.label! "pi_key") →
    ConLecheX86.F2.Prove.F1.Gap.psIdOprC.Meets 40 (Kraken.Labels.label! "ps_id") →
    PsNat.psNatC.Meets 0 (Kraken.Labels.label! "ps_nat") →
    piBoolC.Meets 0 (Kraken.Labels.label! "pi_bool") →
      PlacedInd.pgIndC.Meets 344 (Kraken.Labels.label! "pg_ind") :=
  fun h0 h1 h2 h3 h4 hw hk hi hn hb => PlacedKnot.pg_ind_meets (tie_f1_pg_ind ▸ h0) h1 h2 h3 (f1_pi_desc_of h4) hw hk hi hn hb

end ConLecheX86.F2.Compose.Values
