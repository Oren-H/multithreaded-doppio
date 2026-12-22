import ConLecheX86Text.Version9
import ConLecheX86.Prove.F1.PsNatRun
import ConLecheX86.Prove.F1.PfNatRun
import ConLecheX86.Prove.F1.PsNatB1Run
import ConLecheX86.Prove.F1.PfNatB1Run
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
import ConLecheX86.Prove.F1.NatList
import ConLecheX86.Hand.Prove.F1.NatListSkip
import ConLecheX86.Prove.F1.ObjKnot
import ConLecheX86.Prove.F1.PgInd
import ConLecheX86Text.F2
import ConLecheX86.Hand.Prove.F1.PfNat
import ConLecheX86.F2.Prove.F1.SkipWs
import ConLecheX86.F2.Prove.F1.PiKey

namespace ConLecheX86.F2.Compose.Values

open Kraken.X64.Parser X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F1

/-! ## The ties: the program's file and the reader's are one text -/

set_option maxRecDepth 100000 in
theorem tie_f1_pi_desc : ConLecheX86.Text.F2.fn.pi_desc = ConLecheX86.Text.F1Ind.fn.pi_desc := rfl
set_option maxRecDepth 100000 in
theorem tie_f1_pg_ind : ConLecheX86.Text.F2.fn.pg_ind = ConLecheX86.Text.F1Ind.fn.pg_ind := rfl

/-! ## The four leaves of the reader -/

theorem f1_ps_nat_of : ∀ [XHost] {k : Nat}, XInfixAt ConLecheX86.Text.Version9.fn.ps_nat k →
    PsNat.psNatC.Meets 0 (Kraken.Labels.label! "ps_nat") := fun hk => PsNatB1.ps_nat_meets hk

theorem f1_pf_nat_of : ∀ [XHost] {k : Nat}, XInfixAt ConLecheX86.Text.Version9.fn.pf_nat k →
    PfNat.pfNatC.Meets 0 (Kraken.Labels.label! "pf_nat") := fun hk => ConLecheX86.Hand.Prove.F1.PfNat.pf_nat_meets hk

theorem f1_ps_skip_ws_of : ∀ [XHost] {k : Nat}, XInfixAt ConLecheX86.Text.Version9.fn.ps_skip_ws k →
    SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws") :=
  fun hk => ConLecheX86.F2.Prove.F1.SkipWs.ps_skip_ws_meets hk

/-! ## The three leaves of the inductive reader -/

theorem f1_pi_key_of : ∀ [XHost] {k : Nat}, XInfixAt ConLecheX86.Text.Version9.fn.pi_key k →
    Key.keyC.Meets 0 (Kraken.Labels.label! "pi_key") := fun hk => ConLecheX86.F2.Prove.F1.Key.pi_key_meets hk

theorem f1_pi_bool_of : ∀ [XHost] {k : Nat}, XInfixAt ConLecheX86.Text.Version9.fn.pi_bool k →
    piBoolC.Meets 0 (Kraken.Labels.label! "pi_bool") := fun hk => pi_bool_meets hk

theorem f1_pi_desc_of : ∀ [XHost] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.pi_desc k →
    Desc.descC.Meets 0 (Kraken.Labels.label! "pi_desc") := fun hk => Desc.pi_desc_meets (tie_f1_pi_desc ▸ hk)

/-! ## The knot: `pi_natlist`, then `pi_obj` and `pi_objlist` together, then `pg_ind` -/

theorem f1_pi_natlist_of : ∀ [XHost] {k : Nat}, XInfixAt ConLecheX86.Text.Version9.fn.pi_natlist k →
    SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws") →
    PsNat.psNatC.Meets 0 (Kraken.Labels.label! "ps_nat") →
      NatList.natListC.Meets 32 (Kraken.Labels.label! "pi_natlist") :=
  fun hk hw hn => ConLecheX86.Hand.Prove.F1.NatListSkip.pi_natlist_meets hk hw hn

theorem f1_pi_obj_of : ∀ [XHost] {k1 k2 : Nat}, XInfixAt ConLecheX86.Text.Version9.fn.pi_obj k1 →
    XInfixAt ConLecheX86.Text.Version9.fn.pi_objlist k2 →
    Desc.descC.Meets 0 (Kraken.Labels.label! "pi_desc") →
    SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws") →
    Key.keyC.Meets 0 (Kraken.Labels.label! "pi_key") →
    PsNat.psNatC.Meets 0 (Kraken.Labels.label! "ps_nat") →
    piBoolC.Meets 0 (Kraken.Labels.label! "pi_bool") →
    NatList.natListC.Meets 32 (Kraken.Labels.label! "pi_natlist") →
    ∀ r, r ≤ 2 → (Obj.objC r).Meets (Obj.dObj r) (Kraken.Labels.label! "pi_obj") :=
  fun h1 h2 hd hw hk hn hb hl r hr =>
    (ObjKnot.obj_knot h1 h2 hd hw hk hn hb hl r hr).1

theorem f1_pg_ind_of : ∀ [XHost] {k0 k1 k2 k3 : Nat}, XInfixAt ConLecheX86.Text.F2.fn.pg_ind k0 →
    XInfixAt ConLecheX86.Text.Version9.fn.pi_obj k1 → XInfixAt ConLecheX86.Text.Version9.fn.pi_objlist k2 →
    XInfixAt ConLecheX86.Text.F2.fn.pi_desc k3 →
    SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws") →
    Key.keyC.Meets 0 (Kraken.Labels.label! "pi_key") →
    PsNat.psNatC.Meets 0 (Kraken.Labels.label! "ps_nat") →
    piBoolC.Meets 0 (Kraken.Labels.label! "pi_bool") →
    NatList.natListC.Meets 32 (Kraken.Labels.label! "pi_natlist") →
      PgInd.pgIndC.Meets 288 (Kraken.Labels.label! "pg_ind") := by
  intro _ k0 k1 k2 k3 h0 h1 h2 h3 hw hk hn hb hl
  exact PgInd.pg_ind_meets (tie_f1_pg_ind ▸ h0)
    (f1_pi_obj_of h1 h2 (f1_pi_desc_of h3) hw hk hn hb hl 2 (by omega)) hw

end ConLecheX86.F2.Compose.Values
