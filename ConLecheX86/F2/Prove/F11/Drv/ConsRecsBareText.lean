import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Drv
open ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareCode (code code_eq_text)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
variable [XHost] (T : TierI)

theorem ib_cons_recs_bare_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_cons_recs_bare k)
    (nd na nm np : Nat) (hle : na ≤ nd ∧ nm ≤ nd ∧ np ≤ nd) (CR : T.V.Env → BitVec 64 → CInfoH → Prop)
    (hal : (ConLecheX86.F2.Prove.F11.G2.allocIC T na).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hcm : (ConLecheX86.F2.Prove.F11.G2.crecMakeIC T CR nm).Meets 0 (Kraken.Labels.label! "ib_crec_make"))
    (hop : (ConLecheX86.F2.Prove.F11.G2.ovlPushICN T CR np).Meets 0 (Kraken.Labels.label! "ovl_push")) :
    (crbIC T nd).Meets 0 (Kraken.Labels.label! "ib_cons_recs_bare") :=
  crb_meets_code T (code_eq_text ▸ hk) nd na nm np hle CR hal hcm hop

end ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare
