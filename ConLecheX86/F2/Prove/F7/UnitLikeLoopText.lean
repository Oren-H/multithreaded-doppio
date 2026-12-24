import ConLecheX86.F2.Prove.F7.UnitLikeLoop
import ConLecheX86.F2.Prove.F7.G7aText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.UnitLikeLoop

open ConLecheX86.Prove.F7.FormerSortLoop (zext32 sub24_toNat wpS_ent end_any forall_kids2 t_of_s)
variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

theorem unit_like_loop_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.unit_like_loop k) (n f nd : Nat)
    (hnd : nd ≤ 65536)
    {ng : Nat} (hng : ng + 512 ≤ cStackSlack) (hpg : (DefeqC.pmGetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) ng).Meets 0 (Kraken.Labels.label! "pm_get"))
    {np : Nat} (hnp : np + 512 ≤ cStackSlack) (hpp : (DefeqC.pmPutK (ConLecheX86.F2.Prove.F7.KView.withEnv W) np).Meets 0 (Kraken.Labels.label! "pm_put"))
    (hK : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hV : CtxFree (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hfv : (ctxOpenC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hin : (inst1K (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hus : ∀ f', f' < f → (unitLikeStructC W K n f').Meets 0 (Kraken.Labels.label! "unit_like_struct")) :
    (unitLikeLoopC W K n f).Meets 0 (Kraken.Labels.label! "unit_like_loop") :=
  unit_like_loop_meets_code W K (X86WP.infix_append_left (ConLecheX86.F2.Prove.F7.UnitLikeLoop.code_eq_text ▸ hk)) n f nd hnd hng hpg hnp hpp hK hV hfv hin hus

end ConLecheX86.F2.Prove.F7.UnitLikeLoop
