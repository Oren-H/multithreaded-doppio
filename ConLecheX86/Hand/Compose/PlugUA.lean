import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.KnotWc
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Supply.KnotC3
import ConLecheX86.F2.Compose.Knot.PlugUD
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.F5c.LiftCvalM
import ConLecheX86.Hand.Lx.LiftCvalMX
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaMeets
import ConLecheX86.Hand.Check.Ua596Tie

open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.Hand.Compose.PlugUA

/-- **`whnf_core_ua` at one map and views**, from `whnf_core`'s callee
bundle there and the native `const_val_at` contract `hcv`. -/
theorem whnfCoreUaAt_of [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version9.code ConLecheX86.Text.Version9.rodata]
    (hcv : ConLecheX86.F2.Compose.Knot.PlugUD.CvalNativeDW) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (V : ConLecheX86.F2.Compose.Views) (oWC : ConLecheX86.F2.Compose.Supply.KnotC3.WhnfCoreHypAt M V) :
    ConLecheX86.F2.Compose.Supply.KnotC3.WhnfCoreUaAt M V := by
  obtain ⟨_N, H⟩ := oWC
  obtain ⟨_ku, hu⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_unfold_def
  obtain ⟨_kua, hua⟩ := ConLecheX86.Hand.Check.Ua596Tie.codeUA_infix hu
  obtain ⟨_kc, hc⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_whnf_core
  obtain ⟨_ke, he⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_env_find
  obtain ⟨_ka, ha⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version9.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  refine ⟨128, by decide, fun f hb => ?_⟩
  exact ConLecheX86.Hand.Prove.F7.WhnfCoreUaMeets.whnf_core_ua_meets_code
    (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) V.L2
    hua hc H 128 f
    (fun m hm => hb m (Nat.lt_succ_of_lt hm))
    (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets he)
    (ConLecheX86.F2.Prove.F5c.Lift.CvalM.LX.cvalKX_plain_dwM M V.WL hcv)
    (ConLecheX86.Hand.Prove.F7.CvHit.cvT9_wholeM M V.WL) ConLecheX86.Prove.Store.storeT2_keep
    (Nat.zero_le _) (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 ha)

theorem whnfCoreUaAt [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version9.code ConLecheX86.Text.Version9.rodata]
    (hcv : ConLecheX86.F2.Compose.Knot.PlugUD.CvalNativeDW)
    (oWC : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.Supply.KnotC3.WhnfCoreHypAt M V) :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.Supply.KnotC3.WhnfCoreUaAt M V :=
  fun M _ hM V => whnfCoreUaAt_of hcv M V (oWC M hM V)

end ConLecheX86.Hand.Compose.PlugUA
