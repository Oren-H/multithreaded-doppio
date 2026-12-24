import ConLecheX86.Hand.Prove.F7.ProjLazyEntry
import ConLecheX86.Hand.Prove.F7.ProjLazyApp
import ConLecheX86.Hand.Prove.F7.ProjLazyK1
import ConLecheX86.Hand.Prove.F7.ProjLazyKhead
import ConLecheX86.Hand.Prove.F7.ProjLazyDef
import ConLecheX86.Hand.Prove.F7.ProjLazyPeel
import ConLecheX86.Hand.Prove.F7.ProjLazyTail
import ConLecheX86.Hand.Prove.F7.ProjLazyBuf
import ConLecheX86.Hand.Prove.F7.ProjLazyWalk1

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.Hand.Prove.F7.ProjLazy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

noncomputable section

section Final

variable (W : ConLecheX86.F2.Prove.F7.KView) [XHost] (K : EnvV → Nat → Bool → KnotH) (L : Lim2)

/-- **`proj_lazy` meets `plC`** at rank `f` and every need `npl`, on the hand-written blocks placed anywhere in
any host program, whenever its callees meet their contracts (the three on the knot below with needs below the
slack) and the view gives the facts `reduce_nat`'s tests read. -/
theorem proj_lazy_meets_code {k : Nat} (hk : XInfixAt codePL k) (npl f : Nat) {ng nr nrr ns np : Nat}
    (hng : ng + 128 ≤ cStackSlack) (hnr : nr + 128 ≤ cStackSlack) (hnrr : nrr + 128 ≤ cStackSlack)
    (hns : ns + 128 ≤ cStackSlack) (hnp : np + 128 ≤ cStackSlack)
    (hRn : ConLecheX86.F2.Prove.F7.ReduceNat.RnView (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hSL : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hG : (ConLecheX86.F2.Prove.F7.Whnf.getC (ConLecheX86.F2.Prove.F7.KView.withEnv W)
      (fun fe e h => probeU fe e .whnf h) ng).Meets 0 (Kraken.Labels.label! "kr_x_get"))
    (hXS : (ConLecheX86.Hand.Prove.F7.AsksC.asksSeenK (ConLecheX86.F2.Prove.F7.KView.withEnv W) ns).Meets 0 (Kraken.Labels.label! "asks_seen"))
    (hP : (ConLecheX86.F2.Prove.F7.Whnf.putC (ConLecheX86.F2.Prove.F7.KView.withEnv W)
      (fun fe e h v => putUMF2 L fe e .whnf h v) np).Meets 0 (Kraken.Labels.label! "kr_x_put"))
    (hCV : (ConLecheX86.F2.Prove.F7.asksConstValK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0
      (Kraken.Labels.label! "asks_const_val"))
    (hCI : (ConLecheX86.Hand.Prove.F7.AsksC.asksConstInstK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0
      (Kraken.Labels.label! "asks_const_inst"))
    (hW : ConLecheX86.Hand.Prove.F7.CvHit.CvT9 W)
    (hRP : (ConLecheX86.F2.Prove.F7.WhnfCore.rpC W K nr f).Meets 0 (Kraken.Labels.label! "reduce_proj"))
    (hSF : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hIR : (ConLecheX86.Hand.Prove.F7.AsksC.asksRangeMcK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nrr).Meets 0
      (Kraken.Labels.label! "asks_range_mc"))
    (hLR : (ConLecheX86.Hand.Prove.F7.AsksC.asksInstLrK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0 (Kraken.Labels.label! "asks_inst_lr")) :
    (plC W K L npl f).Meets 0 (Kraken.Labels.label! "proj_lazy") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts W K L npl f x R ra t).runs_label
    (fun
      | .entry => r_entry W K L hk npl f x R ra t
      | .probe => r_probe W K L hk npl f x R ra t hng hG
      | .app x1 φ1 => r_app W K L hk npl f x R ra t hSL hRn x1 φ1
      | .k1 x1 φ1 h c us => r_k1 W K L hk npl f x R ra t hRn x1 φ1 h c us
      | .dfn x1 φ1 h c us na => r_dfn W K L hk npl f x R ra t hEF x1 φ1 h c us na
      | .dfk x1 h c us na φc ci => r_dfk W K L hk npl f x R ra t hW x1 h c us na φc ci
      | .peel g hh na j tt => r_peel W K L hk npl f x R ra t g hh na j tt
      | .peel_l g hh na j tt => r_peel_l W K L hk npl f x R ra t g hh na j tt
      | .body g hh na b => r_body W K L hk npl f x R ra t hnr hRP hSL g hh na b
      | .khead g hh na b f' kh => r_khead W K L hk npl f x R ra t hRn g hh na b f' kh
      | .kok g hh na b f' => r_kok W K L hk npl f x R ra t hns hXS hW g hh na b f'
      | .lvf g hh na b f' => r_lvf W K L hk npl f x R ra t g hh na b f'
      | .lvtwo g hh na b f' => r_lvtwo W K L hk npl f x R ra t hCI g hh na b f'
      | .whole g hh na b f' => r_whole W K L hk npl f x R ra t hCV g hh na b f'
      | .peel2 g na b f' j tt => r_peel2 W K L hk npl f x R ra t g na b f' j tt
      | .lvk g na b f' a w => r_lvk W K L hk npl f x R ra t g na b f' a w
      | .buf g na b f' a w => r_buf W K L hk npl f x R ra t hSF g na b f' a w
      | .walk g na b f' a w args => r_walk W K L hk npl f x R ra t hnrr hIR hLR g na b f' a w args
      | .walked g na b a r u args => r_walked W K L hk npl f x R ra t hnp hP hnr hRP g na b a r u args
      | .closed g hh f' => r_closed W K L hk npl f x R ra t hCI hW g hh f'
      | .clk g f' => r_clk W K L hk npl f x R ra t g f'
      | .none_ g => r_none W K L hk npl f x R ra t g
      | .ret g v => r_ret W K L hk npl f x R ra t g v)
    .entry rfl
    ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end Final

end

end ConLecheX86.Hand.Prove.F7.ProjLazy
