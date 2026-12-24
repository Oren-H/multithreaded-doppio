import ConLecheX86Text.Version26
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaCv
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaEk
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaPeel
import ConLecheX86.F2.Prove.F7.WhnfCore
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.F7.WhnfCoreCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F7 (KView KArgs KImg)
open ConLecheX86.Prove.F7 (HD)
open ConLecheX86.Hand.Prove.F7.WhnfCoreUaC (uaC)
open ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts (cuts)

namespace ConLecheX86.Hand.Prove.F7.WhnfCoreUaMeets

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : ConLecheX86.F2.Prove.F7.WhnfCore.WcL)

/-- The region of the cut `j` of `cuts` to `uaC`'s outcome. -/
abbrev Rg (nua n : Nat) (y : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (j : ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Cut (KView.withEnv W)) : Prop :=
  (cuts W K nua n y R ra t).Region ((uaC (KView.withEnv W) K nua n).Outcome 0 y R ra t) j

theorem wc_code {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.whnf_core k) :
    XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k := by
  rw [ConLecheX86.F2.Prove.F7.WhnfCore.code_eq_text]
  exact hk

/-- **The join**: if every cut of `cuts` has its region to `uaC`'s outcome, at every call, then
`whnf_core_ua` meets `uaC` at rank `n`. -/
theorem meets_of_regions (nua n : Nat)
    (hr : ∀ (y : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData) j, Rg W K nua n y R ra t j) :
    (uaC (KView.withEnv W) K nua n).Meets 0 (Kraken.Labels.label! "whnf_core_ua") := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts W K nua n y R ra t).runs_label (hr y R ra t) .entry rfl
    ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk.ret (by omega)⟩ hmem

open ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode in
/-- The groups of `whnf_core_ua`'s blocks inside them. -/
theorem groups_of {k : Nat} (hk : XInfixAt codeUA k) :
    (∃ k', XInfixAt uaPre k') ∧ (∃ k', XInfixAt uaPeel k') ∧ (∃ k', XInfixAt uaExits k') := by
  simp only [codeUA] at hk
  exact ⟨⟨_, hk.append_left.append_left.append_left⟩, ⟨_, hk.append_left.append_left.append_right⟩,
    ⟨_, hk.append_left.append_right⟩⟩

/-- **`whnf_core_ua` meets `uaC`** at rank `n`: on the block fact of its code and `whnf_core`'s, the knot's
hypotheses `H` below `n` (`inst_rev_range_c`, `inst_rev_range_m` and `mk_app_n` among them), and the contracts of its callees `env_find`
and `const_val_at`. -/
theorem whnf_core_ua_meets_code {k k0 : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.codeUA k)
    (hk0 : XInfixAt ConLecheX86.Text.Version26.fn.whnf_core k0)
    {N : ConLecheX86.Prove.F7.WhnfCore.Needs} (H : ConLecheX86.F2.Prove.F7.WhnfCore.Hyp W K L N) (nua n : Nat)
    (hbelow : ConLecheX86.F2.Prove.F7.KnotBelow (KView.withEnv W) K n)
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hCV : (ConLecheX86.F2.Prove.F5c.constValAtK (KView.withEnv W)).Meets 0 (Kraken.Labels.label! "const_val_at"))
    (hW : ConLecheX86.Hand.Prove.F7.CvHit.CvT9 W) :
    (uaC (KView.withEnv W) K nua n).Meets 0 (Kraken.Labels.label! "whnf_core_ua") := by
  obtain ⟨⟨kp, hkp⟩, ⟨kl, hkl⟩, ⟨kx, hkx⟩⟩ := groups_of hk
  obtain ⟨kq, hkq⟩ := ConLecheX86.Hand.Prove.F7.WhnfCoreUaPeel.plCode_at hk
  have hc := wc_code hk0
  refine meets_of_regions W K nua n fun y R ra t j => ?_
  match j with
  | .entry => exact ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.r_entry W K hk nua n y R ra t
  | .sl cur m => exact ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.r_sl W K hk nua n y R ra t cur m
  | .sd kk hd => exact ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.r_sd W K hk nua n hEF y R ra t kk hd
  | .none0 => exact ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.r_none0 W K hkx nua n y R ra t
  | .fr kk hd nm lsu cv av bv φc =>
    exact ConLecheX86.Hand.Prove.F7.WhnfCoreUaEk.r_fr W K hkp nua n hCV hW y R ra t kk hd nm lsu cv av bv φc
  | .cv kk v σ1 x1 φ1 => exact ConLecheX86.Hand.Prove.F7.WhnfCoreUaCv.r_cv W K hkp nua n y R ra t kk v σ1 x1 φ1
  | .wm σ x φ v kc ws i cur =>
    exact ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.r_wm W K hkp nua n y R ra t σ x φ v kc ws i cur
  | .pl σ x φ v ws tb i => exact ConLecheX86.Hand.Prove.F7.WhnfCoreUaPeel.r_pl W K hkq nua n y R ra t σ x φ v ws tb i
  | .pe σ x φ v ws tb i =>
    exact ConLecheX86.Hand.Prove.F7.WhnfCoreUaPeel.r_pe W K L hkl H nua n y R ra t σ x φ v ws tb i
  | .pd σ x φ a ws =>
    exact ConLecheX86.Hand.Prove.F7.WhnfCoreUaPeel.r_pd W K L hkl hc H nua n hbelow y R ra t σ x φ a ws
  | .k0 σ x φ v => exact ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.r_k0 W K hkx nua n y R ra t σ x φ v
  | .nl σ x φ v ws => exact ConLecheX86.Hand.Prove.F7.WhnfCoreUaPeel.r_nl W K L hkx H nua n y R ra t σ x φ v ws
  | .tail σ x φ a => exact ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.r_tail W K L hkx hc H nua n hbelow y R ra t σ x φ a
  | .none σ x φ => exact ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.r_none W K hkx nua n y R ra t σ x φ

end ConLecheX86.Hand.Prove.F7.WhnfCoreUaMeets
