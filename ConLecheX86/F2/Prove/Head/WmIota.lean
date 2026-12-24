import ConLecheX86.F2.Prove.Head.WmIotaEntry
import ConLecheX86.F2.Prove.Head.WmIotaPeel
import ConLecheX86.F2.Prove.Head.WmIotaHit
import ConLecheX86.F2.Prove.Head.WmIotaRaw
import ConLecheX86.F2.Prove.Head.WmIotaPrep
import ConLecheX86.F2.Prove.Head.WmIotaSh
import ConLecheX86.F2.Prove.Head.WmIotaMajor
import ConLecheX86.F2.Prove.Head.WmIotaSpine
import ConLecheX86.F2.Prove.Head.WmIotaRule
import ConLecheX86.F2.Prove.Head.WmIotaOk
import ConLecheX86.F2.Prove.Head.WmIotaPut

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName)

namespace ConLecheX86.F2.Prove.F7.WmIota

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

section Meets

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **`wm_iota` meets `wmIotaC` at rank `n`**, its code placed anywhere. -/
theorem wm_iota_meets_code (hs : W.Stk) {k : Nat} (hk : XInfixAt code k) (n nd : Nat) (hnd : nd ≤ 65536)
    (hns : SuccSlot W)
    (hpm : (prepareMajorC W K n).Meets 0 (Kraken.Labels.label! "prepare_major"))
    (hmtc : (majorToCtorC W K n).Meets 0 (Kraken.Labels.label! "major_to_ctor"))
    (hwh : (whnfC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf"))
    (hlm : (litMajorC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "lit_major_to_ctor"))
    (hrba : (ruleBodyAtK W nd).Meets 0 (Kraken.Labels.label! "rule_body_at")) :
    (wmIotaC W K n).Meets 0 (Kraken.Labels.label! "wm_iota") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨⟨h14, h15, hregs, hrep, hφn, hφt, hlo, -⟩, hxi⟩ := id hargs
  obtain ⟨hK, -, harea⟩ := id hacc
  exact (cuts W K n x R ra t).runs_label
    (fun
      | .entry => r_entry W K hk n x R ra t
      | .w i h => r_w W K hk n hns x R ra t i h
      | .ask0 h cj usj cvj nP nF ind => r_ask0 W K hk n hs x R ra t h cj usj cvj nP nF ind
      | .succ h cj usj cvj nP nF ind => r_succ W K hk n x R ra t h cj usj cvj nP nF ind
      | .go y => r_go W K hs hk n x R ra t y
      | .peel y j h => r_peel W K hk n x R ra t y j h
      | .prep => r_prep W K hs hk n x R ra t
      | .sh σs xs => r_sh W K hk n hwh hlm x R ra t σs xs
      | .slow => r_slow W K hk n hpm x R ra t
      | .have0 h cj usj cvj nP nF ind => r_have0 W K hk n x R ra t h cj usj cvj nP nF ind
      | .sw σ₂ x₂ φ₂ m₁ i h => r_sw W K hk n x R ra t σ₂ x₂ φ₂ m₁ i h
      | .ask1 g h => r_ask1 W K hk n hs x R ra t g h
      | .sm σ₂ x₂ φ₂ m₁ => r_sm W K hk n hmtc x R ra t σ₂ x₂ φ₂ m₁
      | .back v σ₁ x₁ φ₁ => r_back W K hk n x R ra t v σ₁ x₁ φ₁
      | .v g i h => r_v W K hk n x R ra t g i h
      | .hav g => r_hav W K hk n x R ra t g
      | .rule g i => r_rule W K hk n x R ra t g i
      | .found g i => r_found W K hk n x R ra t g i
      | .nocert g rl => r_nocert W K hk n x R ra t g rl
      | .ok g rl => r_ok W K hs hk n nd hnd hrba x R ra t g rl
      | .nk b major nf σo xo φo => r_nk W K hk n x R ra t b major nf σo xo φo
      | .ask g => r_ask W K hk n x R ra t g
      | .none σo xo φo => r_none W K hk n x R ra t σo xo φo)
    .entry rfl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨h14, h15, hal, harea, hlo, hφn, hφt, hregs, hxi.1, hxi.2, hrep, hK⟩⟩ hmem

end Meets

end ConLecheX86.F2.Prove.F7.WmIota
