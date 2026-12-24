import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.F7.PrepareMajor
import ConLecheX86.F2.Prove.F7.SlcLink

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.PrepareMajor
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open_if_ns ConLecheX86.F2.Prove.F7

/-- The blocks are the pinned text of `prepare_major`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version30.fn.prepare_major := by rfl

section Text

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

theorem prepare_major_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.prepare_major k) (n : Nat)
    (hns : NatSuccSlot (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hnh : ∀ (s : RState) (nm : ConLeche.Name) (h : Handle), s.store.WF → s.store.decodeN h = some nm →
      (Red.nameHF2 nm).run s = .ok (h, s))
    (hmtc : (majorToCtorC W K n).Meets 0 (Kraken.Labels.label! "major_to_ctor"))
    (hmip : (majorIsProofC W K n).Meets 0 (Kraken.Labels.label! "major_is_proof"))
    (hwhnf : (whnfC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf"))
    (hlm : (litMajorC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "lit_major_to_ctor")) :
    (prepareMajorC W K n).Meets 0 (Kraken.Labels.label! "prepare_major") :=
  prepare_major_meets_code W K (code_eq_text ▸ hk) n hns hnh hmtc hmip hwhnf hlm

end Text

theorem prepare_major_meets_closed [XHost] (W : ConLecheX86.F2.Prove.F7.KView)
    (K : ConLecheX86.Model.EnvV → Nat → Bool → ConLecheX86.Model.KnotH) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version30.fn.prepare_major k) (n : Nat)
    (hns : ConLecheX86.F2.Prove.F7.NatSuccSlot W.withEnv)
    (hmtc : (ConLecheX86.F2.Prove.F7.majorToCtorC W K n).Meets 0 (Kraken.Labels.label! "major_to_ctor"))
    (hmip : (ConLecheX86.F2.Prove.F7.majorIsProofC W K n).Meets 0 (Kraken.Labels.label! "major_is_proof"))
    (hwhnf : (ConLecheX86.F2.Prove.F7.whnfC W.withEnv K n).Meets 0 (Kraken.Labels.label! "whnf"))
    (hlm : (ConLecheX86.F2.Prove.F7.litMajorC W.withEnv K n).Meets 0 (Kraken.Labels.label! "lit_major_to_ctor")) :
    (ConLecheX86.F2.Prove.F7.prepareMajorC W K n).Meets 0 (Kraken.Labels.label! "prepare_major") :=
  prepare_major_meets W K hk n hns (fun s nm h hwf hd => ConLecheX86.F2.Prove.F7.Slc.nameH_hit s nm h hwf hd)
    hmtc hmip hwhnf hlm

end ConLecheX86.F2.Prove.F7.PrepareMajor
