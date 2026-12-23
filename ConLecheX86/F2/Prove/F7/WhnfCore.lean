import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F7.WcR1
import ConLecheX86.F2.Prove.F7.WcR2
import ConLecheX86.F2.Prove.F7.WcR3
import ConLecheX86.F2.Prove.F7.WcR4
import ConLecheX86.F2.Prove.F7.WcR5
import ConLecheX86.F2.Prove.F7.WcLoop
import ConLecheX86.F2.Prove.F7.WcR1T
import ConLecheX86.F2.Prove.F7.WcProj
import ConLecheX86.F2.Prove.F7.WcPeel

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLeche

namespace ConLecheX86.F2.Prove.F7.WhnfCore

open ConLecheX86.F2.Prove.F7

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

theorem whnf_core_meets_code {k : Nat} (hk : XInfixAt code k) {N : ConLecheX86.Prove.F7.WhnfCore.Needs}
    (H : Hyp W K L N) (n : Nat) (hbelow : KnotBelow (KView.withEnv W) K n) :
    (whnfCoreC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf_core") := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hd : y.a.d < 2 ^ 64 := by
    obtain ⟨_, _, ⟨_, _, h3, _⟩, _⟩ := hargs
    rw [← h3]; exact BitVec.isLt _
  exact (cuts W K L n y R ra t).runs_label
    (fun
      | .entry => r_entry W K L hk H n hbelow y R ra t hd
      | .loop σ x φ m P cur => r_loop W K L hk H n hbelow y R ra t σ x φ m P cur hd
      | .app σ x φ m P cur => r_app W K L hk H n hbelow y R ra t σ x φ m P cur hd
      | .ns σ x φ m P cur k h => r_ns W K L hk H n hbelow y R ra t σ x φ m P cur k h hd
      | .peel σ x φ m P cur ws tb i => r_peel W K L hk H n hbelow y R ra t σ x φ m P cur ws tb i hd
      | .peel_l σ x φ m P cur ws tb i => r_peel_l W K L hk H n hbelow y R ra t σ x φ m P cur ws tb i hd
      | .pend σ x φ m P cur ws tb i => r_pend W K L hk H n hbelow y R ra t σ x φ m P cur ws tb i hd
      | .nl σ x φ m P cur ws v => r_nl W K L hk H n hbelow y R ra t σ x φ m P cur ws v hd
      | .contk σ x φ m P cur r => r_contk W K L hk H n hbelow y R ra t σ x φ m P cur r hd
      | .donek σ x φ P cur r => r_donek W K L hk H n hbelow y R ra t σ x φ P cur r hd
      | .donep σ x φ P cur r => r_donep W K L hk H n hbelow y R ra t σ x φ P cur r hd
      | .proj σ x φ m P cur => r_proj W K L hk H n hbelow y R ra t σ x φ m P cur hd
      | .lett σ x φ m P cur => r_lett W K L hk H n hbelow y R ra t σ x φ m P cur hd
      | .finish σ x φ P r => r_finish W K L hk H n hbelow y R ra t σ x φ P r hd
      | .store σ x φ P r => r_store W K L hk H n hbelow y R ra t σ x φ P r hd)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc,
      hstk.ret (by omega)⟩ hmem

theorem whnf_core_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.whnf_core k)
    {N : ConLecheX86.Prove.F7.WhnfCore.Needs} (H : Hyp W K L N) (n : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K n) :
    (whnfCoreC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf_core") :=
  whnf_core_meets_code W K L (code_eq_text ▸ hk) H n hbelow

end ConLecheX86.F2.Prove.F7.WhnfCore
