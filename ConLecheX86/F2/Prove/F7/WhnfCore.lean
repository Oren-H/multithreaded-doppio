import ConLecheX86.F2.Prove.F7.WcR1
import ConLecheX86.F2.Prove.F7.WcR2
import ConLecheX86.F2.Prove.F7.WcR3
import ConLecheX86.F2.Prove.F7.WcR4
import ConLecheX86.F2.Prove.F7.WcR5
import ConLecheX86.F2.Prove.F7.WcLoop
import ConLecheX86.F2.Prove.F7.WcR1T
import ConLecheX86.F2.Prove.F7.WcProj
import ConLecheX86.F2.Prove.F7.WcPeel
import ConLecheX86.F2.Prove.F7.WcAgain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLeche

namespace ConLecheX86.F2.Prove.F7.WhnfCore

open ConLecheX86.F2.Prove.F7

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

variable {W K L}

/-- The hypotheses do not read the count. -/
theorem Hyp.at' {N : ConLecheX86.Prove.F7.WhnfCore.Needs} (H : Hyp W K L N) (r : Nat) : Hyp W K (L.at r) N :=
  { get := H.get, put := H.put, mkn := H.mkn, rp := H.rp, ir := H.ir, irr := H.irr, irc := H.irc, i1 := H.i1, sl := H.sl, sf := H.sf, ef := H.ef, hng := H.hng, hnp := H.hnp, hnm := H.hnm,
    hnr := H.hnr, hni := H.hni, hnrr := H.hnrr, hn1 := H.hn1, hKC := H.hKC, pl := H.pl, again := H.again, t2 := H.t2, far := H.far }

variable (W K L)

/-- **Every cut at every count runs to the outcome of the contract**, on every host that holds the version's code of `whnf_core`, at every placement `k`, from the family below `n` and
the callees' contracts (`Hyp W K L N`). -/
theorem cut_runs {k : Nat} (hk : XInfixAt code k) {N : ConLecheX86.Prove.F7.WhnfCore.Needs}
    (H : Hyp W K L N) (n : Nat) (hbelow : KnotBelow (KView.withEnv W) K n) (y : KArgs (KView.withEnv W) ConLecheX86.Prove.F7.HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (hd : y.a.d < 2 ^ 64) (r : Nat) (i : Cut (KView.withEnv W)) (s : MachineData) (hp : (cuts W K (L.at r) n y R ra t).P i s) :
    Runs ((cuts W K (L.at r) n y R ra t).addr i) s ((whnfCoreC (KView.withEnv W) K n).Outcome 0 y R ra t) := by
  have hentry : (cutsA W K L n y R ra t).Region ((whnfCoreC (KView.withEnv W) K n).Outcome 0 y R ra t) (4, .entry) :=
    reg_all W K L (r_entry W K (L.at 4) hk (H.at' 4) rfl n hbelow y R ra t hd)
  refine (cutsA W K L n y R ra t).runs (fun j => ?_) (r, i) s hp
  obtain ⟨q, j⟩ := j
  match j with
  | .entry => exact fun s hp m hm => hentry s hp m hm
  | .loop σ x φ m P cur => exact reg_all W K L (r_loop W K (L.at q) hk (H.at' q) n hbelow y R ra t σ x φ m P cur hd)
  | .app σ x φ m P cur => exact reg_all W K L (r_app W K (L.at q) hk (H.at' q) n hbelow y R ra t σ x φ m P cur hd)
  | .ns σ x φ m P cur k h => exact reg_all W K L (r_ns W K (L.at q) hk (H.at' q) n hbelow y R ra t σ x φ m P cur k h hd)
  | .peel σ x φ m P cur ws tb i => exact reg_all W K L (r_peel W K (L.at q) hk (H.at' q) n hbelow y R ra t σ x φ m P cur ws tb i hd)
  | .peel_l σ x φ m P cur ws tb i => exact reg_all W K L (r_peel_l W K (L.at q) hk (H.at' q) n hbelow y R ra t σ x φ m P cur ws tb i hd)
  | .pend σ x φ m P cur ws tb i => exact reg_all W K L (r_pend W K (L.at q) hk (H.at' q) n hbelow y R ra t σ x φ m P cur ws tb i hd)
  | .nl σ x φ m P cur ws v => exact reg_all W K L (r_nl W K (L.at q) hk (H.at' q) n hbelow y R ra t σ x φ m P cur ws v hd)
  | .contk σ x φ m P cur r =>
    rcases Bool.eq_false_or_eq_true y.a.f with hf | hf
    · exact r_contk_cheap W K L hk H n hbelow y R ra t q σ x φ m P cur r hd hf
    · exact reg_all W K L (r_contk W K (L.at q) hk (H.at' q) n hbelow y R ra t σ x φ m P cur r hd hf)
  | .donek σ x φ P cur r => exact reg_all W K L (r_donek W K (L.at q) hk (H.at' q) n hbelow y R ra t σ x φ P cur r hd)
  | .donep σ x φ P cur r => exact reg_all W K L (r_donep W K (L.at q) hk (H.at' q) n hbelow y R ra t σ x φ P cur r hd)
  | .proj σ x φ m P cur => exact reg_all W K L (r_proj W K (L.at q) hk (H.at' q) n hbelow y R ra t σ x φ m P cur hd)
  | .lett σ x φ m P cur => exact reg_all W K L (r_lett W K (L.at q) hk (H.at' q) n hbelow y R ra t σ x φ m P cur hd)
  | .finish σ x φ P r => exact reg_all W K L (r_finish W K (L.at q) hk (H.at' q) n hbelow y R ra t σ x φ P r hd)
  | .store σ x φ P r => exact reg_all W K L (r_store W K (L.at q) hk (H.at' q) n hbelow y R ra t σ x φ P r hd)

/-- **`whnf_core` meets its contract at rank `n`**: from its entry, with four counted steps left. -/
theorem whnf_core_meets_code {k : Nat} (hk : XInfixAt code k) {N : ConLecheX86.Prove.F7.WhnfCore.Needs}
    (H : Hyp W K L N) (n : Nat) (hbelow : KnotBelow (KView.withEnv W) K n) :
    (whnfCoreC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf_core") := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hd : y.a.d < 2 ^ 64 := by
    obtain ⟨_, _, ⟨_, _, h3, _⟩, _⟩ := hargs
    rw [← h3]; exact BitVec.isLt _
  exact cut_runs W K L hk H n hbelow y R ra t hd 4 .entry t
    ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk.ret (by omega)⟩, hmem⟩

end ConLecheX86.F2.Prove.F7.WhnfCore
