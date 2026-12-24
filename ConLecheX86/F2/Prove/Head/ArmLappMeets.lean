import ConLecheX86.F2.Prove.Head.ArmLappL
import ConLecheX86.F2.Prove.Head.ArmLappO
import ConLecheX86.F2.Prove.Head.ArmLappR

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.ArmLapp

open WmCode

section
variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
variable {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
variable {M : Except Stop ((Handle × Bool) × RState)} {n₀ : Nat}
variable {post : MachineState → Prop} {i : Nat}

/-- **The application's arm with levels still to come.** -/
theorem arm_lapp {k : Nat} (hk : XInfixAt code_wm_run k) (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) (hend : EndsAt t R post)
    (hlv : (lvC (KView.withEnv W) (fun fe => (C fe y.e (K fe n y.e)).lv) n).Meets 0 (Kraken.Labels.label! "asks_wm_lv")) (f x : Handle) (g : G W) :
    (ConLecheX86.F2.Prove.Head.cuts L hs K C wm n y R ra t b M).Region post (.arm true (.app f x) g) := by
  intro s hpre m hmem
  obtain ⟨h, hv, -⟩ := hpre
  obtain ⟨k', hk'⟩ := infix_code hk
  exact (cuts L hs K C wm n y R ra t b M (wmMeas g.σ.store g.φ .ldisp g.s - 1)).runs_label
    (post := (ConLecheX86.F2.Prove.Head.cuts L hs K C wm n y R ra t b M).Tgt post (wmMeas g.σ.store g.φ .ldisp g.s - 1))
    (fun c => match c with
      | .app g f x => r_app hk' g f x
      | .appL g f x => r_appL hk hk' keeps falls hend hlv g f x
      | .opn g f x => r_opn hk' g f x
      | .rcd g f x L' => r_rcd hk hk' keeps falls hend hlv g f x L'
      | .rec0 g f x => r_rec0 hk' g f x
      | .next g f x A' w' => r_next hk' keeps falls g f x A' w') (.app g f x) (l := "wm_run__lapp") rfl (s := { s with dmem := m })
    ⟨h.regs (.inr rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl, by lia, hv⟩ hmem

end

end ConLecheX86.F2.Prove.Head.ArmLapp
