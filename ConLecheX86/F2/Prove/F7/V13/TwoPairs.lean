import ConLecheX86.F2.Prove.F7.V13.TwoPairsWalk
import ConLecheX86.F2.Prove.F7.V13.TwoPairsDown
import ConLecheX86.F2.Prove.F7.V13.TwoPairsLoop

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC
open ConLecheX86.F2.Prove.F7.V13.DefeqLazy (IsApp InMemR lazyNeC)

namespace ConLecheX86.F2.Prove.F7.V13.TwoPairs
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.DefeqLazy (LzM)

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

omit [XHost] in
theorem start_mem (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (y : KImg V) (φ : Nat) (aw bw : BitVec 32) (dw b0 : BitVec 64) :
    InMemR V x R ra t y φ aw bw dw b0 ⊢ PMem V x R ra t y φ aw bw dw b0 (memRegion (b0 + 24#64) 8) b0 0 [] := by
  unfold PMem InMemR
  rw [show pws [] = [] from rfl, pointsToWords64_nil, memRegion_zero, emp_sepConj, emp_sepConj]
  exact Entails.of_eq (by ac_rfl)

variable (PI : KnotH → EnvV → Nat → H → H → RM Bool) (LDS : Bool → KnotH → EnvV → Nat → H → H → RM DeltaStepH) (LR : Bool → KnotH → EnvV → Nat → H → H → RM LazyResH)
  {T : MachineState → Prop}

theorem pairs_run {k k1 : Nat} (hk : XInfixAt code k) (hk1 : XInfixAt ConLecheX86.F2.Prove.F7.V13.DefeqLazy.code k1) (n : Nat) (hn1 : 1 ≤ n) (hK : KnotMeets V K n)
    (hrefl : ∀ fe f e d a σ, (K fe (f + 1) e).defeq d a a σ = .ok (true, σ)) (hsi : (armC V K M3c.stuckIrrelHF2 n).Meets 0 (Kraken.Labels.label! "stuck_irrel"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (hT : ∀ st, (lazyNeC V K PI LDS LR n).Outcome 0 x R ra t st → T st)
    (σ0 : RState) (y0 : KImg V) (φ0 : Nat) (aw bw : BitVec 32) (dw b0 : BitVec 64) (hfix : Fix V x t dw b0) (haw : aw.toNat = x.a.a) (hbw : bw.toNat = x.a.b)
    (hM : LzM V K PI LDS LR n x x.σ = Dst V K n x σ0) (haa : IsApp σ0 x.a.a) (hab : IsApp σ0 x.a.b) {h : Handle} (hfa : Red.appFnS σ0.store x.a.a = some h)
    (hfb : Red.appFnS σ0.store x.a.b = some h) {s : MachineData} (N : Now V n x t b0 σ0 y0 φ0 s) (hsp : s.regs.rsp.toBitVec = b0) (hdi : s.regs.rdi.toBitVec.toNat = x.a.a)
    (hsi' : s.regs.rsi.toBitVec.toNat = x.a.b) (hm : SepProp.Satisfies (InMemR V x R ra t y0 φ0 aw bw dw b0) s.dmem) :
    Runs (Kraken.Labels.label! "defeq_two_types__walk") s T := by
  have hstk : Stk V x b0 (Dif [] []) s := ⟨by rw [hsp]; show b0 = b0 - 0#64; simp, Nat.zero_le _, fun h0 => absurd rfl h0⟩
  refine (cuts V K n x R ra t σ0 y0 φ0 aw bw dw b0).runs_label (fun i => ?_) (.walk x.a.a x.a.b [] []) rfl
    ⟨N, hstk, ⟨rfl, rfl, N.la, fun _ hz => absurd hz List.not_mem_nil⟩, ⟨rfl, rfl, N.lb, fun _ hz => absurd hz List.not_mem_nil⟩, rfl, haa, hab, hdi, hsi'⟩ ?_
  · cases i with
    | walk c d A B => exact r_walk V K PI LDS LR hk n x R ra t hT σ0 y0 φ0 aw bw dw b0 hfix c d A B
    | down c d A B => exact r_down V K hk n x R ra t σ0 y0 φ0 aw bw dw b0 hfix c d A B
    | fin c d A B => exact r_fin V K hk n hn1 hrefl x R ra t σ0 y0 φ0 aw bw dw b0 hfix haa hab hfa hfb c d A B
    | loop σ y φ all ps p pd => exact r_loop V K PI LDS LR hk n hK x R ra t hT σ0 y0 φ0 aw bw dw b0 hfix σ y φ all ps p pd
    | no σ y φ => exact r_no V K PI LDS LR hk n hsi x R ra t hT σ0 y0 φ0 aw bw dw b0 hfix haw hbw hM σ y φ
    | yes σ y φ => exact r_yes V K PI LDS LR hk hk1 n x R ra t hT σ0 y0 φ0 aw bw dw b0 hfix hM σ y φ
  · show SepProp.Satisfies (PMem V x R ra t y0 φ0 aw bw dw b0 (memRegion (b0 + 24#64) 8) s.regs.rsp.toBitVec 0 []) s.dmem
    rw [hsp]
    exact SepProp.Satisfies.mono (start_mem V x R ra t y0 φ0 aw bw dw b0) hm

end ConLecheX86.F2.Prove.F7.V13.TwoPairs
