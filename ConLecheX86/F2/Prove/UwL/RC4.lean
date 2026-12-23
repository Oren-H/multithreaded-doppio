import ConLecheX86.F2.Prove.UwL.RCBase

open Kraken.X64

open ConLeche
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Loop (HDL limW uwlC resUW costUW)
open ConLecheX86.Prove.F7 (LiveE KnotWords fuelTop cStackSlack)

namespace ConLecheX86.F2.Prove.UwL

noncomputable section

variable [XHost] {W : KView} {E : Env}

set_option maxHeartbeats 4000000 in
theorem r_lookc {nc nd nm k : Nat} (hk : XInfixAt Code.code k) (_hL : Laws W E) (_hC : Callees W E nc nd nm) (g : St (KView.withEnv W)) (lim : Option Nat)
    (v : Handle) (args : List Handle) (raw : Option Handle) (b : Handle) (i : Nat) (rk : Nat) : Reg W E (.lookc g lim v args raw b i rk) := by
  intro x R ra t hE _
  cases raw with
  | none =>
    xenter hk
    obtain ⟨hB, h10, hAt, hdi, hsi, hcx, hq⟩ := hpre
    have h15 := hB.way.rB hE
    have h14 := hB.way.rS hE
    have hl : s.regs.r10.toBitVec.toNat = limWord lim := by rw [h10]; exact limW_toNat lim
    rw [memL_eq, ← h15, ← h14]
    xrun hk stops ["unfold_whnf_c__look_go", "unfold_whnf_c__r_look_go", "unfold_whnf_c__inst", "unfold_whnf_c__r_inst"]
    ·
      rename_i hu
      have hr : ¬ limWord lim < rk := by
        simp only [BitVec.ult, decide_eq_false_iff_not, hl, hcx] at hu; exact hu
      rw [decide_eq_false hr] at hq
      xcut (.inst g args none b i)
      · exact ⟨v, hB.nextC (look_no hq) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hAt, hdi, hsi⟩
      · rw [memL_eq, ← h15, ← h14]; exact hm
      all_goals omega
    ·
      rename_i hu
      have hr : limWord lim < rk := by
        simp only [BitVec.ult, decide_eq_true_eq, hl, hcx] at hu; exact hu
      rw [decide_eq_true hr] at hq
      xcut (.go g lim v args none b i)
      · exact ⟨hB.nextC rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h10, hAt, hdi, hsi, hq⟩
      · rw [memL_eq, ← h15, ← h14]; exact hm
      all_goals omega
  | some c =>
    xenter hk
    obtain ⟨hB, h10, hAt, hdi, hsi, hcx, hq⟩ := hpre
    have h15 := hB.way.rB hE
    have h14 := hB.way.rS hE
    have hl : s.regs.r10.toBitVec.toNat = limWord lim := by rw [h10]; exact limW_toNat lim
    rw [memL_eq, ← h15, ← h14]
    xrun hk stops ["unfold_whnf_c__look_go", "unfold_whnf_c__r_look_go", "unfold_whnf_c__inst", "unfold_whnf_c__r_inst"]
    ·
      rename_i hu
      have hr : ¬ limWord lim < rk := by
        simp only [BitVec.ult, decide_eq_false_iff_not, hl, hcx] at hu; exact hu
      rw [decide_eq_false hr] at hq
      xcut (.inst g args (some c) b i)
      · exact ⟨v, hB.nextC (look_no hq) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hAt, hdi, hsi⟩
      · rw [memL_eq, ← h15, ← h14]; exact hm
      all_goals omega
    ·
      rename_i hu
      have hr : limWord lim < rk := by
        simp only [BitVec.ult, decide_eq_true_eq, hl, hcx] at hu; exact hu
      rw [decide_eq_true hr] at hq
      xcut (.go g lim v args (some c) b i)
      · exact ⟨hB.nextC rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h10, hAt, hdi, hsi, hq⟩
      · rw [memL_eq, ← h15, ← h14]; exact hm
      all_goals omega

end

end ConLecheX86.F2.Prove.UwL
