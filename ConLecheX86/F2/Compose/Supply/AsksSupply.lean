import ConLecheX86.F2.Prove.F7.AsksMeets
import ConLecheX86.F2.Prove.F7.AsksText
import ConLecheX86.F2.Prove.F7.AsksK
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.Compose.HostOf
import ConLecheX86.Hand.Prove.F7.AsksC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Asks

namespace ConLecheX86.F2.Compose.Supply.AsksSupply

local notation "CODE" => ConLecheX86.Text.Version37.code
local notation "RO" => ConLecheX86.Text.Version37.rodata

section Places
variable [XHost] [HostOf CODE RO]

theorem placed : ∃ k, XInfixAt (codeInstLr ++ codeConstVal ++ codeConstInst ++ codeUnfold ++ codeInst1M ++ codeInfer ++ codeCaseAt ++ codeRangeM ++ codeRangeBig ++ codeRangeC ++
    codeRangeMc ++ codeGet ++ codeWmLv ++ codeSeen ++ codeSeenBy) k := by
  obtain ⟨k, p⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_asks
  rw [code_eq_text] at p
  exact ⟨k, p⟩

theorem at_seenBy : ∃ k, XInfixAt codeSeenBy k := by obtain ⟨_, p⟩ := placed; exact ⟨_, p.append_right⟩
theorem at_seen : ∃ k, XInfixAt codeSeen k := by obtain ⟨_, p⟩ := placed; exact ⟨_, p.append_left.append_right⟩
theorem at_wmLv : ∃ k, XInfixAt codeWmLv k := by obtain ⟨_, p⟩ := placed; exact ⟨_, p.append_left.append_left.append_right⟩
theorem at_get : ∃ k, XInfixAt codeGet k := by obtain ⟨_, p⟩ := placed; exact ⟨_, p.append_left.append_left.append_left.append_right⟩
theorem at_rangeMc : ∃ k, XInfixAt codeRangeMc k := by obtain ⟨_, p⟩ := placed; exact ⟨_, p.append_left.append_left.append_left.append_left.append_right⟩
theorem at_rangeC : ∃ k, XInfixAt codeRangeC k := by obtain ⟨_, p⟩ := placed; exact ⟨_, p.append_left.append_left.append_left.append_left.append_left.append_right⟩

theorem placed9 : ∃ k, XInfixAt (codeInstLr ++ codeConstVal ++ codeConstInst ++ codeUnfold ++ codeInst1M ++ codeInfer ++ codeCaseAt ++ codeRangeM ++ codeRangeBig) k := by
  obtain ⟨_, p⟩ := placed; exact ⟨_, p.append_left.append_left.append_left.append_left.append_left.append_left⟩

theorem at_rangeBig : ∃ k, XInfixAt codeRangeBig k := by obtain ⟨_, p⟩ := placed9; exact ⟨_, p.append_right⟩
theorem at_rangeM : ∃ k, XInfixAt codeRangeM k := by obtain ⟨_, p⟩ := placed9; exact ⟨_, p.append_left.append_right⟩
theorem at_caseAt : ∃ k, XInfixAt codeCaseAt k := by obtain ⟨_, p⟩ := placed9; exact ⟨_, p.append_left.append_left.append_right⟩
theorem at_infer : ∃ k, XInfixAt codeInfer k := by obtain ⟨_, p⟩ := placed9; exact ⟨_, p.append_left.append_left.append_left.append_right⟩
theorem at_inst1M : ∃ k, XInfixAt codeInst1M k := by obtain ⟨_, p⟩ := placed9; exact ⟨_, p.append_left.append_left.append_left.append_left.append_right⟩

theorem placed4 : ∃ k, XInfixAt (codeInstLr ++ codeConstVal ++ codeConstInst ++ codeUnfold) k := by
  obtain ⟨_, p⟩ := placed9; exact ⟨_, p.append_left.append_left.append_left.append_left.append_left⟩

theorem at_unfold : ∃ k, XInfixAt codeUnfold k := by obtain ⟨_, p⟩ := placed4; exact ⟨_, p.append_right⟩
theorem at_constInst : ∃ k, XInfixAt codeConstInst k := by obtain ⟨_, p⟩ := placed4; exact ⟨_, p.append_left.append_right⟩
theorem at_constVal : ∃ k, XInfixAt codeConstVal k := by obtain ⟨_, p⟩ := placed4; exact ⟨_, p.append_left.append_left.append_right⟩
theorem at_instLr : ∃ k, XInfixAt codeInstLr k := by obtain ⟨_, p⟩ := placed4; exact ⟨_, p.append_left.append_left.append_left⟩

end Places

variable [XHost] [HostOf CODE RO] {W : KView} (hs : W.Stk)
include hs

/-! ## The routines without a rank -/

theorem constVal_of (h : (ConLecheX86.F2.Prove.F5c.constValAtK (KView.withEnv W)).Meets 0 (Kraken.Labels.label! "const_val_at")) :
    (ConLecheX86.F2.Prove.F7.asksConstValK (KView.withEnv W)).Meets 0 (Kraken.Labels.label! "asks_const_val") := by
  obtain ⟨_, p⟩ := at_constVal
  refine rmG_iff.mp (asks_const_val_of hs (xa := fun _ => True) (fun σ a t t' e hr => ?_) (fun _ h => h) (by decide) p (rmG_iff.mpr h))
  show ConLecheX86.Prove.F5c.CK.regs σ.asked a t'
  unfold ConLecheX86.Prove.F5c.CK.regs; rw [e]; exact hr

theorem constInst_of (h : (ConLecheX86.Hand.Prove.F7.ConstInst.constInstAtK (KView.withEnv W)).Meets 0 (Kraken.Labels.label! "const_inst_at")) :
    (ConLecheX86.Hand.Prove.F7.AsksC.asksConstInstK (KView.withEnv W)).Meets 0 (Kraken.Labels.label! "asks_const_inst") := by
  obtain ⟨_, p⟩ := at_constInst
  refine rmG_iff.mp (asks_const_inst_of hs (xa := fun _ => True) (fun σ a t t' e hr => ?_) (fun _ h => h) (by decide) p (rmG_iff.mpr h))
  show ConLecheX86.Hand.Prove.F7.ConstInst.CI.regs σ.asked a t'
  unfold ConLecheX86.Hand.Prove.F7.ConstInst.CI.regs; rw [e]; exact hr

theorem instLr_of (h : (ConLecheX86.F2.Prove.F7.InstLr.instLrK (KView.withEnv W)).Meets 0 (Kraken.Labels.label! "inst_lr")) :
    (ConLecheX86.Hand.Prove.F7.AsksC.asksInstLrK (KView.withEnv W)).Meets 0 (Kraken.Labels.label! "asks_inst_lr") := by
  obtain ⟨_, p⟩ := at_instLr
  refine asks_inst_lr_of hs (sg := ConLecheX86.F2.Prove.F7.InstLr.lrSig) (xa := fun a => a.a.fits a.fe a.σ) (xa' := fun a => a.a.fits a.fe a.σ)
    (fun σ a t t' e hr => ?_) (fun _ h => h) (by decide) p h
  show ConLecheX86.F2.Prove.F7.InstLr.LrA.regs σ.asked a t'
  unfold ConLecheX86.F2.Prove.F7.InstLr.LrA.regs; rw [e]; exact hr

theorem infer_of (K : EnvV → Nat → Bool → KnotH) (n : Nat) (h : (inferC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "infer")) :
    (asksInferC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "asks_infer") := by
  obtain ⟨_, p⟩ := at_infer
  refine rmG_iff.mp (asks_infer_of hs (xa := fun _ => True) (fun σ a t t' e hr => ?_) (fun _ h => h) (by decide) p (rmG_iff.mpr h))
  show ConLecheX86.Prove.F7.HFD.regs σ.asked a t'
  unfold ConLecheX86.Prove.F7.HFD.regs; rw [e]; exact hr

theorem caseAt_of (K : EnvV → Nat → Bool → KnotH) (n : Nat) (h : (ConLecheX86.F2.Prove.F7.IotaB.iotaCaseAtK (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "iota_case_at")) :
    (ConLecheX86.F2.Prove.F7.IotaB.asksCaseAtK (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "asks_case_at") := by
  obtain ⟨_, p⟩ := at_caseAt
  refine rmG_iff.mp (asks_case_at_of hs (xa := fun _ => True) (fun σ a t t' e hr => ?_) (fun _ h => h) (by decide) p (rmG_iff.mpr h))
  obtain ⟨h1, h2⟩ := hr
  unfold ConLecheX86.Prove.F7.IotaB.CaseA.regs at h1
  refine ⟨?_, by rw [e]; exact h2⟩
  unfold ConLecheX86.Prove.F7.IotaB.CaseA.regs; rw [e]; exact h1

end ConLecheX86.F2.Compose.Supply.AsksSupply
