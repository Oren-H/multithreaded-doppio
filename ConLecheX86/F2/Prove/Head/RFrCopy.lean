import ConLecheX86.F2.Prove.Head.RFrBuilt

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

/-- The registers that the copy loop leaves. -/
structure SameC (q₀ q : MachineData) : Prop where
  rbx : q.regs.rbx = q₀.regs.rbx
  rbp : q.regs.rbp = q₀.regs.rbp
  rsp : q.regs.rsp = q₀.regs.rsp
  r12 : q.regs.r12 = q₀.regs.r12
  r14 : q.regs.r14 = q₀.regs.r14
  r15 : q.regs.r15 = q₀.regs.r15
  r8 : q.regs.r8 = q₀.regs.r8
  df : q.df = q₀.df

theorem SameC.refl (a : MachineData) : SameC a a := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SameC.trans {a b c : MachineData} (h1 : SameC a b) (h2 : SameC b c) : SameC a c :=
  ⟨h2.rbx.trans h1.rbx, h2.rbp.trans h1.rbp, h2.rsp.trans h1.rsp, h2.r12.trans h1.r12, h2.r14.trans h1.r14, h2.r15.trans h1.r15, h2.r8.trans h1.r8,
    h2.df.trans h1.df⟩

/-- The slot below an offset. -/
theorem IsSlot.offPred {b o : BitVec 64} {i : Nat} (h : o = BitVec.ofNat 64 (Area.off i)) (hi : 1 ≤ i) : IsSlot (b + (o - 4#64)) b (i - 1) :=
  ⟨by rw [← slotAt_pred hi, h]; simp only [slotAt]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)⟩
theorem IsSlot2.offPred {b o : BitVec 64} {i : Nat} (h : o = BitVec.ofNat 64 (Area.off i)) (hi : 1 ≤ i) : IsSlot2 (b + (o - 4#64) + 4096#64) b (i - 1) :=
  ⟨by rw [← slotAt_pred hi, h]; simp only [slotAt]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)⟩

theorem off_pred {i : Nat} (hi : 1 ≤ i) (o : BitVec 64) (h : o = BitVec.ofNat 64 (Area.off i)) : o - 4#64 = BitVec.ofNat 64 (Area.off (i - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by lia⟩
  subst h
  simp only [Area.off, Nat.add_sub_cancel]
  rw [show 128 + 4 * (j + 1) = (128 + 4 * j) + 4 by lia, ← BitVec.ofNat_add_ofNat]
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

variable [XHost]

set_option maxHeartbeats 3200000 in
theorem fr_l_runs {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {T : MachineState → Prop} {b : BitVec 64} {A : Area} {sb sbf n : Nat} (hac : AreaAcc b)
    (hA : A.Wf) (hsb : sb ≤ 1024) (hsbf : sbf ≤ 1024) (hn1 : n ≤ sb) (hn2 : n ≤ sbf) {F : SepProp} {q₀ : MachineData} (hbp : q₀.regs.rbp.toBitVec = b)
    (h8 : q₀.regs.r8.toBitVec = BitVec.ofNat 64 (Area.off (sbf - n)))
    (hgo : ∀ q', SameC q₀ q' → q'.regs.r13.toBitVec = slotAt b (sb - n) → ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "wm_run__fr_go") q'
      (SepProp.Satisfies (AreaC b (A.copyDown sb sbf n) ∗ F))) (r : Nat) :
    ∀ (k : Nat) (q : MachineData), k + r + 1 = n → SameC q₀ q → q.regs.r9.toBitVec = BitVec.ofNat 64 (Area.off (sbf - k)) → q.regs.r13.toBitVec = slotAt b (sb - k) →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "wm_run__fr_l") q (SepProp.Satisfies (AreaC b (A.copyDown sb sbf k) ∗ F)) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro k q hkr hs h9 h13
    refine exit_runs (fun m0 hm0 => ?_)
    have hwA : (A.copyDown sb sbf k).Wf := Area.wf_copyDown hA _ _ _
    have hbp' : q.regs.rbp.toBitVec = b := by rw [hs.rbp]; exact hbp
    have h8' : q.regs.r8.toBitVec = BitVec.ofNat 64 (Area.off (sbf - n)) := by rw [hs.r8]; exact h8
    have hac' := hac
    subst hbp'
    have hp1 : PtrAt q.regs.r13.toBitVec q.regs.rbp.toBitVec (sb - k) := ⟨h13⟩
    have hs1 := IsSlot.offPred (b := q.regs.rbp.toBitVec) h9 (by lia)
    have hs2 := IsSlot2.offPred (b := q.regs.rbp.toBitVec) h9 (by lia)
    have ha1 := slot_wr hac (by lia) (IsSlot.pred hp1 (by lia))
    have ha2 := slot2_wr hac (by lia) (IsSlot2.pred hp1 (by lia))
    have ha3 := RdOK.of_wr (slot_wr hac (by lia) hs1)
    have ha4 := RdOK.of_wr (slot2_wr hac (by lia) hs2)
    have h13' : q.regs.r13.toBitVec - 4#64 = slotAt q.regs.rbp.toBitVec (sb - (k + 1)) := by rw [h13, slotAt_pred (by lia)]; congr 1
    have h9' : q.regs.r9.toBitVec - 4#64 = BitVec.ofNat 64 (Area.off (sbf - (k + 1))) := by rw [off_pred (by lia) _ h9]; congr 1
    xgoto hk hm0
    xrun hk stops ["wm_run__fr_go", "wm_run__fr_l"]
    · rename_i hne
      have hr0 : r ≠ 0 := by
        rintro rfl
        rw [h9', h8', show k + 1 = n by lia] at hne
        simp at hne
      refine ExitS_mono (fun m hm => ?_) (ih (r - 1) (by lia) (k + 1) _ (by lia) (hs.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) h9' h13')
      rw [Area.copyDown_snoc, ← Area.copy_eq]
      rw [Area.h_val, Area.p_val] at hm
      exact hm
    · rename_i heq
      have hr0 : r = 0 := by
        rw [h9', h8'] at heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Area.off] at this
        lia
      subst hr0
      refine ExitS_mono (fun m hm => ?_) (hgo _ (hs.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (by rw [← hkr]; exact h13'))
      rw [← hkr, Area.copyDown_snoc, ← Area.copy_eq]
      rw [Area.h_val, Area.p_val] at hm
      exact hm

end ConLecheX86.F2.Prove.Head
