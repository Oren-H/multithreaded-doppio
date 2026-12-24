import ConLecheX86.F2.Prove.F7.StepHeadBFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Step
open_if_ns ConLecheX86.Prove

open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm
open ConLecheX86.F2.Prove.F7.Loop (UnfoldM stepUC uwlC HDL limW resUW costUW wpS_callKJ)

noncomputable section

section Regions

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (UW : UnfoldM)

set_option maxHeartbeats 4000000 in
theorem r_hbS (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW nu n)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA φc : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n y R ra t).Region
      ((stepUC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 y R ra t) (.hbS sl ua hintA hA φc) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hHA, hSA, hφ, hrep, hacc⟩ := hpre
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  simp only [CutMem, FrameS, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  have hwf := hrep.1.wf
  have hwf2 := hrep.1.wf2
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb
  have hspb := span_of_viewE hrep.1 hvb
  obtain ⟨⟨hwS, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hrB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact hwB
  have hb32 : y.a.b < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlb
  xrunH hk
  ·
    have h5 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 5#8) = false›
    have h5' : (BitVec.setWidth 8 (y.x.img.us.getD y.a.b 0#32) == 5#8) = false := by
      first | (rw [hbp] at h5; exact h5) | exact h5
    have hna : ∀ f x, vb ≠ .app f x := fun f x he => notApp_of_tag8 hrep.1.arena hlb h5' f x (by rw [hvb, he])
    xcut (.hbDone sl ua hintA hA φc y.a.b)
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hbp, head_self hwf hvb hna, hlb, hHA, hSA, hφ, hrep, hacc⟩
    · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals omega
  ·
    have h5 := ‹BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) = 5#8›
    have h5' : BitVec.setWidth 8 (y.x.img.us.getD y.a.b 0#32) = 5#8 := by
      first | (rw [hbp] at h5; exact h5) | exact h5
    xcut (.hb sl ua hintA hA φc y.a.b)
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hbp, rfl, hlb, hHA, hSA, hφ, hrep, hacc, isApp_of_tag8 hrep.1.arena hlb h5'⟩
    · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals omega

set_option maxHeartbeats 16000000 in
theorem r_hb (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW nu n)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA φc cur : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n y R ra t).Region
      ((stepUC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 y R ra t) (.hb sl ua hintA hA φc cur) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hax, happ, hlc, hHA, hSA, hφ, hrep, hacc, f, x, hvc⟩ := hpre
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  simp only [CutMem, FrameS, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  have hwf := hrep.1.wf
  have hwf2 := hrep.1.wf2
  have hspc := span_of_viewE hrep.1 hvc
  obtain ⟨⟨hwS, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hrB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact hwB
  have hfx : y.x.img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f := (fields_of_viewE hrep.1.arena hvc).1
  obtain ⟨hh, hflt, hlf⟩ := head_app hwf hvc
  have hflt' : @LT.lt Nat instLTNat f cur := hflt
  have hf32 : f < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlf
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  have hspf := span_of_viewE hrep.1 hvf
  have hf64 : (BitVec.ofNat 64 f).toNat = f := by simp only [BitVec.toNat_ofNat]; omega
  xstep 2
  refine hb_wpS_rax (v := BitVec.ofNat 64 f) ?_ ?_
  · exact hb_child hax hfx hf32
  xrunH hk
  ·
    have h5 := ‹BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) = 5#8›
    have h5' : BitVec.setWidth 8 (y.x.img.us.getD f 0#32) = 5#8 := by
      first | (rw [hf64] at h5; exact h5) | (rw [Nat.mod_eq_of_lt (by omega)] at h5; exact h5) | exact h5
    xcut (.hb sl ua hintA hA φc f)
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hf64, happ.trans hh, hlf, hHA, hSA, hφ, hrep, hacc, isApp_of_tag8 hrep.1.arena hlf h5'⟩
    · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals omega
  ·
    have h5 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 5#8) = false›
    have h5' : (BitVec.setWidth 8 (y.x.img.us.getD f 0#32) == 5#8) = false := by
      first | (rw [hf64] at h5; exact h5) | (rw [Nat.mod_eq_of_lt (by omega)] at h5; exact h5) | exact h5
    have hna : ∀ g z, vf ≠ .app g z := fun g z he => notApp_of_tag8 hrep.1.arena hlf h5' g z (by rw [hvf, he])
    xcut (.hbDone sl ua hintA hA φc f)
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hf64, (happ.trans hh).trans (head_self hwf hvf hna), hlf, hHA, hSA, hφ, hrep, hacc⟩
    · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals omega

end Regions

end

end ConLecheX86.F2.Prove.F7.Step
