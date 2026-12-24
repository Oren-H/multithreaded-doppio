import ConLecheX86.F2.Prove.Store.WordRd
import ConLecheX86.F2.Prove.F7.Lazy
import ConLecheX86.Hand.Prove.F7.LazyInCode
import ConLecheX86.F2.Prove.F7.StepHead2Base
import ConLecheX86.F2.Prove.F7.StepHeadBWalk
import ConLecheX86.F2.Prove.F7.StepHeadBDone
import ConLecheX86.F2.Prove.F7.StepHeadBFind
import ConLecheX86.F2.Prove.F7.StepUnf2
import ConLecheX86.F2.Prove.F7.StepDisp2
import ConLecheX86.Hand.Prove.F7.LazyRec

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Lazy
open_if_ns ConLecheX86.Prove
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm
open ConLecheX86.F2.Prove.F7.Loop
open ConLecheX86.F2.Prove.F7.Step hiding contS b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b16c b16n b17 b18 b19 b20 code Callees Cut cuts CutMem FrameS r_hbS r_hb r_hbDone r_disp r_unfA r_unfB r_same r_quick r_out

section RegionsW

variable [XHost] (K : EnvV → Nat → Bool → KnotH) (UW : ConLecheX86.F2.Prove.F7.Loop.UnfoldM)

set_option maxHeartbeats 4000000 in
theorem s_hbS_f (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW nu n) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (hintA : ReducibilityHint) (hA φc : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n xL R ra t).Region ((lazyLC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 xL R ra t)
      (.s y g w u (.hbS sl false hintA hA φc)) := by
  xenter hk
  obtain ⟨hctx, h13, ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hHA, hSA, hφ, hrep, hacc⟩, hz8⟩ := hpre
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  simp only [CutMemL, FrameL, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  have hwf := hrep.1.wf
  have hwf2 := hrep.1.wf2
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb
  have hspb := span_of_viewE hrep.1 hvb
  obtain ⟨⟨hwS, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hrB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact hwB
  have hb32 : y.a.b < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlb
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := list8 hlen
  have hz8' : ConLecheX86.F2.Prove.F7.Arm.HeadZ y.σ y.a.b v1 := hz8
  xrunH hk
  ·
    have hnz : (v1 == 0#64) = false := by
      first | assumption | (rename_i hj; simpa [BitVec.and_self] using hj)
    obtain ⟨h8, hfb8, hr8, hlh8⟩ : ConLecheX86.F2.Prove.F7.Arm.HeadR y.σ y.a.b v1 := by
      rcases hz8' with h | h
      · rw [h] at hnz; exact absurd hnz (by decide)
      · exact h
    have h832 : @LT.lt Nat instLTNat h8 (2 ^ 32) := hlh8.lt32 hwf
    xcut (.s y g w u (.hbDone [v0, v1, v2, v3, v4, v5, v6, v7] false hintA hA φc h8))
    · exact ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hr8, hfb8, hlh8, hHA, hSA, hφ, hrep, hacc⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals (first | omega | (simp only [sMeas]; omega))
  ·
    have h5 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 5#8) = false›
    have h5' : (BitVec.setWidth 8 (y.x.img.us.getD y.a.b 0#32) == 5#8) = false := by
      first | (rw [hbp] at h5; exact h5) | exact h5
    have hna : ∀ f x, vb ≠ .app f x := fun f x he => notApp_of_tag8 hrep.1.arena hlb h5' f x (by rw [hvb, he])
    xcut (.s y g w u (.hbDone [v0, v1, v2, v3, v4, v5, v6, v7] false hintA hA φc y.a.b))
    · exact ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hbp, head_self hwf hvb hna, hlb, hHA, hSA, hφ, hrep, hacc⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals (first | omega | (simp only [sMeas]; omega))
  ·
    have h5 := ‹BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) = 5#8›
    have h5' : BitVec.setWidth 8 (y.x.img.us.getD y.a.b 0#32) = 5#8 := by
      first | (rw [hbp] at h5; exact h5) | exact h5
    xcut (.s y g w u (.hb [v0, v1, v2, v3, v4, v5, v6, v7] false hintA hA φc y.a.b))
    · exact ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hbp, rfl, hlb, hHA, hSA, hφ, hrep, hacc, isApp_of_tag8 hrep.1.arena hlb h5'⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals (first | omega | (simp only [sMeas]; omega))

set_option maxHeartbeats 4000000 in
theorem s_hbS_t (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW nu n) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (hintA : ReducibilityHint) (hA φc : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n xL R ra t).Region ((lazyLC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 xL R ra t)
      (.s y g w u (.hbS sl true hintA hA φc)) := by
  xenter hk
  obtain ⟨hctx, h13, ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hHA, hSA, hφ, hrep, hacc⟩, hz8⟩ := hpre
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  simp only [CutMemL, FrameL, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  have hwf := hrep.1.wf
  have hwf2 := hrep.1.wf2
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb
  have hspb := span_of_viewE hrep.1 hvb
  obtain ⟨⟨hwS, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hrB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact hwB
  have hb32 : y.a.b < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlb
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := list8 hlen
  have hz8' : ConLecheX86.F2.Prove.F7.Arm.HeadZ y.σ y.a.b v1 := hz8
  xrunH hk
  ·
    have hnz : (v1 == 0#64) = false := by
      first | assumption | (rename_i hj; simpa [BitVec.and_self] using hj)
    obtain ⟨h8, hfb8, hr8, hlh8⟩ : ConLecheX86.F2.Prove.F7.Arm.HeadR y.σ y.a.b v1 := by
      rcases hz8' with h | h
      · rw [h] at hnz; exact absurd hnz (by decide)
      · exact h
    have h832 : @LT.lt Nat instLTNat h8 (2 ^ 32) := hlh8.lt32 hwf
    xcut (.s y g w u (.hbDone [v0, v1, v2, v3, v4, v5, v6, v7] true hintA hA φc h8))
    · exact ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hr8, hfb8, hlh8, hHA, hSA, hφ, hrep, hacc⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals (first | omega | (simp only [sMeas]; omega))
  ·
    have h5 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 5#8) = false›
    have h5' : (BitVec.setWidth 8 (y.x.img.us.getD y.a.b 0#32) == 5#8) = false := by
      first | (rw [hbp] at h5; exact h5) | exact h5
    have hna : ∀ f x, vb ≠ .app f x := fun f x he => notApp_of_tag8 hrep.1.arena hlb h5' f x (by rw [hvb, he])
    xcut (.s y g w u (.hbDone [v0, v1, v2, v3, v4, v5, v6, v7] true hintA hA φc y.a.b))
    · exact ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hbp, head_self hwf hvb hna, hlb, hHA, hSA, hφ, hrep, hacc⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals (first | omega | (simp only [sMeas]; omega))
  ·
    have h5 := ‹BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) = 5#8›
    have h5' : BitVec.setWidth 8 (y.x.img.us.getD y.a.b 0#32) = 5#8 := by
      first | (rw [hbp] at h5; exact h5) | exact h5
    xcut (.s y g w u (.hb [v0, v1, v2, v3, v4, v5, v6, v7] true hintA hA φc y.a.b))
    · exact ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hbp, rfl, hlb, hHA, hSA, hφ, hrep, hacc, isApp_of_tag8 hrep.1.arena hlb h5'⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals (first | omega | (simp only [sMeas]; omega))

theorem s_hbS (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW nu n) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA φc : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n xL R ra t).Region ((lazyLC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 xL R ra t)
      (.s y g w u (.hbS sl ua hintA hA φc)) := by
  cases ua
  · exact s_hbS_f K UW W hk hnu hc xL R ra t y g w u sl hintA hA φc
  · exact s_hbS_t K UW W hk hnu hc xL R ra t y g w u sl hintA hA φc

end RegionsW

section RegionsW

variable [XHost] (K : EnvV → Nat → Bool → KnotH) (UW : ConLecheX86.F2.Prove.F7.Loop.UnfoldM)

set_option maxHeartbeats 16000000 in
theorem s_hb_f (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW nu n) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (hintA : ReducibilityHint) (hA φc cur : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n xL R ra t).Region ((lazyLC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 xL R ra t)
      (.s y g w u (.hb sl false hintA hA φc cur)) := by
  xenter hk
  obtain ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hax, happ, hlc, hHA, hSA, hφ, hrep, hacc, f, x, hvc⟩ := hpre
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  simp only [CutMemL, FrameL, KCells, StoreCells2] at hmem ⊢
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
    xcut (.s y g w u (.hb sl false hintA hA φc f))
    · exact ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hf64, happ.trans hh, hlf, hHA, hSA, hφ, hrep, hacc, isApp_of_tag8 hrep.1.arena hlf h5'⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals (first | omega | (simp only [sMeas]; omega))
  ·
    have h5 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 5#8) = false›
    have h5' : (BitVec.setWidth 8 (y.x.img.us.getD f 0#32) == 5#8) = false := by
      first | (rw [hf64] at h5; exact h5) | (rw [Nat.mod_eq_of_lt (by omega)] at h5; exact h5) | exact h5
    have hna : ∀ g z, vf ≠ .app g z := fun g z he => notApp_of_tag8 hrep.1.arena hlf h5' g z (by rw [hvf, he])
    xcut (.s y g w u (.hbDone sl false hintA hA φc f))
    · exact ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hf64, (happ.trans hh).trans (head_self hwf hvf hna), hlf, hHA, hSA, hφ, hrep, hacc⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals (first | omega | (simp only [sMeas]; omega))

set_option maxHeartbeats 16000000 in
theorem s_hb_t (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW nu n) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (hintA : ReducibilityHint) (hA φc cur : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n xL R ra t).Region ((lazyLC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 xL R ra t)
      (.s y g w u (.hb sl true hintA hA φc cur)) := by
  xenter hk
  obtain ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hax, happ, hlc, hHA, hSA, hφ, hrep, hacc, f, x, hvc⟩ := hpre
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  simp only [CutMemL, FrameL, KCells, StoreCells2] at hmem ⊢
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
    xcut (.s y g w u (.hb sl true hintA hA φc f))
    · exact ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hf64, happ.trans hh, hlf, hHA, hSA, hφ, hrep, hacc, isApp_of_tag8 hrep.1.arena hlf h5'⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals (first | omega | (simp only [sMeas]; omega))
  ·
    have h5 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 5#8) = false›
    have h5' : (BitVec.setWidth 8 (y.x.img.us.getD f 0#32) == 5#8) = false := by
      first | (rw [hf64] at h5; exact h5) | (rw [Nat.mod_eq_of_lt (by omega)] at h5; exact h5) | exact h5
    have hna : ∀ g z, vf ≠ .app g z := fun g z he => notApp_of_tag8 hrep.1.arena hlf h5' g z (by rw [hvf, he])
    xcut (.s y g w u (.hbDone sl true hintA hA φc f))
    · exact ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hf64, (happ.trans hh).trans (head_self hwf hvf hna), hlf, hHA, hSA, hφ, hrep, hacc⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals (first | omega | (simp only [sMeas]; omega))

theorem s_hb (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW nu n) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA φc cur : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n xL R ra t).Region ((lazyLC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 xL R ra t)
      (.s y g w u (.hb sl ua hintA hA φc cur)) := by
  cases ua
  · exact s_hb_f K UW W hk hnu hc xL R ra t y g w u sl hintA hA φc cur
  · exact s_hb_t K UW W hk hnu hc xL R ra t y g w u sl hintA hA φc cur

end RegionsW

section RegionsW

variable [XHost] (K : EnvV → Nat → Bool → KnotH) (UW : ConLecheX86.F2.Prove.F7.Loop.UnfoldM)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 16000000 in
theorem s_hbDone_f (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW nu n) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (hintA : ReducibilityHint) (hA φc cur : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n xL R ra t).Region ((lazyLC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 xL R ra t)
      (.s y g w u (.hbDone sl false hintA hA φc cur)) := by
  xenter hk
  obtain ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hax, hhd, hlc, hHA, hSA, hφ, hrep, hacc⟩ := hpre
  have hsl : cStackSlack = 331776 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  simp only [CutMemL, FrameL, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  have hwf := hrep.1.wf
  have hwf2 := hrep.1.wf2
  obtain ⟨vc, hvc⟩ := Option.isSome_iff_exists.mp hlc
  obtain ⟨-, -, -, hcend, hc32⟩ := live_facts2 hrep.1 hvc
  have hspc := span_of_viewE hrep.1 hvc
  obtain ⟨⟨hwS, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hrB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact hwB
  have hWr : WrOK s.regs.r14.toBitVec 4096 := by rw [h14, hS]; exact hwS
  have htc := ConLecheX86.F2.Prove.F7.QuickDefeq.tag32 hrep.1.arena hvc
  have hax' : s.regs.rax.toBitVec = BitVec.ofNat 64 cur := hb_bv hax
  have hcl : cur < y.x.img.us.length := by omega
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := list8 hlen
  have hSA' := slots_keep (sl' := [v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) rfl rfl rfl hSA
  have hwB' : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact hwB
  bv_hiddenK (xstep 2)
  have aT : RdOK (s.regs.r15.toBitVec + s.regs.rax.toBitVec * 4#64) 1 := ConLecheX86.F2.Prove.Store.FixRun.rd_unit0 (n := 1) hwB' (by omega)
  refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.FixRun.rd_tagU (a := s.regs.r15.toBitVec) (idx := s.regs.rax.toBitVec) (us := y.x.img.us) (by xent) (by omega)) (fun rdT => ?_)
  bv_hiddenK (xstep 2)
  all_goals bv_pruneK
  ·
    have h4 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 4#8) = false›
    rw [hax] at h4
    have hnc : tagOf (.e vc) ≠ 4 := tag8_ne hrep.1.arena hvc h4
    have hHB := head_nonconst (fe := y.fe) hhd hvc (hb_nonconst_of_tag hnc)
    xcut (.s y g w u (.disp ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) false hintA hA false .opaque cur φc))
    · exact ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, rfl, hbx, hbp,
        hHA, hSA', ⟨hhd, hlc, hHB.1, hHB.2, by decide⟩, slotsL_false _ hax', hφ, hrep, hacc⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    · first | omega | (simp only [sMeas]; omega)
  ·
    have h4 := ‹BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) = 4#8›
    rw [hax] at h4
    replace h4 := tag8_eq hrep.1.arena hvc (by decide : 4 < 32) h4
    obtain ⟨nm, us, rfl⟩ := hb_const_of_tag h4
    obtain ⟨⟨vn, hvn⟩, ⟨L, hL⟩, hnm32, hus32, hpk⟩ := hb_viewE_const2 hrep.1 hvc
    obtain ⟨hnmu, husu⟩ := hb_pack_units hpk hnm32 hus32
    have husu' : y.x.img.us.getD (cur + 3) 0#32 = BitVec.ofNat 32 us := husu
    obtain ⟨hLw, hLsp, hL4⟩ := hb_viewLs_len2 hrep.1 hL
    have hc8 : cur + 8 ≤ y.x.img.us.length := by rw [hb_units_const] at hcend; exact hcend
    have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 112) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
    have her : ConLecheX86.F2.Prove.Env.EnvRep y.σ.store y.fe y.x.img y.x.env := hrep.2.2.1.1
    have hrdi : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = nm := by
      rw [hax, hnmu, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have hnw := ConLecheX86.F2.Prove.Env.name_word_lt_nat hrep.1 hvn
    have hdi4 : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat + 4 <
        y.x.img.us.length := by rw [hrdi]; omega
    have h14s : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
    have hSt : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hWr
    have hrdEb : RdOK (s.regs.r14.toBitVec + 1248#64) 8 := by
      refine RdOK.within hSt ?_
      rw [X86WP.bv_add_sub_cancel_left]
      simp only [BitVec.toNat_ofNat]; omega
    rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
    simp only [Env.EnvCells]
    rw [← h14s]
    have hslot := hax'
    have hfl := hpk
    have hφc := hφ
    have hlsw := ha_viewLs_len2 hrep.1 hL
    have hlw4 := ha_viewLs_len_lt2 hrep.1 hL
    have hus3 : us + 3 < y.x.img.us.length := by have := hlsw.2.1; have := hlsw.2.2; omega
    have hLs : y.σ.store.lsLen? us = some L.length := by simp [Store.lsLen?, hL]
    obtain ⟨hlw, hlw2, hlw3⟩ := hlsw
    clear rdT
    xnorm
    have a2 : RdOK (s.regs.r15.toBitVec + s.regs.rax.toBitVec * 4#64 + 8#64) 4 :=
      ConLecheX86.F2.Prove.Store.FixRun.rd_unit (n := 4) (c := 8) hwB' (by omega) (by decide)
    have a4 : RdOK (s.regs.r15.toBitVec + (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)) * 4#64 + 16#64) 4 :=
      ConLecheX86.F2.Prove.Store.FixRun.rd_unit (n := 4) (c := 16) hwB' (by omega) (by decide)
    refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_u32 (a := s.regs.r15.toBitVec) (idx := s.regs.rax.toBitVec) (us := y.x.img.us) (c := 8)
      (j := s.regs.rax.toBitVec.toNat + 2) (by xent) rfl rfl (by omega)) (fun rd2 => ?_)
    refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_u32 (a := s.regs.r15.toBitVec) (idx := (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32))) (us := y.x.img.us) (c := 16)
      (j := (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat + 4) (by xent) rfl rfl hdi4) (fun rd4 => ?_)
    bv_hiddenK (xstep 5)
    all_goals bv_pruneK
    ·
      xcut (.s y g w u (.efB ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) false hintA hA φc cur nm us default))
      · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, rfl, hbx, hbp, hrdi, hslot, hhd, hlc, hvc, hHA, hSA', hφ, hrep, hacc⟩⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h14s]
        xsep hm
      all_goals (first | omega | (simp only [sMeas]; omega))
    ·
      rename_i hnz
      rw [hrdi] at hnz
      obtain ⟨c, hfv, hok⟩ := ConLecheX86.Hand.Prove.Env.FindInline.found her hvn rfl hnz
      have hrw : (BitVec.setWidth 64 (y.x.img.us.getD
          ((BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat + 4) 0#32)).toNat =
          (y.x.img.us.getD (nm + 4) 0#32).toNat := by
        rw [hrdi, BitVec.toNat_setWidth]; have := (y.x.img.us.getD (nm + 4) 0#32).isLt; omega
      generalize BitVec.setWidth 64 (y.x.img.us.getD
          ((BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat + 4) 0#32) = rW at hrw ⊢
      have ho32 := (y.x.img.us.getD (nm + 4) 0#32).isLt
      generalize (y.x.img.us.getD (nm + 4) 0#32).toNat = o at hok hrw ho32
      have hwE : RdOK y.x.env.eb (8 * y.x.env.ews.length) := RdOK.of_wr hacc.2.2.1.1
      have hle : o + 6 ≤ y.x.env.ews.length := Nat.le_trans hok.1 her.et_le
      clear rd2 rd4
      have hoW : (y.x.env.eb + rW * 8#64 - y.x.env.eb).toNat = 8 * o := by
        rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_mul, hrw]; simp only [BitVec.toNat_ofNat]; omega
      have aW : RdOK (y.x.env.eb + rW * 8#64) 2 := hwE.within (by rw [hoW]; omega)
      refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_lo (w := .W16) (a := y.x.env.eb) (ws := y.x.env.ews) (i := o) (by xent) hoW (by omega)) (fun rdW => ?_)
      bv_hiddenK (xstep 6)
      ·
        rename_i hk2
        rw [byte8] at hk2
        have hk2' : fld (y.x.env.ews.getD o 0#64) 0 8 ≠ 2 := fun h => by rw [h] at hk2; exact absurd hk2 (by decide)
        have hnd := ha_kind_ndefn hok.2.2.2.2 hk2'
        obtain ⟨hu, hh⟩ := head_nodefn (fe := y.fe) (σ := y.σ) hhd hvc
          (by intro cv val h hh; rw [hfv] at hh; exact hnd cv val h (Option.some.inj hh))
        xcut (.s y g w u (.disp ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) false hintA hA false .opaque cur φc))
        · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, rfl, hbx, hbp, hHA, hSA', ⟨hhd, hlc, hu, hh, by decide⟩, slotsL_false _ hslot, hφ, hrep, hacc⟩⟩
        · simp only [CutMemL, FrameL, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          simp only [Env.EnvCells]
          rw [← h14s]
          xsep hm
        all_goals (first | omega | (simp only [sMeas]; omega))
      ·
        rename_i hk2
        rw [byte8] at hk2
        have hk2' : fld (y.x.env.ews.getD o 0#64) 0 8 = 2 := (ha_ofNat8_inj (ha_fld_lt _ 0 8) (by decide)).mp hk2
        obtain ⟨cv, val, hint, p, rfl, hD⟩ := rec_defn hok her.et_le hk2'
        have hu' := (head_defn (fe := y.fe) (σ := y.σ) hhd hvc hfv hLs).1
        have hh := (head_defn (fe := y.fe) (σ := y.σ) hhd hvc hfv hLs).2
        try rw [ConLecheX86.F2.Prove.F7.Step.idx8 hrw ho32]
        generalize hL3 : (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 6 (X86WP.Heap.putW (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).getD 6 0#64) 0 .W32
            (BitVec.setWidth 32 (BitVec.setWidth 16 (y.x.env.ews.getD o 0#64))))).set 7 rW = sl3
        obtain ⟨hl3, hg3, hg4, hgk⟩ := two_sets (l := ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec)) (i := 6) (j := 7)
          (a := X86WP.Heap.putW (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).getD 6 0#64) 0 .W32 (BitVec.setWidth 32 (BitVec.setWidth 16 (y.x.env.ews.getD o 0#64)))) (b := rW)
          rfl (by decide) (by decide) (by decide)
        rw [hL3] at hl3 hg3 hg4 hgk
        have hS0 : sl3.getD 1 0#64 = BitVec.ofNat 64 cur := (hgk 1 (by decide) (by decide)).trans hslot
        have hS3 : BitVec.setWidth 32 (sl3.getD (3 + 3 * 1) 0#64) = BitVec.ofNat 32 (2 + 256 * hcode hint) := by
          rw [show 3 + 3 * 1 = 6 from rfl, hg3]; exact (put32 _ _).trans (kh32 hk2' hD.code)
        have hS4 : hcode hint = 2 → PlaceAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x.env (sl3.getD (4 + 3 * 1) 0#64) (hht hint) := by
          intro hc2
          rw [show 4 + 3 * 1 = 7 from rfl, hg4]
          exact ⟨y.x.env, HEq.rfl, place_of_env rfl hle (hD.height hc2) (show rW = BitVec.ofNat 64 o by rw [← hrw, BitVec.ofNat_toNat, BitVec.setWidth_eq])⟩
        have hS5 : ValOf (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe y.σ y.x.env (sl3.getD (4 + 3 * 1) 0#64) hint cur := by
          refine ⟨_, _, _, _, hvc, hfv, ?_⟩
          rw [show 4 + 3 * 1 = 7 from rfl, hg4]
          exact ⟨y.x.env, HEq.rfl, rec_of_env rfl hle (defn_val hok) (show rW = BitVec.ofNat 64 o by rw [← hrw, BitVec.ofNat_toNat, BitVec.setWidth_eq])⟩
        have hSA3 := slots_keep (hgk 0 (by decide) (by decide)) (hgk 3 (by decide) (by decide)) (hgk 4 (by decide) (by decide)) hSA'
        clear hL3
        have hp32 := hD.list_lt
        have hp64 : (BitVec.ofNat 64 p).toNat = p := by simp only [BitVec.toNat_ofNat]; omega
        have hpl := hD.list_in
        have hlps32 := hD.count_lt
        refine ha_wpS_rcx (v := BitVec.ofNat 64 p) ?_ ?_
        · exact (ha_hi32_read (j := o + 1) (by rw [hrw]) rfl).trans (congrArg (BitVec.ofNat 64) hD.list)
        xstep 1
        refine ha_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
        · exact (ha_lo32_read (j := p) (by first | omega |
            (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega))).trans (by rw [hD.count])
        refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
          (hb_unit_read (a := s.regs.r15.toBitVec) (idx := s.regs.rax.toBitVec) (by xent) (by rw [hax]; omega))
          (hb_unit_acc hax hrB (by omega) (by omega)))) WrM.reg32 ?_
        refine ha_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
        · exact ha_unit_hi hax hfl hnm32 hus32
        have hus64 : (BitVec.ofNat 64 us).toNat = us := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hus32 (by decide))
        refine wpS_cmp RdM.reg64 (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
          (hb_count_read (a := s.regs.r15.toBitVec) (idx := BitVec.ofNat 64 us) hus64 (by xent) hus3)
          (hb_count_acc hus64 hrB hus3 hus32))) ?_
        xrunH hk
        ·
          rename_i hcmp
          have hne : cv.lps.length ≠ L.length := by
            first
            | exact ha_cmp_ne (by first | (simp only [hus64]) | omega | (rw [hus64]) |
                (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
            | exact ha_cmp_ne' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
                (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (false, y.σ) := by
            rw [hu', show (L.length == cv.lps.length) = false from beq_eq_false_iff_ne.mpr (Ne.symm hne)]
          xcut (.s y g w u (.disp sl3 false hintA hA false hint cur φc))
          · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hl3, hbx, hbp, hHA, hSA3, ⟨hhd, hlc, hu, hh, hD.bound⟩, slotsL_false _ hS0, hφ, hrep, hacc⟩⟩
          · simp only [CutMemL, FrameL, KCells, StoreCells2]
            rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
            simp only [Env.EnvCells]
            rw [← h14s]
            xsep hm
          all_goals (first | omega | (simp only [sMeas]; omega))
        ·
          rename_i hcmp
          have heq : cv.lps.length = L.length := by
            first
            | exact ha_cmp_eq (by first | (simp only [hus64]) | omega | (rw [hus64]) |
                (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
            | exact ha_cmp_eq' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
                (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (true, y.σ) := by
            rw [hu', heq, beq_self_eq_true]
          xcut (.s y g w u (.disp sl3 false hintA hA true hint cur φc))
          · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hl3, hbx, hbp, hHA, hSA3, ⟨hhd, hlc, hu, hh, hD.bound⟩, slotsL_true _ hS0 hS3 hS4 hS5, hφ, hrep, hacc⟩⟩
          · simp only [CutMemL, FrameL, KCells, StoreCells2]
            rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
            simp only [Env.EnvCells]
            rw [← h14s]
            xsep hm
          all_goals (first | omega | (simp only [sMeas]; omega))

set_option maxRecDepth 2000 in
set_option maxHeartbeats 16000000 in
theorem s_hbDone_t (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW nu n) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (hintA : ReducibilityHint) (hA φc cur : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n xL R ra t).Region ((lazyLC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 xL R ra t)
      (.s y g w u (.hbDone sl true hintA hA φc cur)) := by
  xenter hk
  obtain ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hax, hhd, hlc, hHA, hSA, hφ, hrep, hacc⟩ := hpre
  have hsl : cStackSlack = 331776 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  simp only [CutMemL, FrameL, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  have hwf := hrep.1.wf
  have hwf2 := hrep.1.wf2
  obtain ⟨vc, hvc⟩ := Option.isSome_iff_exists.mp hlc
  obtain ⟨-, -, -, hcend, hc32⟩ := live_facts2 hrep.1 hvc
  have hspc := span_of_viewE hrep.1 hvc
  obtain ⟨⟨hwS, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hrB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact hwB
  have hWr : WrOK s.regs.r14.toBitVec 4096 := by rw [h14, hS]; exact hwS
  have htc := ConLecheX86.F2.Prove.F7.QuickDefeq.tag32 hrep.1.arena hvc
  have hax' : s.regs.rax.toBitVec = BitVec.ofNat 64 cur := hb_bv hax
  have hcl : cur < y.x.img.us.length := by omega
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := list8 hlen
  have hSA' := slots_keep (sl' := [v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) rfl rfl rfl hSA
  have hwB' : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact hwB
  bv_hiddenK (xstep 2)
  have aT : RdOK (s.regs.r15.toBitVec + s.regs.rax.toBitVec * 4#64) 1 := ConLecheX86.F2.Prove.Store.FixRun.rd_unit0 (n := 1) hwB' (by omega)
  refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.FixRun.rd_tagU (a := s.regs.r15.toBitVec) (idx := s.regs.rax.toBitVec) (us := y.x.img.us) (by xent) (by omega)) (fun rdT => ?_)
  bv_hiddenK (xstep 2)
  all_goals bv_pruneK
  ·
    have h4 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 4#8) = false›
    rw [hax] at h4
    have hnc : tagOf (.e vc) ≠ 4 := tag8_ne hrep.1.arena hvc h4
    have hHB := head_nonconst (fe := y.fe) hhd hvc (hb_nonconst_of_tag hnc)
    xcut (.s y g w u (.disp ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) true hintA hA false .opaque cur φc))
    · exact ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, rfl, hbx, hbp,
        hHA, hSA', ⟨hhd, hlc, hHB.1, hHB.2, by decide⟩, slotsL_false _ hax', hφ, hrep, hacc⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    · first | omega | (simp only [sMeas]; omega)
  ·
    have h4 := ‹BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) = 4#8›
    rw [hax] at h4
    replace h4 := tag8_eq hrep.1.arena hvc (by decide : 4 < 32) h4
    obtain ⟨nm, us, rfl⟩ := hb_const_of_tag h4
    obtain ⟨⟨vn, hvn⟩, ⟨L, hL⟩, hnm32, hus32, hpk⟩ := hb_viewE_const2 hrep.1 hvc
    obtain ⟨hnmu, husu⟩ := hb_pack_units hpk hnm32 hus32
    have husu' : y.x.img.us.getD (cur + 3) 0#32 = BitVec.ofNat 32 us := husu
    obtain ⟨hLw, hLsp, hL4⟩ := hb_viewLs_len2 hrep.1 hL
    have hc8 : cur + 8 ≤ y.x.img.us.length := by rw [hb_units_const] at hcend; exact hcend
    have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 112) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
    have her : ConLecheX86.F2.Prove.Env.EnvRep y.σ.store y.fe y.x.img y.x.env := hrep.2.2.1.1
    have hrdi : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = nm := by
      rw [hax, hnmu, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have hnw := ConLecheX86.F2.Prove.Env.name_word_lt_nat hrep.1 hvn
    have hdi4 : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat + 4 <
        y.x.img.us.length := by rw [hrdi]; omega
    have h14s : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
    have hSt : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hWr
    have hrdEb : RdOK (s.regs.r14.toBitVec + 1248#64) 8 := by
      refine RdOK.within hSt ?_
      rw [X86WP.bv_add_sub_cancel_left]
      simp only [BitVec.toNat_ofNat]; omega
    rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
    simp only [Env.EnvCells]
    rw [← h14s]
    have hslot := hax'
    have hfl := hpk
    have hφc := hφ
    have hlsw := ha_viewLs_len2 hrep.1 hL
    have hlw4 := ha_viewLs_len_lt2 hrep.1 hL
    have hus3 : us + 3 < y.x.img.us.length := by have := hlsw.2.1; have := hlsw.2.2; omega
    have hLs : y.σ.store.lsLen? us = some L.length := by simp [Store.lsLen?, hL]
    obtain ⟨hlw, hlw2, hlw3⟩ := hlsw
    clear rdT
    xnorm
    have a2 : RdOK (s.regs.r15.toBitVec + s.regs.rax.toBitVec * 4#64 + 8#64) 4 :=
      ConLecheX86.F2.Prove.Store.FixRun.rd_unit (n := 4) (c := 8) hwB' (by omega) (by decide)
    have a4 : RdOK (s.regs.r15.toBitVec + (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)) * 4#64 + 16#64) 4 :=
      ConLecheX86.F2.Prove.Store.FixRun.rd_unit (n := 4) (c := 16) hwB' (by omega) (by decide)
    refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_u32 (a := s.regs.r15.toBitVec) (idx := s.regs.rax.toBitVec) (us := y.x.img.us) (c := 8)
      (j := s.regs.rax.toBitVec.toNat + 2) (by xent) rfl rfl (by omega)) (fun rd2 => ?_)
    refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_u32 (a := s.regs.r15.toBitVec) (idx := (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32))) (us := y.x.img.us) (c := 16)
      (j := (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat + 4) (by xent) rfl rfl hdi4) (fun rd4 => ?_)
    bv_hiddenK (xstep 5)
    all_goals bv_pruneK
    ·
      xcut (.s y g w u (.efB ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) true hintA hA φc cur nm us default))
      · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, rfl, hbx, hbp, hrdi, hslot, hhd, hlc, hvc, hHA, hSA', hφ, hrep, hacc⟩⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h14s]
        xsep hm
      all_goals (first | omega | (simp only [sMeas]; omega))
    ·
      rename_i hnz
      rw [hrdi] at hnz
      obtain ⟨c, hfv, hok⟩ := ConLecheX86.Hand.Prove.Env.FindInline.found her hvn rfl hnz
      have hrw : (BitVec.setWidth 64 (y.x.img.us.getD
          ((BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat + 4) 0#32)).toNat =
          (y.x.img.us.getD (nm + 4) 0#32).toNat := by
        rw [hrdi, BitVec.toNat_setWidth]; have := (y.x.img.us.getD (nm + 4) 0#32).isLt; omega
      generalize BitVec.setWidth 64 (y.x.img.us.getD
          ((BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat + 4) 0#32) = rW at hrw ⊢
      have ho32 := (y.x.img.us.getD (nm + 4) 0#32).isLt
      generalize (y.x.img.us.getD (nm + 4) 0#32).toNat = o at hok hrw ho32
      have hwE : RdOK y.x.env.eb (8 * y.x.env.ews.length) := RdOK.of_wr hacc.2.2.1.1
      have hle : o + 6 ≤ y.x.env.ews.length := Nat.le_trans hok.1 her.et_le
      clear rd2 rd4
      have hoW : (y.x.env.eb + rW * 8#64 - y.x.env.eb).toNat = 8 * o := by
        rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_mul, hrw]; simp only [BitVec.toNat_ofNat]; omega
      have aW : RdOK (y.x.env.eb + rW * 8#64) 2 := hwE.within (by rw [hoW]; omega)
      refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_lo (w := .W16) (a := y.x.env.eb) (ws := y.x.env.ews) (i := o) (by xent) hoW (by omega)) (fun rdW => ?_)
      bv_hiddenK (xstep 6)
      ·
        rename_i hk2
        rw [byte8] at hk2
        have hk2' : fld (y.x.env.ews.getD o 0#64) 0 8 ≠ 2 := fun h => by rw [h] at hk2; exact absurd hk2 (by decide)
        have hnd := ha_kind_ndefn hok.2.2.2.2 hk2'
        obtain ⟨hu, hh⟩ := head_nodefn (fe := y.fe) (σ := y.σ) hhd hvc
          (by intro cv val h hh; rw [hfv] at hh; exact hnd cv val h (Option.some.inj hh))
        xcut (.s y g w u (.disp ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) true hintA hA false .opaque cur φc))
        · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, rfl, hbx, hbp, hHA, hSA', ⟨hhd, hlc, hu, hh, by decide⟩, slotsL_false _ hslot, hφ, hrep, hacc⟩⟩
        · simp only [CutMemL, FrameL, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          simp only [Env.EnvCells]
          rw [← h14s]
          xsep hm
        all_goals (first | omega | (simp only [sMeas]; omega))
      ·
        rename_i hk2
        rw [byte8] at hk2
        have hk2' : fld (y.x.env.ews.getD o 0#64) 0 8 = 2 := (ha_ofNat8_inj (ha_fld_lt _ 0 8) (by decide)).mp hk2
        obtain ⟨cv, val, hint, p, rfl, hD⟩ := rec_defn hok her.et_le hk2'
        have hu' := (head_defn (fe := y.fe) (σ := y.σ) hhd hvc hfv hLs).1
        have hh := (head_defn (fe := y.fe) (σ := y.σ) hhd hvc hfv hLs).2
        try rw [ConLecheX86.F2.Prove.F7.Step.idx8 hrw ho32]
        generalize hL3 : (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).set 6 (X86WP.Heap.putW (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).getD 6 0#64) 0 .W32
            (BitVec.setWidth 32 (BitVec.setWidth 16 (y.x.env.ews.getD o 0#64))))).set 7 rW = sl3
        obtain ⟨hl3, hg3, hg4, hgk⟩ := two_sets (l := ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec)) (i := 6) (j := 7)
          (a := X86WP.Heap.putW (([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec).getD 6 0#64) 0 .W32 (BitVec.setWidth 32 (BitVec.setWidth 16 (y.x.env.ews.getD o 0#64)))) (b := rW)
          rfl (by decide) (by decide) (by decide)
        rw [hL3] at hl3 hg3 hg4 hgk
        have hS0 : sl3.getD 1 0#64 = BitVec.ofNat 64 cur := (hgk 1 (by decide) (by decide)).trans hslot
        have hS3 : BitVec.setWidth 32 (sl3.getD (3 + 3 * 1) 0#64) = BitVec.ofNat 32 (2 + 256 * hcode hint) := by
          rw [show 3 + 3 * 1 = 6 from rfl, hg3]; exact (put32 _ _).trans (kh32 hk2' hD.code)
        have hS4 : hcode hint = 2 → PlaceAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x.env (sl3.getD (4 + 3 * 1) 0#64) (hht hint) := by
          intro hc2
          rw [show 4 + 3 * 1 = 7 from rfl, hg4]
          exact ⟨y.x.env, HEq.rfl, place_of_env rfl hle (hD.height hc2) (show rW = BitVec.ofNat 64 o by rw [← hrw, BitVec.ofNat_toNat, BitVec.setWidth_eq])⟩
        have hS5 : ValOf (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe y.σ y.x.env (sl3.getD (4 + 3 * 1) 0#64) hint cur := by
          refine ⟨_, _, _, _, hvc, hfv, ?_⟩
          rw [show 4 + 3 * 1 = 7 from rfl, hg4]
          exact ⟨y.x.env, HEq.rfl, rec_of_env rfl hle (defn_val hok) (show rW = BitVec.ofNat 64 o by rw [← hrw, BitVec.ofNat_toNat, BitVec.setWidth_eq])⟩
        have hSA3 := slots_keep (hgk 0 (by decide) (by decide)) (hgk 3 (by decide) (by decide)) (hgk 4 (by decide) (by decide)) hSA'
        clear hL3
        have hp32 := hD.list_lt
        have hp64 : (BitVec.ofNat 64 p).toNat = p := by simp only [BitVec.toNat_ofNat]; omega
        have hpl := hD.list_in
        have hlps32 := hD.count_lt
        refine ha_wpS_rcx (v := BitVec.ofNat 64 p) ?_ ?_
        · exact (ha_hi32_read (j := o + 1) (by rw [hrw]) rfl).trans (congrArg (BitVec.ofNat 64) hD.list)
        xstep 1
        refine ha_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
        · exact (ha_lo32_read (j := p) (by first | omega |
            (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega))).trans (by rw [hD.count])
        refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
          (hb_unit_read (a := s.regs.r15.toBitVec) (idx := s.regs.rax.toBitVec) (by xent) (by rw [hax]; omega))
          (hb_unit_acc hax hrB (by omega) (by omega)))) WrM.reg32 ?_
        refine ha_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
        · exact ha_unit_hi hax hfl hnm32 hus32
        have hus64 : (BitVec.ofNat 64 us).toNat = us := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hus32 (by decide))
        refine wpS_cmp RdM.reg64 (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
          (hb_count_read (a := s.regs.r15.toBitVec) (idx := BitVec.ofNat 64 us) hus64 (by xent) hus3)
          (hb_count_acc hus64 hrB hus3 hus32))) ?_
        xrunH hk
        ·
          rename_i hcmp
          have hne : cv.lps.length ≠ L.length := by
            first
            | exact ha_cmp_ne (by first | (simp only [hus64]) | omega | (rw [hus64]) |
                (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
            | exact ha_cmp_ne' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
                (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (false, y.σ) := by
            rw [hu', show (L.length == cv.lps.length) = false from beq_eq_false_iff_ne.mpr (Ne.symm hne)]
          xcut (.s y g w u (.disp sl3 true hintA hA false hint cur φc))
          · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hl3, hbx, hbp, hHA, hSA3, ⟨hhd, hlc, hu, hh, hD.bound⟩, slotsL_false _ hS0, hφ, hrep, hacc⟩⟩
          · simp only [CutMemL, FrameL, KCells, StoreCells2]
            rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
            simp only [Env.EnvCells]
            rw [← h14s]
            xsep hm
          all_goals (first | omega | (simp only [sMeas]; omega))
        ·
          rename_i hcmp
          have heq : cv.lps.length = L.length := by
            first
            | exact ha_cmp_eq (by first | (simp only [hus64]) | omega | (rw [hus64]) |
                (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
            | exact ha_cmp_eq' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
                (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (true, y.σ) := by
            rw [hu', heq, beq_self_eq_true]
          xcut (.s y g w u (.disp sl3 true hintA hA true hint cur φc))
          · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hl3, hbx, hbp, hHA, hSA3, ⟨hhd, hlc, hu, hh, hD.bound⟩, slotsL_true _ hS0 hS3 hS4 hS5, hφ, hrep, hacc⟩⟩
          · simp only [CutMemL, FrameL, KCells, StoreCells2]
            rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
            simp only [Env.EnvCells]
            rw [← h14s]
            xsep hm
          all_goals (first | omega | (simp only [sMeas]; omega))

theorem s_hbDone (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW nu n) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA φc cur : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n xL R ra t).Region ((lazyLC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 xL R ra t)
      (.s y g w u (.hbDone sl ua hintA hA φc cur)) := by
  cases ua
  · exact s_hbDone_f K UW W hk hnu hc xL R ra t y g w u sl hintA hA φc cur
  · exact s_hbDone_t K UW W hk hnu hc xL R ra t y g w u sl hintA hA φc cur

end RegionsW

end ConLecheX86.F2.Prove.F7.Lazy
