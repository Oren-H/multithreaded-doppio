import ConLecheX86.F2.Prove.F7.Lazy
import ConLecheX86.Hand.Prove.F7.LazyInCode
import ConLecheX86.F2.Prove.F7.StepHead2
import ConLecheX86.F2.Prove.F7.StepHeadB2
import ConLecheX86.F2.Prove.F7.StepUnf2
import ConLecheX86.F2.Prove.F7.StepDisp2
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
open ConLecheX86.F2.Prove.F7.Step hiding b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b16c b16n b17 b18 b19 b20 code code_eq_text Callees Cut cuts CutMem FrameS r_entry r_ha r_haDone r_hbS r_hb r_hbDone r_disp r_unfA r_unfB r_same r_quick r_out

section HelpL

variable [XHost]

omit [XHost] in
theorem hbL_slotsC {v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64} {ua : Bool} {hintA : ReducibilityHint} {hA : Nat}
    (hs : SlotsOfL [v0, v1, v2, v3, v4, v5, v6, v7] 0 ua hintA hA) {r a6 a7 : BitVec 64} {u : Bool}
    {hint : ReducibilityHint} {hd : Nat} (h1 : r = BitVec.ofNat 64 hd)
    (h6 : u = true → a6 = BitVec.ofNat 64 (hrank hint))
    (h7 : u = true → hrank hint = 1 → a7 = BitVec.ofNat 64 (hht hint)) :
    SlotsOfL [v0, r, v2, v3, v4, v5, a6, a7] 0 ua hintA hA ∧
      SlotsOfL [v0, r, v2, v3, v4, v5, a6, a7] 1 u hint hd :=
  ⟨hs, h1, h6, h7⟩

omit [XHost] in
theorem hbL_slots_set5W {sl : List (BitVec 64)} {ua : Bool} {hintA : ReducibilityHint} {hA : Nat}
    {hint : ReducibilityHint} {hd : Nat} (hlen : sl.length = 8)
    (h0 : SlotsOfL sl 0 ua hintA hA) (h1 : SlotsOfL sl 1 false hint hd)
    (h6 : sl.getD 6 0#64 = BitVec.ofNat 64 (hrank hint))
    (h7 : hrank hint = 1 → sl.getD 7 0#64 = BitVec.ofNat 64 (hht hint)) :
    sl.length = 8 ∧ SlotsOfL sl 0 ua hintA hA ∧ SlotsOfL sl 1 true hint hd :=
  ⟨hlen, h0, h1.1, fun _ => h6, fun _ => h7⟩

end HelpL

section RegionsW

variable [XHost] (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 4000000 in
theorem s_hbS_f (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nu n) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (hintA : ReducibilityHint) (hA φc : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n xL R ra t).Region ((lazyC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 xL R ra t)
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
  have hrB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact RdOK.of_wr hwB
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
    all_goals omega
  ·
    have h5 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 5#8) = false›
    have h5' : (BitVec.setWidth 8 (y.x.img.us.getD y.a.b 0#32) == 5#8) = false := by
      first | (rw [hbp] at h5; exact h5) | exact h5
    have hna : ∀ f x, vb ≠ .app f x := fun f x he => notApp_of_tag8 hrep.1.arena hlb h5' f x (by rw [hvb, he])
    xcut (.s y g w u (.hbDone [v0, v1, v2, v3, v4, v5, v6, v7] false hintA hA φc y.a.b))
    · exact ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hbp, head_self hwf hvb hna, hlb, hHA, hSA, hφ, hrep, hacc⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals omega
  ·
    have h5 := ‹BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) = 5#8›
    have h5' : BitVec.setWidth 8 (y.x.img.us.getD y.a.b 0#32) = 5#8 := by
      first | (rw [hbp] at h5; exact h5) | exact h5
    xcut (.s y g w u (.hb [v0, v1, v2, v3, v4, v5, v6, v7] false hintA hA φc y.a.b))
    · exact ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hbp, rfl, hlb, hHA, hSA, hφ, hrep, hacc, isApp_of_tag8 hrep.1.arena hlb h5'⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals omega

set_option maxHeartbeats 4000000 in
theorem s_hbS_t (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nu n) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (hintA : ReducibilityHint) (hA φc : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n xL R ra t).Region ((lazyC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 xL R ra t)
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
  have hrB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact RdOK.of_wr hwB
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
    all_goals omega
  ·
    have h5 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 5#8) = false›
    have h5' : (BitVec.setWidth 8 (y.x.img.us.getD y.a.b 0#32) == 5#8) = false := by
      first | (rw [hbp] at h5; exact h5) | exact h5
    have hna : ∀ f x, vb ≠ .app f x := fun f x he => notApp_of_tag8 hrep.1.arena hlb h5' f x (by rw [hvb, he])
    xcut (.s y g w u (.hbDone [v0, v1, v2, v3, v4, v5, v6, v7] true hintA hA φc y.a.b))
    · exact ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hbp, head_self hwf hvb hna, hlb, hHA, hSA, hφ, hrep, hacc⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals omega
  ·
    have h5 := ‹BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) = 5#8›
    have h5' : BitVec.setWidth 8 (y.x.img.us.getD y.a.b 0#32) = 5#8 := by
      first | (rw [hbp] at h5; exact h5) | exact h5
    xcut (.s y g w u (.hb [v0, v1, v2, v3, v4, v5, v6, v7] true hintA hA φc y.a.b))
    · exact ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hbp, rfl, hlb, hHA, hSA, hφ, hrep, hacc, isApp_of_tag8 hrep.1.arena hlb h5'⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals omega

theorem s_hbS (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nu n) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA φc : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n xL R ra t).Region ((lazyC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 xL R ra t)
      (.s y g w u (.hbS sl ua hintA hA φc)) := by
  cases ua
  · exact s_hbS_f K W hk hnu hc xL R ra t y g w u sl hintA hA φc
  · exact s_hbS_t K W hk hnu hc xL R ra t y g w u sl hintA hA φc

end RegionsW

section RegionsW

variable [XHost] (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 16000000 in
theorem s_hb_f (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nu n) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (hintA : ReducibilityHint) (hA φc cur : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n xL R ra t).Region ((lazyC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 xL R ra t)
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
  have hrB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact RdOK.of_wr hwB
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
    all_goals omega
  ·
    have h5 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 5#8) = false›
    have h5' : (BitVec.setWidth 8 (y.x.img.us.getD f 0#32) == 5#8) = false := by
      first | (rw [hf64] at h5; exact h5) | (rw [Nat.mod_eq_of_lt (by omega)] at h5; exact h5) | exact h5
    have hna : ∀ g z, vf ≠ .app g z := fun g z he => notApp_of_tag8 hrep.1.arena hlf h5' g z (by rw [hvf, he])
    xcut (.s y g w u (.hbDone sl false hintA hA φc f))
    · exact ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hf64, (happ.trans hh).trans (head_self hwf hvf hna), hlf, hHA, hSA, hφ, hrep, hacc⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals omega

set_option maxHeartbeats 16000000 in
theorem s_hb_t (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nu n) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (hintA : ReducibilityHint) (hA φc cur : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n xL R ra t).Region ((lazyC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 xL R ra t)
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
  have hrB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact RdOK.of_wr hwB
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
    all_goals omega
  ·
    have h5 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 5#8) = false›
    have h5' : (BitVec.setWidth 8 (y.x.img.us.getD f 0#32) == 5#8) = false := by
      first | (rw [hf64] at h5; exact h5) | (rw [Nat.mod_eq_of_lt (by omega)] at h5; exact h5) | exact h5
    have hna : ∀ g z, vf ≠ .app g z := fun g z he => notApp_of_tag8 hrep.1.arena hlf h5' g z (by rw [hvf, he])
    xcut (.s y g w u (.hbDone sl true hintA hA φc f))
    · exact ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hf64, (happ.trans hh).trans (head_self hwf hvf hna), hlf, hHA, hSA, hφ, hrep, hacc⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals omega

theorem s_hb (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nu n) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA φc cur : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n xL R ra t).Region ((lazyC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 xL R ra t)
      (.s y g w u (.hb sl ua hintA hA φc cur)) := by
  cases ua
  · exact s_hb_f K W hk hnu hc xL R ra t y g w u sl hintA hA φc cur
  · exact s_hb_t K W hk hnu hc xL R ra t y g w u sl hintA hA φc cur

end RegionsW

section RegionsW

variable [XHost] (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 16000000 in
theorem s_hbDone_f (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nu n) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (hintA : ReducibilityHint) (hA φc cur : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n xL R ra t).Region ((lazyC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 xL R ra t)
      (.s y g w u (.hbDone sl false hintA hA φc cur)) := by
  xenter hk
  obtain ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hax, hhd, hlc, hHA, hSA, hφ, hrep, hacc⟩ := hpre
  have hsl : cStackSlack = 1048576 := rfl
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
  have hrB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact RdOK.of_wr hwB
  have hWr : WrOK s.regs.r14.toBitVec 4096 := by rw [h14, hS]; exact hwS
  have htc := ConLecheX86.F2.Prove.F7.QuickDefeq.tag32 hrep.1.arena hvc
  have hax' : s.regs.rax.toBitVec = BitVec.ofNat 64 cur := hb_bv hax
  have hcl : cur < y.x.img.us.length := by omega
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := list8 hlen
  xrunH hk
  ·
    have h4 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 4#8) = false›
    rw [hax] at h4
    have hnc : tagOf (.e vc) ≠ 4 := tag8_ne hrep.1.arena hvc h4
    have hHB := head_nonconst (fe := y.fe) hhd hvc (hb_nonconst_of_tag hnc)
    obtain ⟨hs0, hs1⟩ : SlotsOfL ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) 0 false hintA hA ∧ SlotsOfL ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) 1 false .opaque cur :=
      hbL_slotsC (r := s.regs.rax.toBitVec) (a6 := v6) (a7 := v7) (u := false) hSA hax' (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    xcut (.s y g w u (.disp ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) false hintA hA false .opaque cur φc))
    · exact ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, rfl, hbx, hbp,
        hHA, hs0, ⟨hhd, hlc, hHB.1, hHB.2, by decide⟩, hs1, hφ, hrep, hacc⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    · omega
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
    xrunH hk
    ·
      rename_i hnz
      rw [hrdi] at hnz
      obtain ⟨c, hfind, hcr⟩ := ConLecheX86.Hand.Prove.Env.FindInline.crecAt her hvn rfl hnz
      obtain ⟨hs0, hs1⟩ : SlotsOfL ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) 0 false hintA hA ∧ SlotsOfL ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) 1 false .opaque cur :=
        hbL_slotsC (r := s.regs.rax.toBitVec) (a6 := v6) (a7 := v7) (u := false) hSA hax' (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      xcut (.s y g w u (.efB ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) false hintA hA φc cur nm us c))
      · refine ⟨hctx, h13, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
            hlb⟩, rfl, hbx, hbp, hax', hhd, hlc, hvc, hHA, hs0, hfind, ?_, hφ, hrep, hacc⟩
        refine FoundAt.of ?_
        first | exact hcr | (simp only [hrdi]; exact hcr)
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [← hsp, ← h15s]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h14s]
        xsep hm
      all_goals omega
    ·
      refine wpS_callEnvFind W (F := ?Fr) (by xtgt) hc.stepc.find y y.x y.σ φc emp nm ?hmem ?h14 ?h15 ?hrdi ⟨vn, hvn⟩ hrep
        ?hφ hacc ?harea ?hlo8 ?hal ?hdf ?hret ?hend
      case hmem =>
        simp only [KAt, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h15s, ← h14s]; xent
      case h14 => show s.regs.r14.toBitVec = y.S; rw [h14]; exact hS
      case h15 => exact h15s
      case hrdi => exact hrdi
      case hφ => unfold fuelTop at hφt; omega
      case harea => exact harea'
      case hlo8 => show y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
      case hdf => exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (any_absorb (any_absorb hm'))))
      case hret =>
        intro s2 φ' hφ' hfa _ _ _ _
        simp only [afterCall] at hfa ⊢
        have hφ'' : φ' ≤ y.φ := Nat.le_trans hφ' hφ
        cases hfind : y.fe.findV y.σ.store nm with
        | none =>
          simp only [FindAns, hfind] at hfa
          have hHB := head_nodefn (fe := y.fe) hhd hvc (by intro cv val h he; rw [hfind] at he; cases he)
          obtain ⟨hs0, hs1⟩ : SlotsOfL ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) 0 false hintA hA ∧ SlotsOfL ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) 1 false .opaque cur :=
            hbL_slotsC (r := s.regs.rax.toBitVec) (a6 := v6) (a7 := v7) (u := false) hSA hax' (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
          refine hb_set_rax_rdx hfa.1 hfa.2 ?_
          simp only [KAt, KCells, StoreCells2]
          rw [← h15s]
          xrunH hk
          xcut (.s y g w u (.disp ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) false hintA hA false .opaque cur φ'))
          · exact ⟨hctx, h13, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
              hlb⟩, rfl, hbx, hbp, hHA, hs0, ⟨hhd, hlc, hHB.1, hHB.2, by decide⟩, hs1, hφ'', hrep, hacc⟩
          · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
          · omega
        | some c =>
          simp only [FindAns, hfind] at hfa
          have hne0 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero her hfa
          obtain ⟨hs0, hs1⟩ : SlotsOfL ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) 0 false hintA hA ∧ SlotsOfL ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) 1 false .opaque cur :=
            hbL_slotsC (r := s.regs.rax.toBitVec) (a6 := v6) (a7 := v7) (u := false) hSA hax' (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
          simp only [KAt, KCells, StoreCells2]
          rw [← h15s]
          xrunH hk
          all_goals try (rename_i h0; exact absurd h0 hne0)
          xcut (.s y g w u (.efB ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) false hintA hA φ' cur nm us c))
          · exact ⟨hctx, h13, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
                hlb⟩, rfl, hbx, hbp, hax', hhd, hlc, hvc, hHA, hs0, hfind, FoundAt.of hfa, hφ'', hrep, hacc⟩
          · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
          all_goals omega

set_option maxHeartbeats 16000000 in
theorem s_hbDone_t (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nu n) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (hintA : ReducibilityHint) (hA φc cur : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n xL R ra t).Region ((lazyC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 xL R ra t)
      (.s y g w u (.hbDone sl true hintA hA φc cur)) := by
  xenter hk
  obtain ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hax, hhd, hlc, hHA, hSA, hφ, hrep, hacc⟩ := hpre
  have hsl : cStackSlack = 1048576 := rfl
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
  have hrB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact RdOK.of_wr hwB
  have hWr : WrOK s.regs.r14.toBitVec 4096 := by rw [h14, hS]; exact hwS
  have htc := ConLecheX86.F2.Prove.F7.QuickDefeq.tag32 hrep.1.arena hvc
  have hax' : s.regs.rax.toBitVec = BitVec.ofNat 64 cur := hb_bv hax
  have hcl : cur < y.x.img.us.length := by omega
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := list8 hlen
  xrunH hk
  ·
    have h4 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 4#8) = false›
    rw [hax] at h4
    have hnc : tagOf (.e vc) ≠ 4 := tag8_ne hrep.1.arena hvc h4
    have hHB := head_nonconst (fe := y.fe) hhd hvc (hb_nonconst_of_tag hnc)
    obtain ⟨hs0, hs1⟩ : SlotsOfL ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) 0 true hintA hA ∧ SlotsOfL ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) 1 false .opaque cur :=
      hbL_slotsC (r := s.regs.rax.toBitVec) (a6 := v6) (a7 := v7) (u := false) hSA hax' (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    xcut (.s y g w u (.disp ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) true hintA hA false .opaque cur φc))
    · exact ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, rfl, hbx, hbp,
        hHA, hs0, ⟨hhd, hlc, hHB.1, hHB.2, by decide⟩, hs1, hφ, hrep, hacc⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    · omega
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
    xrunH hk
    ·
      rename_i hnz
      rw [hrdi] at hnz
      obtain ⟨c, hfind, hcr⟩ := ConLecheX86.Hand.Prove.Env.FindInline.crecAt her hvn rfl hnz
      obtain ⟨hs0, hs1⟩ : SlotsOfL ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) 0 true hintA hA ∧ SlotsOfL ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) 1 false .opaque cur :=
        hbL_slotsC (r := s.regs.rax.toBitVec) (a6 := v6) (a7 := v7) (u := false) hSA hax' (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      xcut (.s y g w u (.efB ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) true hintA hA φc cur nm us c))
      · refine ⟨hctx, h13, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
            hlb⟩, rfl, hbx, hbp, hax', hhd, hlc, hvc, hHA, hs0, hfind, ?_, hφ, hrep, hacc⟩
        refine FoundAt.of ?_
        first | exact hcr | (simp only [hrdi]; exact hcr)
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [← hsp, ← h15s]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h14s]
        xsep hm
      all_goals omega
    ·
      refine wpS_callEnvFind W (F := ?Fr) (by xtgt) hc.stepc.find y y.x y.σ φc emp nm ?hmem ?h14 ?h15 ?hrdi ⟨vn, hvn⟩ hrep
        ?hφ hacc ?harea ?hlo8 ?hal ?hdf ?hret ?hend
      case hmem =>
        simp only [KAt, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h15s, ← h14s]; xent
      case h14 => show s.regs.r14.toBitVec = y.S; rw [h14]; exact hS
      case h15 => exact h15s
      case hrdi => exact hrdi
      case hφ => unfold fuelTop at hφt; omega
      case harea => exact harea'
      case hlo8 => show y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
      case hdf => exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (any_absorb (any_absorb hm'))))
      case hret =>
        intro s2 φ' hφ' hfa _ _ _ _
        simp only [afterCall] at hfa ⊢
        have hφ'' : φ' ≤ y.φ := Nat.le_trans hφ' hφ
        cases hfind : y.fe.findV y.σ.store nm with
        | none =>
          simp only [FindAns, hfind] at hfa
          have hHB := head_nodefn (fe := y.fe) hhd hvc (by intro cv val h he; rw [hfind] at he; cases he)
          obtain ⟨hs0, hs1⟩ : SlotsOfL ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) 0 true hintA hA ∧ SlotsOfL ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) 1 false .opaque cur :=
            hbL_slotsC (r := s.regs.rax.toBitVec) (a6 := v6) (a7 := v7) (u := false) hSA hax' (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
          refine hb_set_rax_rdx hfa.1 hfa.2 ?_
          simp only [KAt, KCells, StoreCells2]
          rw [← h15s]
          xrunH hk
          xcut (.s y g w u (.disp ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) true hintA hA false .opaque cur φ'))
          · exact ⟨hctx, h13, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
              hlb⟩, rfl, hbx, hbp, hHA, hs0, ⟨hhd, hlc, hHB.1, hHB.2, by decide⟩, hs1, hφ'', hrep, hacc⟩
          · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
          · omega
        | some c =>
          simp only [FindAns, hfind] at hfa
          have hne0 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero her hfa
          obtain ⟨hs0, hs1⟩ : SlotsOfL ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) 0 true hintA hA ∧ SlotsOfL ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) 1 false .opaque cur :=
            hbL_slotsC (r := s.regs.rax.toBitVec) (a6 := v6) (a7 := v7) (u := false) hSA hax' (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
          simp only [KAt, KCells, StoreCells2]
          rw [← h15s]
          xrunH hk
          all_goals try (rename_i h0; exact absurd h0 hne0)
          xcut (.s y g w u (.efB ([v0, v1, v2, v3, v4, v5, v6, v7].set 1 s.regs.rax.toBitVec) true hintA hA φ' cur nm us c))
          · exact ⟨hctx, h13, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
                hlb⟩, rfl, hbx, hbp, hax', hhd, hlc, hvc, hHA, hs0, hfind, FoundAt.of hfa, hφ'', hrep, hacc⟩
          · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
          all_goals omega

theorem s_hbDone (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nu n) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA φc cur : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n xL R ra t).Region ((lazyC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 xL R ra t)
      (.s y g w u (.hbDone sl ua hintA hA φc cur)) := by
  cases ua
  · exact s_hbDone_f K W hk hnu hc xL R ra t y g w u sl hintA hA φc cur
  · exact s_hbDone_t K W hk hnu hc xL R ra t y g w u sl hintA hA φc cur

end RegionsW

section RegionsW

variable [XHost] (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 16000000 in
theorem s_efB_f (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nu n) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (hintA : ReducibilityHint) (hA φc cur nm us : Nat) (c : CInfoH) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n xL R ra t).Region ((lazyC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 xL R ra t)
      (.s y g w u (.efB sl false hintA hA φc cur nm us c)) := by
  xenter hk
  obtain ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hg1, hhd, hlc, hvc, hHA, hSA, hfind, hfd, hφc, hrep, hacc⟩ := hpre
  have hcr := FoundAt.get hfd
  have hsl : cStackSlack = 1048576 := rfl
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
  obtain ⟨-, -, -, hcend, hc32⟩ := live_facts2 hrep.1 hvc
  have hspc := span_of_viewE hrep.1 hvc
  have hcur1 : 1 ≤ cur := hspc.1
  have hcur32 : cur < 2 ^ 32 := hspc.2.2.2
  have hcur64 : (BitVec.ofNat 64 cur).toNat = cur := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨⟨hwS, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hrB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact RdOK.of_wr hwB
  have hWr : WrOK s.regs.r14.toBitVec 4096 := by rw [h14, hS]; exact hwS
  have htc := ConLecheX86.F2.Prove.F7.QuickDefeq.tag32 hrep.1.arena hvc
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := list8 hlen
  have hax' : v1 = BitVec.ofNat 64 cur := hg1
  have hax : v1.toNat = cur := by rw [hax']; exact hcur64
  have hcl : cur < y.x.img.us.length := by omega
  obtain ⟨⟨vn, hvn⟩, ⟨L, hL⟩, hnm32, hus32, hpk⟩ := hb_viewE_const2 hrep.1 hvc
  obtain ⟨hnmu, husu⟩ := hb_pack_units hpk hnm32 hus32
  have husu' : y.x.img.us.getD (cur + 3) 0#32 = BitVec.ofNat 32 us := husu
  obtain ⟨hLw, hLsp, hL4⟩ := hb_viewLs_len2 hrep.1 hL
  have hc8 : cur + 8 ≤ y.x.img.us.length := by rw [hb_units_const] at hcend; exact hcend
  have hus64 : (BitVec.ofNat 64 us).toNat = us := hb_ofNat_lt hus32
  have hL64 : L.length < 2 ^ 64 := Nat.lt_trans (hb_viewLs_len_lt2 hrep.1 hL) (by decide)
  have hlsl : y.σ.store.lsLen? us = some L.length := by
    show (y.σ.store.viewLs? us).map List.length = some L.length
    rw [hL]; rfl
  have hus3 : us + 3 < y.x.img.us.length := by omega
  have hrsi : BitVec.setWidth 64 (y.x.img.us.getD (v1.toNat + 3) 0#32) = BitVec.ofNat 64 us := by
    rw [hax, husu']; exact hb_zext_unit rfl hus32
  obtain ⟨base, ws, lim, o, ob, Rest, hrax, hob, hrdx, hcrec, hlim, hbw, hrd, hsplit⟩ :=
    hb_crec_split y.S hrep.2.2.1.1 hacc.2.2.1 hcr
  have hne := F2.Prove.Env.CRecAt.rax_ne_zero hrep.2.2.1.1 hcr
  rw [hrax] at hne
  refine hb_set_rax_rdx hrax hrdx ?_
  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
  rw [hsplit]
  have hol : o + 6 ≤ lim := hcrec.1
  have hob8 : (ob * 8#64).toNat / 8 = o := by simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hob1 : ob.toNat + 1 = o + 1 := by rw [hob]
  have hpl := hcrec.2.2.1
  obtain ⟨pp, hpp⟩ : ∃ pp, ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32 = pp := ⟨_, rfl⟩
  have hpw : pp < ws.length := by
    have h' : ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32 +
        ConLecheX86.Prove.Env.listWords c.cv.lps.length ≤ lim := hpl.1
    simp only [ConLecheX86.Prove.Env.listWords] at h'; omega
  have hp64 : (BitVec.ofNat 64 pp).toNat = pp := by simp only [BitVec.toNat_ofNat]; omega
  have hix_p : (BitVec.ofNat 64 pp * 8#64).toNat / 8 = pp := by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hob3 : (ob * 8#64 + 24#64).toNat / 8 = o + 3 := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hcur3 : v1.toNat + 3 < y.x.img.us.length := by omega
  have hlsb : (BitVec.ofNat 64 us).toNat + 8 / 4 + 1 < y.x.img.us.length := by rw [hus64]; omega
  have hlsb' : (BitVec.ofNat 64 us).toNat + 2 + 1 < y.x.img.us.length := by rw [hus64]; omega
  xrunH hk
  ·
    rename_i hk2
    rw [hob8, byte8] at hk2
    have hnd : ∀ cv val h, c ≠ .defnInfo cv val h := by
      intro cv val h he; subst he
      have h2 : ConLecheX86.Prove.Store.fld (ws.getD o 0#64) 0 8 = 2 := hcrec.2.2.2.2.1
      rw [h2] at hk2; exact absurd hk2 (by decide)
    have hHB := head_nodefn (fe := y.fe) hhd hvc
      (fun cv val h he => hnd cv val h (Option.some.inj (hfind.symm.trans he)))
    obtain ⟨hs0, hs1⟩ : SlotsOfL [v0, v1, v2, v3, v4, v5, v6, v7] 0 false hintA hA ∧ SlotsOfL [v0, v1, v2, v3, v4, v5, v6, v7] 1 false .opaque cur :=
      hbL_slotsC (r := v1) (a6 := v6) (a7 := v7) (u := false) hSA hax' (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    xcut (.s y g w u (.disp [v0, v1, v2, v3, v4, v5, v6, v7] false hintA hA false .opaque cur φc))
    · exact ⟨hctx, h13, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
        hlb⟩, rfl, hbx, hbp, hHA, hs0, ⟨hhd, hlc, hHB.1, hHB.2, by decide⟩, hs1, hφc, hrep, hacc⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env =
            ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl, hsplit, ← hsp, ← h15s]
      xsep hm
    · omega
  ·
    rename_i hk2 _ _ hb1 hb2
    rw [hob8, byte8] at hk2
    rw [hob8, hb_byte1] at hb1 hb2
    have hb1' := hb_byte_ne hb1
    have hb2' := hb_byte_ne hb2
    have hk2' := hb_byte_eq8 (hb_fld8 _ 0) (by decide) hk2
    obtain ⟨cv, val, hint, rfl⟩ := hb_kind_defn hcrec hk2'
    have hH := hb_hint hcrec.2.2.2.2.2.2
    have hpl' : ConLecheX86.Prove.Env.ListAt ws lim pp cv.lps := by rw [← hpp]; exact hpl
    obtain ⟨hcnt, hlps32⟩ := hb_count hpl'
    have hlps64 : cv.lps.length < 2 ^ 64 := by omega
    obtain rfl := hH.2.2 hb1' hb2'
    have hHB := head_defn (fe := y.fe) hhd hvc hfind hlsl
    generalize hL3 : [v0, v1, v2, v3, v4, v5, v6, v7].set 6 0#64 = sl3
    obtain ⟨hl3, hs0, hs1, hR3, hH3⟩ : sl3.length = 8 ∧ SlotsOfL sl3 0 false hintA hA ∧ SlotsOfL sl3 1 false .opaque cur ∧
        sl3.getD 6 0#64 = BitVec.ofNat 64 (hrank .opaque) ∧
        (hrank ReducibilityHint.opaque = 1 → sl3.getD 7 0#64 = BitVec.ofNat 64 (hht .opaque)) := by
      rw [← hL3]
      have h2 := hbL_slotsC (r := v1) (a6 := 0#64) (a7 := v7) (u := false) (hint := .opaque) hSA
        hax' (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      exact ⟨rfl, h2.1, h2.2, rfl, fun h => absurd h (by decide)⟩
    clear hL3
    refine hb_wpS_rcx (v := BitVec.ofNat 64 pp) ?_ ?_
    · rw [hb_hi32, hob, hpp]
    xstep 1
    refine hb_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
    · rw [hix_p]; exact hcnt
    xstep 1
    refine hb_wpS_rsi (v := v1) ?_ ?_
    · exact hs1.1.trans hax'.symm
    xstep 1
    refine hb_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
    · exact hrsi
    xrunH hk
    ·
      rename_i hcmp
      have hne : cv.lps.length ≠ L.length := by
        first
        | exact hb_cmpu_ne (by first | rw [hus64] | omega) hLw hcmp
        | exact hb_cmpu_ne' (by first | rw [hus64] | omega) hLw hcmp
      have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (false, y.σ) := by
        rw [hHB.1, show (L.length == cv.lps.length) = false from beq_eq_false_iff_ne.mpr (Ne.symm hne)]
      xcut (.s y g w u (.disp sl3 false hintA hA false (ReducibilityHint.opaque) cur φc))
      · exact ⟨hctx, h13, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, (by first | exact hl3 | exact hlen), hbx, hbp, hHA, hs0, ⟨hhd, hlc, hu, hHB.2, by decide⟩, hs1,
          hφc, hrep, hacc⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env =
            ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl, hsplit, ← hsp, ← h15s]
        xsep hm
      all_goals omega
    ·
      rename_i hcmp
      have heq : cv.lps.length = L.length := by
        first
        | exact hb_cmpu_eq (by first | rw [hus64] | omega) hLw hlps64 hL64 hcmp
        | exact hb_cmpu_eq' (by first | rw [hus64] | omega) hLw hlps64 hL64 hcmp
      have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (true, y.σ) := by
        rw [hHB.1, heq, beq_self_eq_true]
      obtain ⟨hl5, hs0', hs1'⟩ := hbL_slots_set5W hl3 hs0 hs1 hR3 hH3
      xcut (.s y g w u (.disp sl3 false hintA hA true (ReducibilityHint.opaque) cur φc))
      · exact ⟨hctx, h13, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, (by first | exact hl5 | exact hl3 | exact hlen), hbx, hbp, hHA, hs0', ⟨hhd, hlc, hu, hHB.2,
          by decide⟩, hs1', hφc, hrep, hacc⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env =
            ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl, hsplit, ← hsp, ← h15s]
        xsep hm
      all_goals omega
  ·
    rename_i hk2 _ _ hb1 hb2
    rw [hob8, byte8] at hk2
    rw [hob8, hb_byte1] at hb1 hb2
    have hb2' := hb_byte_eq (hb_fld8 _ 8) (by decide) hb2
    have hk2' := hb_byte_eq8 (hb_fld8 _ 0) (by decide) hk2
    obtain ⟨cv, val, hint, rfl⟩ := hb_kind_defn hcrec hk2'
    have hH := hb_hint hcrec.2.2.2.2.2.2
    have hpl' : ConLecheX86.Prove.Env.ListAt ws lim pp cv.lps := by rw [← hpp]; exact hpl
    obtain ⟨hcnt, hlps32⟩ := hb_count hpl'
    have hlps64 : cv.lps.length < 2 ^ 64 := by omega
    obtain rfl := hH.2.1 hb2'
    have hHB := head_defn (fe := y.fe) hhd hvc hfind hlsl
    generalize hL3 : ([v0, v1, v2, v3, v4, v5, v6, v7].set 6 1#64).set 7
        (ws.getD ((ob * 8#64 + 24#64).toNat / 8) 0#64) = sl3
    obtain ⟨hl3, hs0, hs1, hR3, hH3⟩ : sl3.length = 8 ∧ SlotsOfL sl3 0 false hintA hA ∧
        SlotsOfL sl3 1 false (ReducibilityHint.regular (ws.getD (o + 3) 0).toNat) cur ∧
        sl3.getD 6 0#64 = BitVec.ofNat 64 (hrank (ReducibilityHint.regular (ws.getD (o + 3) 0).toNat)) ∧
        (hrank (ReducibilityHint.regular (ws.getD (o + 3) 0).toNat) = 1 →
          sl3.getD 7 0#64 = BitVec.ofNat 64 (hht (ReducibilityHint.regular (ws.getD (o + 3) 0).toNat))) := by
      rw [← hL3]
      have h2 := hbL_slotsC (r := v1) (a6 := 1#64)
        (a7 := ws.getD ((ob * 8#64 + 24#64).toNat / 8) 0#64) (u := false)
        (hint := ReducibilityHint.regular (ws.getD (o + 3) 0).toNat) hSA hax' (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      exact ⟨rfl, h2.1, h2.2, rfl, fun _ => by rw [hob3]; exact hb_bv rfl⟩
    clear hL3
    refine hb_wpS_rcx (v := BitVec.ofNat 64 pp) ?_ ?_
    · rw [hb_hi32, hob, hpp]
    xstep 1
    refine hb_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
    · rw [hix_p]; exact hcnt
    xstep 1
    refine hb_wpS_rsi (v := v1) ?_ ?_
    · exact hs1.1.trans hax'.symm
    xstep 1
    refine hb_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
    · exact hrsi
    xrunH hk
    ·
      rename_i hcmp
      have hne : cv.lps.length ≠ L.length := by
        first
        | exact hb_cmpu_ne (by first | rw [hus64] | omega) hLw hcmp
        | exact hb_cmpu_ne' (by first | rw [hus64] | omega) hLw hcmp
      have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (false, y.σ) := by
        rw [hHB.1, show (L.length == cv.lps.length) = false from beq_eq_false_iff_ne.mpr (Ne.symm hne)]
      xcut (.s y g w u (.disp sl3 false hintA hA false (ReducibilityHint.regular (ws.getD (o + 3) 0).toNat) cur φc))
      · exact ⟨hctx, h13, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, (by first | exact hl3 | exact hlen), hbx, hbp, hHA, hs0, ⟨hhd, hlc, hu, hHB.2, BitVec.isLt _⟩, hs1,
          hφc, hrep, hacc⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env =
            ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl, hsplit, ← hsp, ← h15s]
        xsep hm
      all_goals omega
    ·
      rename_i hcmp
      have heq : cv.lps.length = L.length := by
        first
        | exact hb_cmpu_eq (by first | rw [hus64] | omega) hLw hlps64 hL64 hcmp
        | exact hb_cmpu_eq' (by first | rw [hus64] | omega) hLw hlps64 hL64 hcmp
      have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (true, y.σ) := by
        rw [hHB.1, heq, beq_self_eq_true]
      obtain ⟨hl5, hs0', hs1'⟩ := hbL_slots_set5W hl3 hs0 hs1 hR3 hH3
      xcut (.s y g w u (.disp sl3 false hintA hA true (ReducibilityHint.regular (ws.getD (o + 3) 0).toNat) cur φc))
      · exact ⟨hctx, h13, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, (by first | exact hl5 | exact hl3 | exact hlen), hbx, hbp, hHA, hs0', ⟨hhd, hlc, hu, hHB.2,
          BitVec.isLt _⟩, hs1', hφc, hrep, hacc⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env =
            ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl, hsplit, ← hsp, ← h15s]
        xsep hm
      all_goals omega
  ·
    rename_i hk2 _ _ hb1
    rw [hob8, byte8] at hk2
    rw [hob8, hb_byte1] at hb1
    have hb1' := hb_byte_eq (hb_fld8 _ 8) (by decide) hb1
    have hk2' := hb_byte_eq8 (hb_fld8 _ 0) (by decide) hk2
    obtain ⟨cv, val, hint, rfl⟩ := hb_kind_defn hcrec hk2'
    have hH := hb_hint hcrec.2.2.2.2.2.2
    have hpl' : ConLecheX86.Prove.Env.ListAt ws lim pp cv.lps := by rw [← hpp]; exact hpl
    obtain ⟨hcnt, hlps32⟩ := hb_count hpl'
    have hlps64 : cv.lps.length < 2 ^ 64 := by omega
    obtain rfl := hH.1 hb1'
    have hHB := head_defn (fe := y.fe) hhd hvc hfind hlsl
    generalize hL3 : [v0, v1, v2, v3, v4, v5, v6, v7].set 6 2#64 = sl3
    obtain ⟨hl3, hs0, hs1, hR3, hH3⟩ : sl3.length = 8 ∧ SlotsOfL sl3 0 false hintA hA ∧
        SlotsOfL sl3 1 false ReducibilityHint.abbrev cur ∧
        sl3.getD 6 0#64 = BitVec.ofNat 64 (hrank .abbrev) ∧
        (hrank ReducibilityHint.abbrev = 1 → sl3.getD 7 0#64 = BitVec.ofNat 64 (hht .abbrev)) := by
      rw [← hL3]
      have h2 := hbL_slotsC (r := v1) (a6 := 2#64) (a7 := v7) (u := false)
        (hint := ReducibilityHint.abbrev) hSA hax' (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      exact ⟨rfl, h2.1, h2.2, rfl, fun h => absurd h (by decide)⟩
    clear hL3
    refine hb_wpS_rcx (v := BitVec.ofNat 64 pp) ?_ ?_
    · rw [hb_hi32, hob, hpp]
    xstep 1
    refine hb_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
    · rw [hix_p]; exact hcnt
    xstep 1
    refine hb_wpS_rsi (v := v1) ?_ ?_
    · exact hs1.1.trans hax'.symm
    xstep 1
    refine hb_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
    · exact hrsi
    xrunH hk
    ·
      rename_i hcmp
      have hne : cv.lps.length ≠ L.length := by
        first
        | exact hb_cmpu_ne (by first | rw [hus64] | omega) hLw hcmp
        | exact hb_cmpu_ne' (by first | rw [hus64] | omega) hLw hcmp
      have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (false, y.σ) := by
        rw [hHB.1, show (L.length == cv.lps.length) = false from beq_eq_false_iff_ne.mpr (Ne.symm hne)]
      xcut (.s y g w u (.disp sl3 false hintA hA false (ReducibilityHint.abbrev) cur φc))
      · exact ⟨hctx, h13, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, (by first | exact hl3 | exact hlen), hbx, hbp, hHA, hs0, ⟨hhd, hlc, hu, hHB.2, by decide⟩, hs1,
          hφc, hrep, hacc⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env =
            ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl, hsplit, ← hsp, ← h15s]
        xsep hm
      all_goals omega
    ·
      rename_i hcmp
      have heq : cv.lps.length = L.length := by
        first
        | exact hb_cmpu_eq (by first | rw [hus64] | omega) hLw hlps64 hL64 hcmp
        | exact hb_cmpu_eq' (by first | rw [hus64] | omega) hLw hlps64 hL64 hcmp
      have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (true, y.σ) := by
        rw [hHB.1, heq, beq_self_eq_true]
      obtain ⟨hl5, hs0', hs1'⟩ := hbL_slots_set5W hl3 hs0 hs1 hR3 hH3
      xcut (.s y g w u (.disp sl3 false hintA hA true (ReducibilityHint.abbrev) cur φc))
      · exact ⟨hctx, h13, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, (by first | exact hl5 | exact hl3 | exact hlen), hbx, hbp, hHA, hs0', ⟨hhd, hlc, hu, hHB.2,
          by decide⟩, hs1', hφc, hrep, hacc⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env =
            ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl, hsplit, ← hsp, ← h15s]
        xsep hm
      all_goals omega

set_option maxHeartbeats 16000000 in
theorem s_efB_t (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nu n) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (hintA : ReducibilityHint) (hA φc cur nm us : Nat) (c : CInfoH) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n xL R ra t).Region ((lazyC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 xL R ra t)
      (.s y g w u (.efB sl true hintA hA φc cur nm us c)) := by
  xenter hk
  obtain ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hg1, hhd, hlc, hvc, hHA, hSA, hfind, hfd, hφc, hrep, hacc⟩ := hpre
  have hcr := FoundAt.get hfd
  have hsl : cStackSlack = 1048576 := rfl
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
  obtain ⟨-, -, -, hcend, hc32⟩ := live_facts2 hrep.1 hvc
  have hspc := span_of_viewE hrep.1 hvc
  have hcur1 : 1 ≤ cur := hspc.1
  have hcur32 : cur < 2 ^ 32 := hspc.2.2.2
  have hcur64 : (BitVec.ofNat 64 cur).toNat = cur := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨⟨hwS, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hrB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact RdOK.of_wr hwB
  have hWr : WrOK s.regs.r14.toBitVec 4096 := by rw [h14, hS]; exact hwS
  have htc := ConLecheX86.F2.Prove.F7.QuickDefeq.tag32 hrep.1.arena hvc
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := list8 hlen
  have hax' : v1 = BitVec.ofNat 64 cur := hg1
  have hax : v1.toNat = cur := by rw [hax']; exact hcur64
  have hcl : cur < y.x.img.us.length := by omega
  obtain ⟨⟨vn, hvn⟩, ⟨L, hL⟩, hnm32, hus32, hpk⟩ := hb_viewE_const2 hrep.1 hvc
  obtain ⟨hnmu, husu⟩ := hb_pack_units hpk hnm32 hus32
  have husu' : y.x.img.us.getD (cur + 3) 0#32 = BitVec.ofNat 32 us := husu
  obtain ⟨hLw, hLsp, hL4⟩ := hb_viewLs_len2 hrep.1 hL
  have hc8 : cur + 8 ≤ y.x.img.us.length := by rw [hb_units_const] at hcend; exact hcend
  have hus64 : (BitVec.ofNat 64 us).toNat = us := hb_ofNat_lt hus32
  have hL64 : L.length < 2 ^ 64 := Nat.lt_trans (hb_viewLs_len_lt2 hrep.1 hL) (by decide)
  have hlsl : y.σ.store.lsLen? us = some L.length := by
    show (y.σ.store.viewLs? us).map List.length = some L.length
    rw [hL]; rfl
  have hus3 : us + 3 < y.x.img.us.length := by omega
  have hrsi : BitVec.setWidth 64 (y.x.img.us.getD (v1.toNat + 3) 0#32) = BitVec.ofNat 64 us := by
    rw [hax, husu']; exact hb_zext_unit rfl hus32
  obtain ⟨base, ws, lim, o, ob, Rest, hrax, hob, hrdx, hcrec, hlim, hbw, hrd, hsplit⟩ :=
    hb_crec_split y.S hrep.2.2.1.1 hacc.2.2.1 hcr
  have hne := F2.Prove.Env.CRecAt.rax_ne_zero hrep.2.2.1.1 hcr
  rw [hrax] at hne
  refine hb_set_rax_rdx hrax hrdx ?_
  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
  rw [hsplit]
  have hol : o + 6 ≤ lim := hcrec.1
  have hob8 : (ob * 8#64).toNat / 8 = o := by simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hob1 : ob.toNat + 1 = o + 1 := by rw [hob]
  have hpl := hcrec.2.2.1
  obtain ⟨pp, hpp⟩ : ∃ pp, ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32 = pp := ⟨_, rfl⟩
  have hpw : pp < ws.length := by
    have h' : ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32 +
        ConLecheX86.Prove.Env.listWords c.cv.lps.length ≤ lim := hpl.1
    simp only [ConLecheX86.Prove.Env.listWords] at h'; omega
  have hp64 : (BitVec.ofNat 64 pp).toNat = pp := by simp only [BitVec.toNat_ofNat]; omega
  have hix_p : (BitVec.ofNat 64 pp * 8#64).toNat / 8 = pp := by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hob3 : (ob * 8#64 + 24#64).toNat / 8 = o + 3 := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hcur3 : v1.toNat + 3 < y.x.img.us.length := by omega
  have hlsb : (BitVec.ofNat 64 us).toNat + 8 / 4 + 1 < y.x.img.us.length := by rw [hus64]; omega
  have hlsb' : (BitVec.ofNat 64 us).toNat + 2 + 1 < y.x.img.us.length := by rw [hus64]; omega
  xrunH hk
  ·
    rename_i hk2
    rw [hob8, byte8] at hk2
    have hnd : ∀ cv val h, c ≠ .defnInfo cv val h := by
      intro cv val h he; subst he
      have h2 : ConLecheX86.Prove.Store.fld (ws.getD o 0#64) 0 8 = 2 := hcrec.2.2.2.2.1
      rw [h2] at hk2; exact absurd hk2 (by decide)
    have hHB := head_nodefn (fe := y.fe) hhd hvc
      (fun cv val h he => hnd cv val h (Option.some.inj (hfind.symm.trans he)))
    obtain ⟨hs0, hs1⟩ : SlotsOfL [v0, v1, v2, v3, v4, v5, v6, v7] 0 true hintA hA ∧ SlotsOfL [v0, v1, v2, v3, v4, v5, v6, v7] 1 false .opaque cur :=
      hbL_slotsC (r := v1) (a6 := v6) (a7 := v7) (u := false) hSA hax' (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    xcut (.s y g w u (.disp [v0, v1, v2, v3, v4, v5, v6, v7] true hintA hA false .opaque cur φc))
    · exact ⟨hctx, h13, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
        hlb⟩, rfl, hbx, hbp, hHA, hs0, ⟨hhd, hlc, hHB.1, hHB.2, by decide⟩, hs1, hφc, hrep, hacc⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env =
            ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl, hsplit, ← hsp, ← h15s]
      xsep hm
    · omega
  ·
    rename_i hk2 _ _ hb1 hb2
    rw [hob8, byte8] at hk2
    rw [hob8, hb_byte1] at hb1 hb2
    have hb1' := hb_byte_ne hb1
    have hb2' := hb_byte_ne hb2
    have hk2' := hb_byte_eq8 (hb_fld8 _ 0) (by decide) hk2
    obtain ⟨cv, val, hint, rfl⟩ := hb_kind_defn hcrec hk2'
    have hH := hb_hint hcrec.2.2.2.2.2.2
    have hpl' : ConLecheX86.Prove.Env.ListAt ws lim pp cv.lps := by rw [← hpp]; exact hpl
    obtain ⟨hcnt, hlps32⟩ := hb_count hpl'
    have hlps64 : cv.lps.length < 2 ^ 64 := by omega
    obtain rfl := hH.2.2 hb1' hb2'
    have hHB := head_defn (fe := y.fe) hhd hvc hfind hlsl
    generalize hL3 : [v0, v1, v2, v3, v4, v5, v6, v7].set 6 0#64 = sl3
    obtain ⟨hl3, hs0, hs1, hR3, hH3⟩ : sl3.length = 8 ∧ SlotsOfL sl3 0 true hintA hA ∧ SlotsOfL sl3 1 false .opaque cur ∧
        sl3.getD 6 0#64 = BitVec.ofNat 64 (hrank .opaque) ∧
        (hrank ReducibilityHint.opaque = 1 → sl3.getD 7 0#64 = BitVec.ofNat 64 (hht .opaque)) := by
      rw [← hL3]
      have h2 := hbL_slotsC (r := v1) (a6 := 0#64) (a7 := v7) (u := false) (hint := .opaque) hSA
        hax' (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      exact ⟨rfl, h2.1, h2.2, rfl, fun h => absurd h (by decide)⟩
    clear hL3
    refine hb_wpS_rcx (v := BitVec.ofNat 64 pp) ?_ ?_
    · rw [hb_hi32, hob, hpp]
    xstep 1
    refine hb_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
    · rw [hix_p]; exact hcnt
    xstep 1
    refine hb_wpS_rsi (v := v1) ?_ ?_
    · exact hs1.1.trans hax'.symm
    xstep 1
    refine hb_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
    · exact hrsi
    xrunH hk
    ·
      rename_i hcmp
      have hne : cv.lps.length ≠ L.length := by
        first
        | exact hb_cmpu_ne (by first | rw [hus64] | omega) hLw hcmp
        | exact hb_cmpu_ne' (by first | rw [hus64] | omega) hLw hcmp
      have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (false, y.σ) := by
        rw [hHB.1, show (L.length == cv.lps.length) = false from beq_eq_false_iff_ne.mpr (Ne.symm hne)]
      xcut (.s y g w u (.disp sl3 true hintA hA false (ReducibilityHint.opaque) cur φc))
      · exact ⟨hctx, h13, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, (by first | exact hl3 | exact hlen), hbx, hbp, hHA, hs0, ⟨hhd, hlc, hu, hHB.2, by decide⟩, hs1,
          hφc, hrep, hacc⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env =
            ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl, hsplit, ← hsp, ← h15s]
        xsep hm
      all_goals omega
    ·
      rename_i hcmp
      have heq : cv.lps.length = L.length := by
        first
        | exact hb_cmpu_eq (by first | rw [hus64] | omega) hLw hlps64 hL64 hcmp
        | exact hb_cmpu_eq' (by first | rw [hus64] | omega) hLw hlps64 hL64 hcmp
      have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (true, y.σ) := by
        rw [hHB.1, heq, beq_self_eq_true]
      obtain ⟨hl5, hs0', hs1'⟩ := hbL_slots_set5W hl3 hs0 hs1 hR3 hH3
      xcut (.s y g w u (.disp sl3 true hintA hA true (ReducibilityHint.opaque) cur φc))
      · exact ⟨hctx, h13, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, (by first | exact hl5 | exact hl3 | exact hlen), hbx, hbp, hHA, hs0', ⟨hhd, hlc, hu, hHB.2,
          by decide⟩, hs1', hφc, hrep, hacc⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env =
            ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl, hsplit, ← hsp, ← h15s]
        xsep hm
      all_goals omega
  ·
    rename_i hk2 _ _ hb1 hb2
    rw [hob8, byte8] at hk2
    rw [hob8, hb_byte1] at hb1 hb2
    have hb2' := hb_byte_eq (hb_fld8 _ 8) (by decide) hb2
    have hk2' := hb_byte_eq8 (hb_fld8 _ 0) (by decide) hk2
    obtain ⟨cv, val, hint, rfl⟩ := hb_kind_defn hcrec hk2'
    have hH := hb_hint hcrec.2.2.2.2.2.2
    have hpl' : ConLecheX86.Prove.Env.ListAt ws lim pp cv.lps := by rw [← hpp]; exact hpl
    obtain ⟨hcnt, hlps32⟩ := hb_count hpl'
    have hlps64 : cv.lps.length < 2 ^ 64 := by omega
    obtain rfl := hH.2.1 hb2'
    have hHB := head_defn (fe := y.fe) hhd hvc hfind hlsl
    generalize hL3 : ([v0, v1, v2, v3, v4, v5, v6, v7].set 6 1#64).set 7
        (ws.getD ((ob * 8#64 + 24#64).toNat / 8) 0#64) = sl3
    obtain ⟨hl3, hs0, hs1, hR3, hH3⟩ : sl3.length = 8 ∧ SlotsOfL sl3 0 true hintA hA ∧
        SlotsOfL sl3 1 false (ReducibilityHint.regular (ws.getD (o + 3) 0).toNat) cur ∧
        sl3.getD 6 0#64 = BitVec.ofNat 64 (hrank (ReducibilityHint.regular (ws.getD (o + 3) 0).toNat)) ∧
        (hrank (ReducibilityHint.regular (ws.getD (o + 3) 0).toNat) = 1 →
          sl3.getD 7 0#64 = BitVec.ofNat 64 (hht (ReducibilityHint.regular (ws.getD (o + 3) 0).toNat))) := by
      rw [← hL3]
      have h2 := hbL_slotsC (r := v1) (a6 := 1#64)
        (a7 := ws.getD ((ob * 8#64 + 24#64).toNat / 8) 0#64) (u := false)
        (hint := ReducibilityHint.regular (ws.getD (o + 3) 0).toNat) hSA hax' (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      exact ⟨rfl, h2.1, h2.2, rfl, fun _ => by rw [hob3]; exact hb_bv rfl⟩
    clear hL3
    refine hb_wpS_rcx (v := BitVec.ofNat 64 pp) ?_ ?_
    · rw [hb_hi32, hob, hpp]
    xstep 1
    refine hb_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
    · rw [hix_p]; exact hcnt
    xstep 1
    refine hb_wpS_rsi (v := v1) ?_ ?_
    · exact hs1.1.trans hax'.symm
    xstep 1
    refine hb_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
    · exact hrsi
    xrunH hk
    ·
      rename_i hcmp
      have hne : cv.lps.length ≠ L.length := by
        first
        | exact hb_cmpu_ne (by first | rw [hus64] | omega) hLw hcmp
        | exact hb_cmpu_ne' (by first | rw [hus64] | omega) hLw hcmp
      have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (false, y.σ) := by
        rw [hHB.1, show (L.length == cv.lps.length) = false from beq_eq_false_iff_ne.mpr (Ne.symm hne)]
      xcut (.s y g w u (.disp sl3 true hintA hA false (ReducibilityHint.regular (ws.getD (o + 3) 0).toNat) cur φc))
      · exact ⟨hctx, h13, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, (by first | exact hl3 | exact hlen), hbx, hbp, hHA, hs0, ⟨hhd, hlc, hu, hHB.2, BitVec.isLt _⟩, hs1,
          hφc, hrep, hacc⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env =
            ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl, hsplit, ← hsp, ← h15s]
        xsep hm
      all_goals omega
    ·
      rename_i hcmp
      have heq : cv.lps.length = L.length := by
        first
        | exact hb_cmpu_eq (by first | rw [hus64] | omega) hLw hlps64 hL64 hcmp
        | exact hb_cmpu_eq' (by first | rw [hus64] | omega) hLw hlps64 hL64 hcmp
      have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (true, y.σ) := by
        rw [hHB.1, heq, beq_self_eq_true]
      obtain ⟨hl5, hs0', hs1'⟩ := hbL_slots_set5W hl3 hs0 hs1 hR3 hH3
      xcut (.s y g w u (.disp sl3 true hintA hA true (ReducibilityHint.regular (ws.getD (o + 3) 0).toNat) cur φc))
      · exact ⟨hctx, h13, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, (by first | exact hl5 | exact hl3 | exact hlen), hbx, hbp, hHA, hs0', ⟨hhd, hlc, hu, hHB.2,
          BitVec.isLt _⟩, hs1', hφc, hrep, hacc⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env =
            ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl, hsplit, ← hsp, ← h15s]
        xsep hm
      all_goals omega
  ·
    rename_i hk2 _ _ hb1
    rw [hob8, byte8] at hk2
    rw [hob8, hb_byte1] at hb1
    have hb1' := hb_byte_eq (hb_fld8 _ 8) (by decide) hb1
    have hk2' := hb_byte_eq8 (hb_fld8 _ 0) (by decide) hk2
    obtain ⟨cv, val, hint, rfl⟩ := hb_kind_defn hcrec hk2'
    have hH := hb_hint hcrec.2.2.2.2.2.2
    have hpl' : ConLecheX86.Prove.Env.ListAt ws lim pp cv.lps := by rw [← hpp]; exact hpl
    obtain ⟨hcnt, hlps32⟩ := hb_count hpl'
    have hlps64 : cv.lps.length < 2 ^ 64 := by omega
    obtain rfl := hH.1 hb1'
    have hHB := head_defn (fe := y.fe) hhd hvc hfind hlsl
    generalize hL3 : [v0, v1, v2, v3, v4, v5, v6, v7].set 6 2#64 = sl3
    obtain ⟨hl3, hs0, hs1, hR3, hH3⟩ : sl3.length = 8 ∧ SlotsOfL sl3 0 true hintA hA ∧
        SlotsOfL sl3 1 false ReducibilityHint.abbrev cur ∧
        sl3.getD 6 0#64 = BitVec.ofNat 64 (hrank .abbrev) ∧
        (hrank ReducibilityHint.abbrev = 1 → sl3.getD 7 0#64 = BitVec.ofNat 64 (hht .abbrev)) := by
      rw [← hL3]
      have h2 := hbL_slotsC (r := v1) (a6 := 2#64) (a7 := v7) (u := false)
        (hint := ReducibilityHint.abbrev) hSA hax' (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      exact ⟨rfl, h2.1, h2.2, rfl, fun h => absurd h (by decide)⟩
    clear hL3
    refine hb_wpS_rcx (v := BitVec.ofNat 64 pp) ?_ ?_
    · rw [hb_hi32, hob, hpp]
    xstep 1
    refine hb_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
    · rw [hix_p]; exact hcnt
    xstep 1
    refine hb_wpS_rsi (v := v1) ?_ ?_
    · exact hs1.1.trans hax'.symm
    xstep 1
    refine hb_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
    · exact hrsi
    xrunH hk
    ·
      rename_i hcmp
      have hne : cv.lps.length ≠ L.length := by
        first
        | exact hb_cmpu_ne (by first | rw [hus64] | omega) hLw hcmp
        | exact hb_cmpu_ne' (by first | rw [hus64] | omega) hLw hcmp
      have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (false, y.σ) := by
        rw [hHB.1, show (L.length == cv.lps.length) = false from beq_eq_false_iff_ne.mpr (Ne.symm hne)]
      xcut (.s y g w u (.disp sl3 true hintA hA false (ReducibilityHint.abbrev) cur φc))
      · exact ⟨hctx, h13, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, (by first | exact hl3 | exact hlen), hbx, hbp, hHA, hs0, ⟨hhd, hlc, hu, hHB.2, by decide⟩, hs1,
          hφc, hrep, hacc⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env =
            ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl, hsplit, ← hsp, ← h15s]
        xsep hm
      all_goals omega
    ·
      rename_i hcmp
      have heq : cv.lps.length = L.length := by
        first
        | exact hb_cmpu_eq (by first | rw [hus64] | omega) hLw hlps64 hL64 hcmp
        | exact hb_cmpu_eq' (by first | rw [hus64] | omega) hLw hlps64 hL64 hcmp
      have hu : unfoldableHeadH y.fe y.a.b y.σ = .ok (true, y.σ) := by
        rw [hHB.1, heq, beq_self_eq_true]
      obtain ⟨hl5, hs0', hs1'⟩ := hbL_slots_set5W hl3 hs0 hs1 hR3 hH3
      xcut (.s y g w u (.disp sl3 true hintA hA true (ReducibilityHint.abbrev) cur φc))
      · exact ⟨hctx, h13, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt,
          hla, hlb⟩, (by first | exact hl5 | exact hl3 | exact hlen), hbx, hbp, hHA, hs0', ⟨hhd, hlc, hu, hHB.2,
          by decide⟩, hs1', hφc, hrep, hacc⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env =
            ConLecheX86.Prove.Env.EnvCells y.S y.x.env from rfl, hsplit, ← hsp, ← h15s]
        xsep hm
      all_goals omega

theorem s_efB (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nu n) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA φc cur nm us : Nat) (c : CInfoH) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n xL R ra t).Region ((lazyC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 xL R ra t)
      (.s y g w u (.efB sl ua hintA hA φc cur nm us c)) := by
  cases ua
  · exact s_efB_f K W hk hnu hc xL R ra t y g w u sl hintA hA φc cur nm us c
  · exact s_efB_t K W hk hnu hc xL R ra t y g w u sl hintA hA φc cur nm us c

end RegionsW

end ConLecheX86.F2.Prove.F7.Lazy
