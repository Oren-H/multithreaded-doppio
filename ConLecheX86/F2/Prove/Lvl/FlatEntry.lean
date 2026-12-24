import ConLecheX86.F2.Prove.Lvl.FlatNum

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Flat

namespace ConLecheX86.F2.Prove.Lvl.Flat

theorem sub_add_lit (r : BitVec 64) (c q : Nat) (h : q ≤ c) : r - BitVec.ofNat 64 c + BitVec.ofNat 64 q = r - BitVec.ofNat 64 (c - q) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 d = p
  generalize BitVec.ofNat 64 q = w
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem eight_lit (a : BitVec 64) : (a ↦₆₄* [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]) = (a ↦₆₄ 0#64) ∗ ((a + 8#64) ↦₆₄ 0#64) ∗ ((a + 16#64) ↦₆₄ 0#64) ∗ ((a + 24#64) ↦₆₄ 0#64) ∗
    ((a + 32#64) ↦₆₄ 0#64) ∗ ((a + 40#64) ↦₆₄ 0#64) ∗ ((a + 48#64) ↦₆₄ 0#64) ∗ ((a + 56#64) ↦₆₄ 0#64) := eight a

variable [XHost]

section
variable {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (hE : Env x t)
include hk hE

set_option maxHeartbeats 4000000 in
/-- The entry. -/
theorem r_entry : (cuts x R ra t).Region (flatC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hregs, hdf, hkept⟩ := hpre
  have hF := hE.fp_toNat
  have hroom := hE.room
  have hW := hE.wr
  have hsub : fp t = s.regs.rsp.toBitVec - 5224#64 := by rw [hregs]; rfl
  rw [hsub] at hW
  simp only [Cells]
  rw [memRegion_split_below (n := 5224) hroom, ← hregs, frame_open]
  have hopen : (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((X86WP.Heap.pointsToWords32 x.B x.us) ∗ (memRegion (s.regs.rsp.toBitVec - 5224#64) 4 ∗ memRegion (s.regs.rsp.toBitVec - 5220#64) 4 ∗
      memRegion (s.regs.rsp.toBitVec - 5216#64) 256 ∗ memRegion (s.regs.rsp.toBitVec - 4960#64) 64 ∗ memRegion (s.regs.rsp.toBitVec - 4896#64) 64 ∗ memRegion (s.regs.rsp.toBitVec - 4832#64) 4800 ∗
      memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8) ∗
      memRegion x.lo (s.regs.rsp.toBitVec.toNat - 5224 - x.lo.toNat)) ∗ R ⊢
      (∃∗ vs : List (BitVec 32), ⌜vs.length = 64⌝ ∗ X86WP.Heap.pointsToWords32 (s.regs.rsp.toBitVec - 5216#64) vs) ∗
      (∃∗ vs : List (BitVec 32), ⌜vs.length = 1200⌝ ∗ X86WP.Heap.pointsToWords32 (s.regs.rsp.toBitVec - 4832#64) vs) ∗
      (∃∗ vs : List (BitVec 32), ⌜vs.length = 1⌝ ∗ X86WP.Heap.pointsToWords32 (s.regs.rsp.toBitVec - 5224#64) vs) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 5220#64) 4 ∗
      memRegion (s.regs.rsp.toBitVec - 4960#64) 64 ∗ memRegion (s.regs.rsp.toBitVec - 4896#64) 64 ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗
      memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (X86WP.Heap.pointsToWords32 x.B x.us) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - 5224 - x.lo.toNat) ∗ R := by
    refine entails_trans ?_ (sepConj_mono (region_words 64 _ (by decide)) (sepConj_mono (region_words 1200 _ (by decide)) (sepConj_mono_left (region_words 1 _ (by decide)))))
    show _ ⊢ memRegion _ 256 ∗ memRegion _ 4800 ∗ memRegion _ 4 ∗ _
    xent
  refine wpS_conseq (fun m hm => Satisfies.mono hopen hm) ?_
  refine ConLecheX86.F2.Prove.Lvl.Zww.wpS_openL (fun T hT => ?_)
  rw [sepConj_left_comm]
  refine ConLecheX86.F2.Prove.Lvl.Zww.wpS_openL (fun ws hws => ?_)
  rw [sepConj_left_comm, sepConj_left_comm (X86WP.Heap.pointsToWords32 (s.regs.rsp.toBitVec - 4832#64) ws),
    sepConj_left_comm (X86WP.Heap.pointsToWords32 (s.regs.rsp.toBitVec - 5216#64) T)]
  refine ConLecheX86.F2.Prove.Lvl.Zww.wpS_openL (fun cs hcs => ?_)
  obtain ⟨cl, rfl⟩ : ∃ cl, cs = [cl] := by
    match cs, hcs with
    | [c], _ => exact ⟨c, rfl⟩
  rw [X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp, region8, region8]
  xrun hk
  have hv32 : x.v < 2 ^ 32 := by
    obtain ⟨ent, hent⟩ := ConLecheX86.Prove.Lvl.Zww.view_of_decodeL hE.dm
    have := (ConLecheX86.F2.Prove.Lvl.Zeroness.lnode hE.wf hE.ar hent).1
    have := hE.wf.cap_le; have := hE.ar.len; lia
  have hrn : (s.regs.rsp.toBitVec - 5224#64).toNat = s.regs.rsp.toBitVec.toNat - 5224 := by rw [← hsub, hregs]; lia
  xcut (.node { rt := false, Nl := [], Pl := [], N := [], P := [], n := 600, c := 0, cl := cl, T := T, g := 0#64, A := List.replicate 8 0#64, B := List.replicate 8 0#64, ws := ws } [] x.l 0)
  · refine ⟨{ sp := hsub.symm, r15 := by rw [← hregs], r14 := by rw [← hregs], r13 := ?_, r12 := ?_, r11 := ?_, r10 := rfl, r9 := ?_, r8 := rfl, rbp := rfl, rbx := rfl, df := hdf, kept := hkept,
              tab := TabOK.empty _ hT, eA := EOK.empty _ _ _ _, eB := EOK.empty _ _ _ _, cL := fun h => (by cases h), stk := trivial, wsl := hws, room := Nat.le_refl 600, offs := fun q hq => (by cases hq), cb := Nat.zero_le _ },
        COK.empty, ?_, by first | trivial | rfl, by decide, rfl⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = x.v
      have := hE.rsi; rw [← hregs] at this
      simp only [BitVec.toNat_setWidth, this]; lia
    · show s.regs.rsp.toBitVec - 4832#64 = s.regs.rsp.toBitVec - 5224#64 + 392#64
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · show s.regs.rsp.toBitVec - 4960#64 = s.regs.rsp.toBitVec - 5224#64 + 264#64
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · show s.regs.rsp.toBitVec - 4832#64 = s.regs.rsp.toBitVec - 5224#64 + 392#64 + BitVec.ofNat 64 (8 * 0)
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · show x.st.decodeL s.regs.rdi.toBitVec.toNat = some x.l
      rw [hregs, hE.rdi]; exact hE.dl
  · simp only [Mem]
    rw [hsub, eight_lit, eight_lit, ← hregs, hrn]
    simp only [sub_add_lit, Nat.reduceSub, Nat.reduceLeDiff, BitVec.sub_zero, BitVec.ofNat_eq_ofNat]
    xsep hm
  · show 1001000 + 100 * (4 * 600 + 2 * 0 + 1) < 3000000
    decide

end

end ConLecheX86.F2.Prove.Lvl.Flat
