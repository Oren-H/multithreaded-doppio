import ConLecheX86.F2.Prove.Walk.WnC
import ConLecheX86.F2.Prove.Walk.KeyMemo
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.F2.Prove.Walk.ClBackCode
import ConLecheX86.Hand.Kept.DoorCells
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Exit
open ConLecheX86.Hand.Kept.WkTab

namespace ConLecheX86.F2.Prove.Walk.CtxBack
open ConLecheX86.F2.Prove.Walk.ClBackCode ConLecheX86.F2.Prove.Walk.Wn

def MarkOK (w0 w : WkSt) : Prop := w.mark = w0.mark ∨ w.mark = 3#64

def BackNum (c c' : NumSt) : Prop :=
  ∃ w, WkOK c.num w ∧ MarkOK c.wk w ∧ ((c.num + 1 < 2 ^ 16 ∧ c' = ⟨c.num + 1, c.old, c.wn, w⟩) ∨ (w.turn.toNat + 1 < 2 ^ 32 ∧ c' = NumSt.cleared ⟨0, c.old, c.wn, w⟩))

def doorAt (S : BitVec 64) (d : DoorW) (e : BitVec 32) : SepProp := doorWords S d ∗ ((S + 4020#64) ↦₃₂ e)

variable [XHost]

def BackEnd (t : MachineData) (dd : Nat) (c : NumSt) (d : DoorW) (e : BitVec 32) (F : SepProp) (st : MachineState) : Prop :=
  (GiveUpAt t st.pc st.data ∧ st.data.dmem ⊨ anyHeap ∗ F) ∨
    ∃ c', BackNum c c' ∧ st.pc = Kraken.Labels.label! "ctx_back__num" ∧ st.data.regs.rsp.toBitVec = d.sp ∧ st.data.regs.r13 = t.regs.r13 ∧
      st.data.regs.r14 = t.regs.r14 ∧ st.data.regs.r15 = t.regs.r15 ∧ st.data.df = false ∧ Kept t st.data ∧
      st.data.dmem ⊨ memRegion (d.sp - BitVec.ofNat 64 dd) dd ∗ (NumCells t.regs.r14.toBitVec c' ∗ (doorAt t.regs.r14.toBitVec d e ∗ F))

inductive BkCut | entry | all | go (w : WkSt)

def BkRegs (t s : MachineData) : Prop := s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

def bkcuts (t : MachineData) (dd : Nat) (c : NumSt) (d : DoorW) (e : BitVec 32) (F : SepProp) : Cuts BkCut where
  lab | .entry => "ctx_back" | .all => "ctx_back__all" | .go _ => "ctx_back__go"
  pre
    | .go w => fun s => BkRegs t s ∧ WkOK c.num w ∧ MarkOK c.wk w
    | _ => fun s => BkRegs t s
  mem
    | .go w => fun _ => Satisfies (memRegion (d.sp - BitVec.ofNat 64 dd) dd ∗ (NumCells t.regs.r14.toBitVec ⟨c.num, c.old, c.wn, w⟩ ∗ (doorAt t.regs.r14.toBitVec d e ∗ F)))
    | _ => fun _ => Satisfies (memRegion (d.sp - BitVec.ofNat 64 dd) dd ∗ (NumCells t.regs.r14.toBitVec c ∗ (doorAt t.regs.r14.toBitVec d e ∗ F)))
  meas
    | .entry => fun _ => 2
    | .all => fun _ => 1
    | .go _ => fun _ => 0

section
variable {t : MachineData} {dd : Nat} {c : NumSt} {d : DoorW} {e : BitVec 32} {F : SepProp}

omit [XHost] in
theorem any_front {P X : SepProp} (h : P ⊢ F ∗ X) : P ⊢ anyHeap ∗ F :=
  entails_trans h (entails_trans (Entails.of_eq (sepConj_comm _ _)) (sepConj_mono_left (entails_anyHeap _)))

set_option maxHeartbeats 4000000 in
theorem bk_entry {k : Nat} (hk : XInfixAt code_ctx_back k) (hS : WrOK t.regs.r14.toBitVec 4096) (hA : WkAcc t.regs.r14.toBitVec) (hw : WkOK c.num c.wk) :
    (bkcuts t dd c d e F).Region (BackEnd t dd c d e F) .entry := by
  xenter hk
  obtain ⟨h13, h14, h15, hdf, hkept⟩ := hpre
  rw [← h14] at hS hA ⊢
  have hn := hw.nlen
  have hrN : RdOK (s.regs.r14.toBitVec + 7114586112#64) 8 := by
    have h := (RdOK.of_wr hA.2.2).sub (65536 * 8) 8 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  have o1 : (s.regs.r14.toBitVec + 7114586112#64 - (s.regs.r14.toBitVec + oNd)).toNat = 524288 := by
    unfold oNd; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have b1 : 524288 / 8 < c.wk.nodes.length := by rw [hn]; decide
  simp only [NumCells, WkCells, wkHints, doorAt, doorWords]
  generalize hD : s.regs.r14.toBitVec + oNd = D at o1 ⊢
  xrun hk
  all_goals first
    | (xcut .all
       · exact ⟨h13, h14, h15, hdf, hkept⟩
       · show Satisfies (memRegion (d.sp - BitVec.ofNat 64 dd) dd ∗ (NumCells t.regs.r14.toBitVec c ∗ (doorAt t.regs.r14.toBitVec d e ∗ F))) _
         rw [← h14]
         simp only [NumCells, WkCells, wkHints, doorAt, doorWords]
         rw [hD]
         xsep hm)
    | (xcut (.go { c.wk with ents := BitVec.setWidth 32 (c.wk.nodes.getD ((s.regs.r14.toBitVec + 7114586112#64 - D).toNat / 8) 0#64) + 524288#32 })
       · exact ⟨⟨h13, h14, h15, hdf, hkept⟩, hw.hint _ _ _ hn _ _ _ _, Or.inl rfl⟩
       · show Satisfies (memRegion (d.sp - BitVec.ofNat 64 dd) dd ∗ (NumCells t.regs.r14.toBitVec
           ⟨c.num, c.old, c.wn, { c.wk with ents := BitVec.setWidth 32 (c.wk.nodes.getD ((s.regs.r14.toBitVec + 7114586112#64 - D).toNat / 8) 0#64) + 524288#32 }⟩ ∗ (doorAt t.regs.r14.toBitVec d e ∗ F))) _
         rw [← h14]
         simp only [NumCells, WkCells, wkHints, doorAt, doorWords]
         rw [hD]
         xsep hm)
    | (xend
       exact Or.inl ⟨⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩, Satisfies.mono (any_front (by xent)) hm⟩)

set_option maxHeartbeats 4000000 in
theorem bk_all {k : Nat} (hk : XInfixAt code_ctx_back k) (hS : WrOK t.regs.r14.toBitVec 4096) (hw : WkOK c.num c.wk) : (bkcuts t dd c d e F).Region (BackEnd t dd c d e F) .all := by
  xenter hk
  obtain ⟨h13, h14, h15, hdf, hkept⟩ := hpre
  rw [← h14] at hS ⊢
  simp only [NumCells, WkCells, wkHints, doorAt, doorWords]
  xrun hk
  xcut (.go { c.wk with ents := 0#32, mark := 3#64 })
  · exact ⟨⟨h13, h14, h15, hdf, hkept⟩, hw.hint _ _ _ hw.nlen _ _ _ _, Or.inr rfl⟩
  · show Satisfies (memRegion (d.sp - BitVec.ofNat 64 dd) dd ∗ (NumCells t.regs.r14.toBitVec ⟨c.num, c.old, c.wn, { c.wk with ents := 0#32, mark := 3#64 }⟩ ∗ (doorAt t.regs.r14.toBitVec d e ∗ F))) _
    rw [← h14]
    simp only [NumCells, WkCells, wkHints, doorAt, doorWords]
    xsep hm

omit [XHost] in
theorem below32 (r : BitVec 64) {dd : Nat} (h : 32 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) dd = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 32#64) 16 ∗ memRegion (r - 32#64 - BitVec.ofNat 64 (dd - 32)) (dd - 32))) := by
  have h1 := memRegion_split_top (d := dd) (n := 8) (r := r) (by lia) hd
  have h2 := memRegion_split_top (d := dd - 8) (n := 8) (r := r - 8#64) (by lia) (by lia)
  have h3 := memRegion_split_top (d := dd - 8 - 8) (n := 16) (r := r - 8#64 - 8#64) (by lia) (by lia)
  have e1 : r - BitVec.ofNat 64 dd = r - 8#64 - BitVec.ofNat 64 (dd - 8) := by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e2 : r - 8#64 - BitVec.ofNat 64 (dd - 8) = r - 8#64 - 8#64 - BitVec.ofNat 64 (dd - 8 - 8) := by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e3 : r - 8#64 - 8#64 - BitVec.ofNat 64 (dd - 8 - 8) = r - 32#64 - BitVec.ofNat 64 (dd - 32) := by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1] at h1 ⊢; rw [e2] at h1 h2; rw [e2]; rw [e3] at h1 h2 h3; rw [e3]
  rw [h1, h2, h3, show r - 8#64 - 8#64 = r - 16#64 by rw [BitVec.sub_sub]; rfl, show r - 16#64 - 16#64 = r - 32#64 by rw [BitVec.sub_sub]; rfl, show dd - 8 - 8 - 16 = dd - 32 by lia]

omit [XHost] in
theorem word_next {N : Nat} (h : N + 1 < 2 ^ 16) : numW N + 65536#32 = numW (N + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, numW_toNat (by lia), numW_toNat h, BitVec.toNat_ofNat]
  lia

omit [XHost] in
theorem word_turn {N : Nat} (hN : N < 2 ^ 16) (h : ¬ N + 1 < 2 ^ 16) : numW N + 65536#32 = numW 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, numW_toNat hN, numW_toNat (by decide), BitVec.toNat_ofNat]
  lia

set_option maxHeartbeats 4000000 in
theorem bk_go {k : Nat} (hk : XInfixAt code_ctx_back k) (hclr : clearC.Meets 16 (Kraken.Labels.label! "wk_clear")) (hS : WrOK t.regs.r14.toBitVec 4096) (hG : NumGeom t.regs.r14.toBitVec)
    (hwN : WrOK (t.regs.r14.toBitVec + oWn) (8 * wnWords)) (hc : NumOK c) (h32 : 32 ≤ dd) (hd64 : dd < 2 ^ 64) (hal : d.sp.toNat % 16 = 8) (hst : StackAt dd d.sp) (w : WkSt) :
    (bkcuts t dd c d e F).Region (BackEnd t dd c d e F) (.go w) := by
  xenter hk
  obtain ⟨⟨h13, h14, h15, hdf, hkept⟩, hw, hmk⟩ := hpre
  rw [← h14] at hS hG hwN ⊢
  simp only [NumCells, WkCells, wkHints, doorAt, doorWords]
  xrun hk stops ["ctx_back__num"]
  ·
    have hlt := Key.raise_lt hc.num (by with_reducible assumption)
    refine exit_runs (fun m hm => Runs.done (Or.inl (Or.inr ⟨⟨c.num + 1, c.old, c.wn, w⟩, ⟨w, hw, hmk, Or.inl ⟨hlt, rfl⟩⟩, rfl, rfl, h13, h14, h15, hdf, hkept, ?_⟩)))
    rw [← h14]
    simp only [NumCells, WkCells, wkHints, doorAt, doorWords]
    rw [← word_next hlt]
    xsep hm
  ·
    have hge := Key.raise_ge hc.num (by with_reducible assumption)
    rw [below32 d.sp h32 hd64, word_turn hc.num hge]
    have e16 : d.sp - 8#64 - 8 = d.sp - 16#64 := by rw [BitVec.sub_sub]; rfl
    have e32 : d.sp - 16#64 - BitVec.ofNat 64 16 = d.sp - 32#64 := by rw [BitVec.sub_sub]; rfl
    xcallHe hclr with (⟨0, c.old, c.wn, w⟩ : NumSt) (frame := Fw)
    case Fw =>
      exact memRegion (d.sp - 8#64) 8 ∗ (memRegion (d.sp - 32#64 - BitVec.ofNat 64 (dd - 32)) (dd - 32) ∗ (doorAt s.regs.r14.toBitVec d e ∗ F))
    case hd => decide
    case hmem =>
      simp only [clearC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [e16, e32]
      simp only [NumCells, WkCells, wkHints, doorAt, doorWords]
      xent
    case hal =>
      show (d.sp - 8#64).toNat % 16 = 0
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := d.sp.isLt; lia
    case hdf => exact hdf
    case hargs => exact ⟨hc.len, hG⟩
    case hacc => exact ⟨hS, hwN⟩
    case hstk =>
      show StackAt 16 (d.sp - 8#64 - 8)
      obtain ⟨hr1, hw1⟩ := id hst
      have h1 := hr1.sub (dd - 32) 24 (by lia)
      have h2 := hw1.sub (dd - 32) 24 (by lia)
      rw [show d.sp - BitVec.ofNat 64 dd + BitVec.ofNat 64 (dd - 32) = d.sp - 8#64 - 8 - BitVec.ofNat 64 16 by
        rw [e16, e32]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia] at h1 h2
      exact ⟨h1, h2⟩
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
      exact Runs.done (Or.inl (Or.inl ⟨⟨GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf', kept_trans hkept hk'⟩, Satisfies.mono (any_front (by xent)) hm'⟩))
    case hret =>
      intro s' _
      simp only [clearC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ConLecheX86.F2.Prove.Walk.Range.wpS_pure fun hφ => ?_
      obtain ⟨-, -, -, -, -, htn⟩ := hφ
      rw [e16, e32]
      xrun hk stops ["ctx_back__num"]
      refine exit_runs (fun m hm => Runs.done (Or.inl (Or.inr ⟨NumSt.cleared ⟨0, c.old, c.wn, w⟩, ⟨w, hw, hmk, Or.inr ⟨htn, rfl⟩⟩, rfl, ?_, h13, h14, h15, rfl, hkept, ?_⟩)))
      · rfl
      · rw [← h14, below32 d.sp h32 hd64]
        xsep hm

theorem back_runs {k : Nat} (hk : XInfixAt code_ctx_back k) (hclr : clearC.Meets 16 (Kraken.Labels.label! "wk_clear")) (hS : WrOK t.regs.r14.toBitVec 4096) (hA : WkAcc t.regs.r14.toBitVec)
    (hwN : WrOK (t.regs.r14.toBitVec + oWn) (8 * wnWords)) (hG : NumGeom t.regs.r14.toBitVec) (hc : NumOK c) (h32 : 32 ≤ dd) (hd64 : dd < 2 ^ 64) (hal : d.sp.toNat % 16 = 8) (hst : StackAt dd d.sp)
    {s : MachineData} (hr : BkRegs t s) (hm : s.dmem ⊨ memRegion (d.sp - BitVec.ofNat 64 dd) dd ∗ (NumCells t.regs.r14.toBitVec c ∗ (doorAt t.regs.r14.toBitVec d e ∗ F))) :
    Runs (Kraken.Labels.label! "ctx_back") s (BackEnd t dd c d e F) :=
  (bkcuts t dd c d e F).runs_label (fun i => match i with
    | .entry => bk_entry hk hS hA hc.wk
    | .all => bk_all hk hS hc.wk
    | .go w => bk_go hk hclr hS hG hwN hc h32 hd64 hal hst w) .entry rfl hr hm

end

end ConLecheX86.F2.Prove.Walk.CtxBack
