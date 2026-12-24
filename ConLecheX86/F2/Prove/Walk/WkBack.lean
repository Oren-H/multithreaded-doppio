import ConLecheX86.F2.Prove.Walk.WnC
import ConLecheX86.F2.Prove.Walk.KeyMemo
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.F2.Prove.Walk.WkBackCode
import ConLecheX86.Hand.Kept.DoorCells
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Hand.Kept.WkTab

namespace ConLecheX86.F2.Prove.Walk.Wn
open ConLecheX86.F2.Prove.Walk.WkBackCode

def doorAt (S : BitVec 64) (d : DoorW) (e : BitVec 32) : SepProp := doorWords S d ∗ ((S + 4020#64) ↦₃₂ e)

structure Backed (c c' : NumSt) : Prop where
  num : c'.num = nextNum c.num
  one : 1 ≤ c'.num
  ok : NumOK c'
  old : c'.old < c'.num
  mark : c'.wk.mark = c.wk.mark ∨ c'.wk.mark = 3#64
  inv : ∀ (q : Rest) (args : Array Handle) (n B : Nat) (st : Store), NInvQ q args n B st c'.num c'.wn
  wk : ∀ (q : Rest) (args : Array Handle) (n B : Nat) (st : Store), WkInv q args n B st c'.num c'.wk

theorem Backed.raise {c : NumSt} (h : NumOK c) (hN : c.num + 1 < 2 ^ 16) {w : WkSt} (hw : WkOK c.num w) (hm : w.mark = c.wk.mark ∨ w.mark = 3#64) : Backed c ⟨c.num + 1, c.old, c.wn, w⟩ :=
  ⟨by unfold nextNum; rw [ite_eq_left hN], Nat.le_add_left _ _, ⟨hN, Nat.le_succ_of_le h.old, h.len, h.fresh.mono (Nat.le_succ _), hw.mono (Nat.le_succ _)⟩, Nat.lt_succ_of_le h.old, hm,
    fun _ _ _ _ _ => h.fresh.startQ hN, fun _ _ _ _ _ => WkInv.start hw hN⟩

theorem Backed.turn {c : NumSt} (hN : ¬ c.num + 1 < 2 ^ 16) {w : WkSt} (hw : WkOK c.num w) (hm : w.mark = c.wk.mark ∨ w.mark = 3#64) {n o : Nat} {wn : List (BitVec 64)} (ht : w.turn.toNat + 1 < 2 ^ 32) :
    Backed c (NumSt.cleared ⟨n, o, wn, w⟩) := by
  have h0 : WkOK 0 (NumSt.cleared ⟨n, o, wn, w⟩).wk := wk_cleared (c := ⟨n, o, wn, w⟩) hw ht 0
  exact ⟨by unfold nextNum; rw [ite_eq_right hN]; rfl, Nat.le_refl _, NumOK.cleared (c := ⟨n, o, wn, w⟩) hw ht, Nat.one_pos, hm, fun _ _ _ _ _ => (NFresh.zero 0 _).startQ (by decide), fun _ _ _ _ _ => WkInv.start h0 (by decide)⟩

variable [XHost]

def BackEnd (S B : BitVec 64) (dd : Nat) (c : NumSt) (d : DoorW) (e : BitVec 32) (F : SepProp) (st : MachineState) : Prop :=
  (st.pc = Kraken.Labels.label! "cl_exhausted" ∧ st.data.regs.r14.toBitVec = S ∧ st.data.regs.r15.toBitVec = B ∧ st.data.df = false ∧ st.data.dmem ⊨ anyHeap ∗ (doorAt S d e ∗ F)) ∨
    ∃ c', Backed c c' ∧ e.toNat ≤ 1 ∧ st.pc = Kraken.Labels.label! "wk_back__num" ∧ st.data.regs.rsp.toBitVec = d.sp ∧ st.data.regs.r13.toBitVec = BitVec.setWidth 64 (numW c.num) ∧
      st.data.regs.r14.toBitVec = S ∧ st.data.regs.r15.toBitVec = B ∧ st.data.df = false ∧ st.data.dmem ⊨ memRegion (d.sp - BitVec.ofNat 64 dd) dd ∗ (NumCells S c' ∗ (doorAt S d e ∗ F))

inductive BkCut | entry | all | go (w : WkSt)

def bkcuts (S B : BitVec 64) (dd : Nat) (c : NumSt) (d : DoorW) (e : BitVec 32) (F : SepProp) : Cuts BkCut where
  lab | .entry => "wk_back" | .all => "wk_back__all" | .go _ => "wk_back__go"
  pre
    | .entry => fun s => s.regs.r14.toBitVec = S ∧ s.regs.r15.toBitVec = B ∧ s.df = false
    | .all => fun s => s.regs.r14.toBitVec = S ∧ s.regs.r15.toBitVec = B ∧ s.df = false ∧ e.toNat ≤ 1
    | .go w => fun s => s.regs.r14.toBitVec = S ∧ s.regs.r15.toBitVec = B ∧ s.df = false ∧ e.toNat ≤ 1 ∧ WkOK c.num w ∧ (w.mark = c.wk.mark ∨ w.mark = 3#64)
  mem
    | .go w => fun _ => Satisfies (memRegion (d.sp - BitVec.ofNat 64 dd) dd ∗ (NumCells S ⟨c.num, c.old, c.wn, w⟩ ∗ (doorAt S d e ∗ F)))
    | _ => fun _ => Satisfies (memRegion (d.sp - BitVec.ofNat 64 dd) dd ∗ (NumCells S c ∗ (doorAt S d e ∗ F)))
  meas
    | .entry => fun _ => 2
    | .all => fun _ => 1
    | .go _ => fun _ => 0

omit [XHost] in
theorem env_le {e : BitVec 32} (h : (1#32).ult e = false) : e.toNat ≤ 1 := by
  simp only [BitVec.ult, decide_eq_false_iff_not] at h
  exact Nat.le_of_not_lt h

section
variable {S B : BitVec 64} {dd : Nat} {c : NumSt} {d : DoorW} {e : BitVec 32} {F : SepProp}

set_option maxHeartbeats 4000000 in
theorem bk_entry {k : Nat} (hk : XInfixAt code_wk_back k) (hS : WrOK S 4096) (hA : WkAcc S) (hw : WkOK c.num c.wk) : (bkcuts S B dd c d e F).Region (BackEnd S B dd c d e F) .entry := by
  xenter hk
  obtain ⟨rfl, h15, hdf⟩ := hpre
  have hn := hw.nlen
  have hrN : RdOK (s.regs.r14.toBitVec + 7114586112#64) 8 := by
    have h := (RdOK.of_wr hA.2.2).sub (65536 * 8) 8 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  have o1 : (s.regs.r14.toBitVec + 7114586112#64 - (s.regs.r14.toBitVec + oNd)).toNat = 524288 := by unfold oNd; bv_omega
  have b1 : 524288 / 8 < c.wk.nodes.length := by rw [hn]; decide
  simp only [NumCells, WkCells, wkHints, doorAt, doorWords]
  generalize hD : s.regs.r14.toBitVec + oNd = D at o1 ⊢
  have hF : ∀ {P X : SepProp}, (P ⊢ (doorAt s.regs.r14.toBitVec d e ∗ F) ∗ X) → (P ⊢ anyHeap ∗ (doorAt s.regs.r14.toBitVec d e ∗ F)) := fun h => entails_trans h (entails_trans (Entails.of_eq (sepConj_comm _ _)) (sepConj_mono_left (entails_anyHeap _)))
  xrun hk
  all_goals first
    | (xcut .all
       · exact ⟨rfl, h15, hdf, env_le (by with_reducible assumption)⟩
       · show Satisfies (memRegion (d.sp - BitVec.ofNat 64 dd) dd ∗ (NumCells s.regs.r14.toBitVec c ∗ (doorAt s.regs.r14.toBitVec d e ∗ F))) _
         simp only [NumCells, WkCells, wkHints, doorAt, doorWords]
         rw [hD]
         xsep hm)
    | (xcut (.go { c.wk with ents := BitVec.setWidth 32 (c.wk.nodes.getD ((s.regs.r14.toBitVec + 7114586112#64 - D).toNat / 8) 0#64) + 524288#32 })
       · exact ⟨rfl, h15, hdf, env_le (by with_reducible assumption), hw.hint _ _ _ hn _ _ _ _, Or.inl rfl⟩
       · show Satisfies (memRegion (d.sp - BitVec.ofNat 64 dd) dd ∗ (NumCells s.regs.r14.toBitVec
           ⟨c.num, c.old, c.wn, { c.wk with ents := BitVec.setWidth 32 (c.wk.nodes.getD ((s.regs.r14.toBitVec + 7114586112#64 - D).toNat / 8) 0#64) + 524288#32 }⟩ ∗ (doorAt s.regs.r14.toBitVec d e ∗ F))) _
         simp only [NumCells, WkCells, wkHints, doorAt, doorWords]
         rw [hD]
         xsep hm)
    | (xend
       exact Or.inl ⟨rfl, rfl, h15, hdf, Satisfies.mono (hF (X := memRegion (d.sp - BitVec.ofNat 64 dd) dd ∗ NumCells s.regs.r14.toBitVec c) (by simp only [NumCells, WkCells, wkHints, doorAt, doorWords]; rw [hD]; xent)) hm⟩)

set_option maxHeartbeats 4000000 in
theorem bk_all {k : Nat} (hk : XInfixAt code_wk_back k) (hS : WrOK S 4096) (hw : WkOK c.num c.wk) : (bkcuts S B dd c d e F).Region (BackEnd S B dd c d e F) .all := by
  xenter hk
  obtain ⟨rfl, h15, hdf, he⟩ := hpre
  simp only [NumCells, WkCells, wkHints, doorAt, doorWords]
  xrun hk
  xcut (.go { c.wk with ents := 0#32, mark := 3#64 })
  · exact ⟨rfl, h15, hdf, he, hw.hint _ _ _ hw.nlen _ _ _ _, Or.inr trivial⟩
  · show Satisfies (memRegion (d.sp - BitVec.ofNat 64 dd) dd ∗ (NumCells s.regs.r14.toBitVec ⟨c.num, c.old, c.wn, { c.wk with ents := 0#32, mark := 3#64 }⟩ ∗ (doorAt s.regs.r14.toBitVec d e ∗ F))) _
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
theorem bk_go {k : Nat} (hk : XInfixAt code_wk_back k) (hcl : clearC.Meets 16 (Kraken.Labels.label! "wk_clear")) (hS : WrOK S 4096) (hT : WrOK (S + oWn) (8 * wnWords)) (hg : NumGeom S) (hc : NumOK c)
    (h32 : 32 ≤ dd) (hdd : dd < 2 ^ 64) (hal : d.sp.toNat % 16 = 8) (hstk : StackAt dd d.sp) (w : WkSt) : (bkcuts S B dd c d e F).Region (BackEnd S B dd c d e F) (.go w) := by
  xenter hk
  obtain ⟨rfl, h15, hdf, he, hw, hm1⟩ := hpre
  simp only [NumCells, WkCells, wkHints, doorAt, doorWords]
  xrun hk stops ["wk_back__num"]
  ·
    have hlt := Key.raise_lt hc.num (by with_reducible assumption)
    refine exit_runs (fun m hm => Runs.done (Or.inl (Or.inr ⟨⟨c.num + 1, c.old, c.wn, w⟩, Backed.raise hc hlt hw hm1, he, rfl, rfl, rfl, rfl, h15, hdf, ?_⟩)))
    simp only [NumCells, WkCells, wkHints, doorAt, doorWords]
    rw [← word_next hlt]
    xsep hm
  ·
    have hge := Key.raise_ge hc.num (by with_reducible assumption)
    rw [below32 d.sp h32 hdd, word_turn hc.num hge]
    have e16 : d.sp - 8#64 - 8 = d.sp - 16#64 := by rw [BitVec.sub_sub]; rfl
    have e32 : d.sp - 16#64 - BitVec.ofNat 64 16 = d.sp - 32#64 := by rw [BitVec.sub_sub]; rfl
    xcallHe hcl with (⟨0, c.old, c.wn, w⟩ : NumSt) (frame := Fw)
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
    case hargs => exact ⟨hc.len, hg⟩
    case hacc => exact ⟨hS, hT⟩
    case hstk =>
      show StackAt 16 (d.sp - 8#64 - 8)
      obtain ⟨hr1, hw1⟩ := id hstk
      have h1 := hr1.sub (dd - 32) 24 (by lia)
      have h2 := hw1.sub (dd - 32) 24 (by lia)
      rw [show d.sp - BitVec.ofNat 64 dd + BitVec.ofNat 64 (dd - 32) = d.sp - 8#64 - 8 - BitVec.ofNat 64 16 by
        rw [e16, e32]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia] at h1 h2
      exact ⟨h1, h2⟩
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨rfl, h14', h15', hdf', -⟩ := hends
      have hF : ∀ {P X : SepProp}, (P ⊢ (doorAt s.regs.r14.toBitVec d e ∗ F) ∗ X) → (P ⊢ anyHeap ∗ (doorAt s.regs.r14.toBitVec d e ∗ F)) := fun h => entails_trans h (entails_trans (Entails.of_eq (sepConj_comm _ _)) (sepConj_mono_left (entails_anyHeap _)))
      exact Runs.done (Or.inl (Or.inl ⟨rfl, congrArg UInt64.toBitVec h14', (congrArg UInt64.toBitVec h15').trans h15, hdf', Satisfies.mono (hF (by xent)) hm'⟩))
    case hret =>
      intro s' _
      simp only [clearC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ConLecheX86.F2.Prove.Walk.Range.wpS_pure fun hφ => ?_
      obtain ⟨-, -, -, -, -, htn⟩ := hφ
      rw [e16, e32]
      xrun hk stops ["wk_back__num"]
      refine exit_runs (fun m hm => Runs.done (Or.inl (Or.inr ⟨NumSt.cleared ⟨0, c.old, c.wn, w⟩, Backed.turn hge hw hm1 htn, he, rfl, rfl, rfl, rfl, h15, rfl, ?_⟩)))
      rw [below32 d.sp h32 hdd]
      xsep hm

theorem back_runs {k : Nat} (hk : XInfixAt code_wk_back k) (hcl : clearC.Meets 16 (Kraken.Labels.label! "wk_clear")) (hS : WrOK S 4096) (hA : WkAcc S) (hT : WrOK (S + oWn) (8 * wnWords)) (hg : NumGeom S)
    (hc : NumOK c) (h32 : 32 ≤ dd) (hdd : dd < 2 ^ 64) (hal : d.sp.toNat % 16 = 8) (hstk : StackAt dd d.sp) {s : MachineData} (h14 : s.regs.r14.toBitVec = S) (h15 : s.regs.r15.toBitVec = B)
    (hdf : s.df = false) (hm : s.dmem ⊨ memRegion (d.sp - BitVec.ofNat 64 dd) dd ∗ (NumCells S c ∗ (doorAt S d e ∗ F))) :
    Runs (Kraken.Labels.label! "wk_back") s (BackEnd S B dd c d e F) :=
  (bkcuts S B dd c d e F).runs_label (fun i => match i with
    | .entry => bk_entry hk hS hA hc.wk
    | .all => bk_all hk hS hc.wk
    | .go w => bk_go hk hcl hS hT hg hc h32 hdd hal hstk w) .entry rfl ⟨h14, h15, hdf⟩ hm

end

end ConLecheX86.F2.Prove.Walk.Wn
