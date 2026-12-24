import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Prove.Walk.WholeCall
import ConLecheX86.F2.Prove.Walk.WkOwnAt
import ConLecheX86.F2.Prove.F11.OwnWay

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Exit
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Same)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW OutcomeW)
open ConLecheX86.F2.Prove.F11 (KWalkCells)
open ConLecheX86.Prove.F7.IotaB.Leaf (Blk BlkOK)

namespace ConLecheX86.F2.Prove.F7.IotaB.Leaf

def LeafLeft (x : GoArgs) (r : Blk × NumSt) : Prop := BlkOK x.m r.1 ∧ NumOK r.2 ∧ Same x.c r.2

def LeftMem (x : GoArgs) (ra : Int64) (B S sb rsp : BitVec 64) : SepProp :=
  (rsp ↦₆₄ ra.toBitVec) ∗ (∃∗ r : Blk × NumSt, ⌜LeafLeft x r⌝ ∗ GoMem x B S sb rsp r.2 r.1)

variable [XHost]

def LeafWay (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = Kraken.Labels.label! "wk_own_full" ∧ st.data.regs.r14 = t.regs.r14 ∧ st.data.regs.r15 = t.regs.r15 ∧ st.data.df = false ∧ Kept t st.data ∧
    (st.data.dmem ⊨ LeftMem x ra t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec ∗ R)

theorem exitS_mono {E : Int64 → MachineData → Prop} {a : Int64} {s : MachineData} {M M' : DataMem → Prop} (h : ∀ m, M m → M' m) (he : ExitS E a s M') : ExitS E a s M := fun m hm => he m (h m hm)

theorem leaf_exit {x : GoArgs} {R P : SepProp} {ra : Int64} {t s : MachineData} {T : MachineState → Prop} {b : Blk} {c : NumSt} (hT : ∀ st, LeafWay x R ra t st → T st)
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hk : Kept t s) (hl : LeafLeft x (b, c))
    (hP : P ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec c b ∗ R)) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "wk_own_full") s (Satisfies P) := by
  refine exit_runs fun m hm => Runs.done (hT _ ⟨rfl, h14, h15, hdf, hk, ?_⟩)
  refine Satisfies.mono (entails_trans hP ?_) hm
  unfold LeftMem
  rw [sepConj_assoc]
  exact sepConj_mono_right (sepConj_mono_left (Entails.sepExists_right (b, c) (SepProp.pure_intro hl)))

theorem LeafWay.up {x : GoArgs} {R : SepProp} {ra ra' : Int64} {t u : MachineData} {m : DataMem} {st : MachineState} {q : Handle} {b : Blk} {c : NumSt} {S v1 : BitVec 64}
    (h : LeafWay { x with e := q, c := c, b := b } (((S + 8#64) ↦₆₄ ra.toBitVec) ∗ (S ↦₆₄ v1) ∗ R) ra' (callEntry { u with dmem := m } ra') st)
    (hS : u.regs.rsp.toBitVec = S) (hbp : u.regs.rbp.toBitVec = t.regs.rbp.toBitVec) (h14 : u.regs.r14 = t.regs.r14) (h15 : u.regs.r15 = t.regs.r15) (hk : Kept t u)
    (ht : t.regs.rsp.toBitVec = S + 8#64) (hlo : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat) (hs : Same x.c c) : LeafWay x R ra t st := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2.trans h14, h3.trans h15, h4, ⟨h5.1.trans hk.1, h5.2.1.trans hk.2.1, h5.2.2.1.trans hk.2.2.1, h5.2.2.2.trans hk.2.2.2⟩, ?_⟩
  have e14 : (callEntry { u with dmem := m } ra').regs.r14.toBitVec = t.regs.r14.toBitVec := by rw [← h14]; rfl
  have e15 : (callEntry { u with dmem := m } ra').regs.r15.toBitVec = t.regs.r15.toBitVec := by rw [← h15]; rfl
  have ebp : (callEntry { u with dmem := m } ra').regs.rbp.toBitVec = t.regs.rbp.toBitVec := by rw [← hbp]; rfl
  have ersp : (callEntry { u with dmem := m } ra').regs.rsp.toBitVec = S - 8#64 := by rw [callEntry_rsp, ← hS]; rfl
  have hr := t.regs.rsp.toBitVec.isLt
  have e1 : S = t.regs.rsp.toBitVec - 8#64 := by rw [ht]; exact (BitVec.add_sub_cancel _ _).symm
  have e2 : S - 8#64 = t.regs.rsp.toBitVec - 16#64 := by rw [e1]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have harea : memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) = memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗
      memRegion x.lo ((t.regs.rsp.toBitVec - 16#64).toNat - x.lo.toNat) := by
    have n8 : (t.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have n16 : (t.regs.rsp.toBitVec - 16#64).toNat = t.regs.rsp.toBitVec.toNat - 16 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have s1 := memRegion_split_below (lo := x.lo) (r := t.regs.rsp.toBitVec) (n := 8) (by lia)
    have s2 := memRegion_split_below (lo := x.lo) (r := t.regs.rsp.toBitVec - 8#64) (n := 8) (by lia)
    rw [show t.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 8 = t.regs.rsp.toBitVec - 16#64 by rw [← e1]; exact e2] at s2
    rw [s1, show t.regs.rsp.toBitVec.toNat - 8 = (t.regs.rsp.toBitVec - 8#64).toNat from n8.symm, s2, show (t.regs.rsp.toBitVec - 8#64).toNat - 8 = (t.regs.rsp.toBitVec - 16#64).toNat by lia]
  unfold LeftMem at h6 ⊢
  rw [e14, e15, ebp, ersp, ← ht, e2, e1] at h6
  refine Satisfies.mono ?_ h6
  have hone : (∃∗ r : Blk × NumSt, ⌜LeafLeft { x with e := q, c := c, b := b } r⌝ ∗
      GoMem { x with e := q, c := c, b := b } t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec (t.regs.rsp.toBitVec - 16#64) r.2 r.1) ∗
      (memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8) ⊢
      (∃∗ r : Blk × NumSt, ⌜LeafLeft x r⌝ ∗ GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec r.2 r.1) := by
    rw [sepExists_sepConj]
    refine Entails.sepExists_elim fun r => ?_
    rw [sepConj_assoc]
    refine Entails.pure_left fun hl => ?_
    refine Entails.sepExists_right r (entails_trans ?_ (SepProp.pure_intro (P := GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec r.2 r.1)
      (show LeafLeft x r from ⟨hl.1, hl.2.1, hs.trans hl.2.2⟩)))
    unfold GoMem
    rw [harea]
    exact Entails.of_eq (by ac_rfl)
  refine entails_trans (sepConj_mono (sepConj_mono_left (pointsTo64_memRegion _ _)) (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _)))) ?_
  refine entails_trans (Q := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((∃∗ r : Blk × NumSt, ⌜LeafLeft { x with e := q, c := c, b := b } r⌝ ∗
      GoMem { x with e := q, c := c, b := b } t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec (t.regs.rsp.toBitVec - 16#64) r.2 r.1) ∗
      (memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8)) ∗ R)) (Entails.of_eq (by ac_rfl)) ?_
  refine entails_trans (sepConj_mono_right (sepConj_mono_left hone)) (Entails.of_eq (by ac_rfl))

theorem LeafWay.tail {x : GoArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {st : MachineState} {q : Handle} {b : Blk} {c : NumSt}
    (h : LeafWay { x with e := q, c := c, b := b } R ra s st) (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec) (hsv : Kraken.X64.SysV.SavedRegs t s) (hk : Kept t s) (hs : Same x.c c) :
    LeafWay x R ra t st := by
  obtain ⟨-, hbp, -, -, h14, h15⟩ := hsv
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2.trans h14, h3.trans h15, h4, ⟨h5.1.trans hk.1, h5.2.1.trans hk.2.1, h5.2.2.1.trans hk.2.2.1, h5.2.2.2.trans hk.2.2.2⟩, ?_⟩
  unfold LeftMem at h6 ⊢
  rw [hsp, hbp, h14, h15] at h6
  refine Satisfies.mono (sepConj_mono_left (sepConj_mono_right ?_)) h6
  refine Entails.sepExists_elim fun r => Entails.pure_left fun hl => ?_
  exact Entails.sepExists_right r (SepProp.pure_intro (show LeafLeft x r from ⟨hl.1, hl.2.1, hs.trans hl.2.2⟩))

end ConLecheX86.F2.Prove.F7.IotaB.Leaf
