import ConLecheX86.Hand.Memo.WkLookCode
import ConLecheX86.F2.Prove.Walk.KeyMemo
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Hand.Kept.SlotTab ConLecheX86.Hand.Kept.WkTab
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Wn.Look
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.Wn.Key (KArgs KOut Second lookKC askKC KLookOnly KAskRuns wkOK_take)

variable [XHost]

structure Fit (x : KArgs) (w : WkSt) : Prop where
  ok : WkOK x.c.num w
  inv : Second x.Q w
  turn : w.turn = x.c.wk.turn
  mark : w.mark = x.c.wk.mark

theorem Fit.hint {x : KArgs} {w : WkSt} (h : Fit x w) (a b c : BitVec 32) {ns : List (BitVec 64)} (hn : ns.length = wkNodes) : Fit x ⟨a, w.turn, b, c, w.tab, ns, w.mark, w.acct, w.took, w.kept⟩ :=
  ⟨h.ok.hint a b c hn w.mark w.acct w.took w.kept, h.inv.hint a b c ns w.mark w.acct w.took w.kept, h.turn, h.mark⟩

structure LRegs (d : BitVec 64) (x : KArgs) (t s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - d
  saved : Kraken.X64.SysV.SavedRegs t s
  df : s.df = false
  rdx : s.regs.rdx = t.regs.rdx
  r10 : s.regs.r10.toBitVec = x.c.wk.turn.setWidth 64

structure LKeep (t s : MachineData) : Prop where
  rdi : s.regs.rdi = t.regs.rdi
  rcx : s.regs.rcx = t.regs.rcx

def Cnt (s : MachineData) : Prop := 1 ≤ s.regs.rax.toBitVec.toNat ∧ s.regs.rax.toBitVec.toNat < 2 ^ 32

def Bits (k : Nat) (s : MachineData) : Prop := k ≤ 24 ∧ s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (2 * k) - 2#32

def Ents (t s : MachineData) : Prop := s.regs.r11.toBitVec = t.regs.r14.toBitVec + 7248805888#64

def Hit (x : KArgs) (w : WkSt) (j : Nat) : Prop := aMark (aW w.tab j) = x.c.wk.turn ∧ kW w.tab j = x.key

omit [XHost] in
theorem second_hit {Q : BitVec 64 → BitVec 32 → Prop} {w : WkSt} (h : Second Q w) {p : Nat} (hp : IsSlot w.tab p) {k : BitVec 64} (hk : kW w.tab p = k) (hm : aMark (aW w.tab p) = w.turn)
    (hr : aRes (aW w.tab p) ≠ 0#32) : Q k (aRes (aW w.tab p)) := hk ▸ h p hp ⟨hm, hr⟩

def LMem (x : KArgs) (R : SepProp) (ra : Int64) (t : MachineData) (w : WkSt) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 16 ∗ (NumCells t.regs.r14.toBitVec (setWk x.c w) ∗ R)

def FMem (x : KArgs) (R : SepProp) (ra : Int64) (t : MachineData) (w : WkSt) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rcx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rdi.toBitVec) ∗
    (NumCells t.regs.r14.toBitVec (setWk x.c w) ∗ R)

variable {x : KArgs} {R : SepProp} {ra : Int64} {t : MachineData}

/-! ## The stack -/

omit [XHost] in
theorem split16 (r : BitVec 64) : memRegion (r - 16#64) 16 = memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  have h := memRegion_split (r - 16#64) 8 8 (by decide)
  rw [show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by bv_omega] at h
  exact h

omit [XHost] in
theorem unframe {w : WkSt} : FMem x R ra t w ⊢ LMem x R ra t w := by
  unfold FMem LMem
  rw [split16, sepConj_assoc]
  refine sepConj_mono_right ?_
  refine entails_trans (Entails.of_eq ?_) (sepConj_mono (pointsTo64_memRegion (t.regs.rsp.toBitVec - 16#64) t.regs.rdi.toBitVec)
    (sepConj_mono_left (pointsTo64_memRegion (t.regs.rsp.toBitVec - 8#64) t.regs.rcx.toBitVec)))
  ac_rfl

omit [XHost] in
theorem slot_reads {P F : SepProp} {S A : BitVec 64} {w : WkSt} {j : Nat} (hP : P ⊢ WkCells S w ∗ F) (hj : IsSlot w.tab j) (hA : A = slotA S j) :
    MemRd (Satisfies P) (A + 12#64) .W32 (aMark (aW w.tab j)) ∧ MemRd (Satisfies P) A .W64 (kW w.tab j) ∧ MemRd (Satisfies P) (A + 4#64) .W32 (aMark (kW w.tab j)) ∧
      MemRd (Satisfies P) (A + 8#64) .W32 (aRes (aW w.tab j)) := by
  subst hA
  rw [wkCells_open S hj, off_ans S j] at hP
  have hk : P ⊢ (slotA S j ↦₆₄* [kW w.tab j]) ∗ (((slotA S j + 8#64) ↦₆₄ aW w.tab j) ∗ wkRest S w j ∗ F) :=
    entails_trans hP (Entails.of_eq (by rw [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]; unfold slotA; ac_rfl))
  have ha : P ⊢ ((slotA S j + 8#64) ↦₆₄* [aW w.tab j]) ∗ ((slotA S j ↦₆₄ kW w.tab j) ∗ wkRest S w j ∗ F) :=
    entails_trans hP (Entails.of_eq (by rw [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]; unfold slotA; ac_rfl))
  have r1 := MemRd.of_words64_word (o := 4) (w := .W32) (j := 0) ha (by decide) (by simp)
  have r2 := MemRd.of_words64_word (o := 0) (w := .W64) (j := 0) hk (by decide) (by simp)
  have r3 := MemRd.of_words64_word (o := 4) (w := .W32) (j := 0) hk (by decide) (by simp)
  have r4 := MemRd.of_words64_word (o := 0) (w := .W32) (j := 0) ha (by decide) (by simp)
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at r1 r2 r3 r4
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at r2 r4
  rw [BitVec.add_assoc (slotA S j)] at r1
  exact ⟨r1, by simpa using r2, r3, by simpa [aRes] using r4⟩

theorem slot_oks {S A : BitVec 64} {j : Nat} (hW : WkAcc S) (hj : WkPlace j) (hA : A = slotA S j) :
    RdOK A 8 ∧ RdOK (A + 4#64) 4 ∧ RdOK (A + 8#64) 4 ∧ RdOK (A + 12#64) 4 := by
  subst hA
  obtain ⟨h1, h2⟩ := hW.slot hj
  rw [off_ans S j] at h2
  have h3 := h1.sub 4 4 (by decide)
  have h4 := h2.sub 0 4 (by decide)
  have h5 := h2.sub 4 4 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h4
  rw [BitVec.add_assoc (S + wkOff j * 8#64 + 278921216#64)] at h5
  exact ⟨RdOK.of_wr h1, RdOK.of_wr h3, RdOK.of_wr h4, RdOK.of_wr h5⟩

omit [XHost] in
theorem nd_addr (S : BitVec 64) (m : Nat) : ndA S m = S + oNd + BitVec.ofNat 64 (8 * (m / 2)) + BitVec.ofNat 64 (4 * (m % 2)) := by
  unfold ndA
  exact (shift (S + oNd) (by omega)).symm

omit [XHost] in
theorem nd_read {P F : SepProp} {S : BitVec 64} {ns : List (BitVec 64)} {m : Nat} (hP : P ⊢ ((S + oNd) ↦₆₄* ns) ∗ F) (hm : m < 2 * ns.length) :
    ∃ v : BitVec 32, MemRd (Satisfies P) (ndA S m) .W32 v := by
  rw [nd_addr]
  exact ⟨_, MemRd.of_words64_word (o := 4 * (m % 2)) (w := .W32) (j := m / 2) hP (by show 4 * (m % 2) + 4 ≤ 8; omega) (by omega)⟩

def ndPut (ns : List (BitVec 64)) (m : Nat) (v : BitVec 32) : List (BitVec 64) := ns.set (m / 2) (putW (ns.getD (m / 2) 0#64) (4 * (m % 2)) .W32 v)

omit [XHost] in
theorem length_ndPut (ns : List (BitVec 64)) (m : Nat) (v : BitVec 32) : (ndPut ns m v).length = ns.length := List.length_set

omit [XHost] in
theorem nd_write {P F : SepProp} {S : BitVec 64} {ns : List (BitVec 64)} {m : Nat} {v : BitVec 32} (hP : P ⊢ ((S + oNd) ↦₆₄* ns) ∗ F) (hm : m < 2 * ns.length) :
    MemWr (Satisfies P) (ndA S m) .W32 v (Satisfies (((S + oNd) ↦₆₄* ndPut ns m v) ∗ F)) := by
  rw [nd_addr]
  exact MemWr.of_words64_word (o := 4 * (m % 2)) (w := .W32) (j := m / 2) (v := v) hP (by show 4 * (m % 2) + 4 ≤ 8; omega) (by omega)

omit [XHost] in
theorem nd_write8 {P F : SepProp} {S : BitVec 64} {ns : List (BitVec 64)} {i : Nat} {v : BitVec 64} (hP : P ⊢ ((S + oNd) ↦₆₄* ns) ∗ F) (hi : i < ns.length) :
    MemWr (Satisfies P) (S + oNd + BitVec.ofNat 64 (8 * i)) .W64 v (Satisfies (((S + oNd) ↦₆₄* ns.set i v) ∗ F)) := MemWr.of_words64_word64 (j := i) (v := v) hP hi

theorem nd_ok {S : BitVec 64} {m : Nat} (hW : WkAcc S) (hm : m < 2 * wkNodes) : WrOK (ndA S m) 4 := by
  have h := hW.2.2.sub (4 * m) 4 (by omega)
  exact h

theorem nd_ok8 {S : BitVec 64} {i : Nat} (hW : WkAcc S) (hi : i < wkNodes) : WrOK (S + oNd + BitVec.ofNat 64 (8 * i)) 8 := hW.2.2.sub (8 * i) 8 (by omega)

def FRest (x : KArgs) (R : SepProp) (ra : Int64) (t : MachineData) (w : WkSt) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rcx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rdi.toBitVec) ∗
    (((t.regs.r14.toBitVec + 3640#64) ↦₃₂ numW x.c.num) ∗ ((t.regs.r14.toBitVec + 3644#64) ↦₃₂ numW x.c.old) ∗ ((t.regs.r14.toBitVec + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗
      ((t.regs.r14.toBitVec + oWn) ↦₆₄* x.c.wn)) ∗
    (((t.regs.r14.toBitVec + 3896#64) ↦₃₂ w.tree) ∗ ((t.regs.r14.toBitVec + 3900#64) ↦₃₂ w.turn) ∗ ((t.regs.r14.toBitVec + 96#64) ↦₆₄ w.mark) ∗ ((t.regs.r14.toBitVec + 3936#64) ↦₆₄ w.acct) ∗ ((t.regs.r14.toBitVec + 3944#64) ↦₆₄ w.took) ∗ ((t.regs.r14.toBitVec + 3912#64) ↦₃₂ w.kept) ∗
      ((t.regs.r14.toBitVec + 3904#64) ↦₃₂ w.ser) ∗ ((t.regs.r14.toBitVec + 3908#64) ↦₃₂ w.ents)) ∗
    (((t.regs.r14.toBitVec + oWk1) ↦₆₄* w.tab.take (2 * wkFront)) ∗ ((t.regs.r14.toBitVec + oWk) ↦₆₄* w.tab.drop (2 * wkFront))) ∗ R

omit [XHost] in
theorem fmem_nodes (w : WkSt) : FMem x R ra t w = ((t.regs.r14.toBitVec + oNd) ↦₆₄* w.nodes) ∗ FRest x R ra t w := by
  simp only [FMem, FRest, NumCells, WkCells, wkHints, setWk]
  ac_rfl

theorem addr_one {regs : Reg64s} {r i : Reg64} {d : Int64} : AddrEq regs ⟨some (.reg r), some ⟨i, .W8⟩, .int64 d⟩ (regs.get64 r + regs.get64 i + d.toBitVec) := by
  have h := AddrEq.base_idx_disp (regs := regs) (r := r) (i := i) (sc := .W8) (d := d)
  rw [show BitVec.ofNat 64 Width.W8.bytes = 1#64 from rfl, BitVec.mul_one] at h
  exact h

omit [XHost] in
theorem lregs0 (hdf : t.df = false) : ∀ st : MachineData, st.regs.rsp = t.regs.rsp → Kraken.X64.SysV.SavedRegs t st → st.df = t.df → st.regs.rdx = t.regs.rdx →
    st.regs.r10.toBitVec = x.c.wk.turn.setWidth 64 → LRegs 0#64 x t st :=
  fun st h1 h2 h3 h4 h5 => ⟨by rw [h1, BitVec.sub_zero], h2, h3.trans hdf, h4, h5⟩

omit [XHost] in
theorem LRegs.next {d d' : BitVec 64} {s st : MachineData} (h : LRegs d x t s) (h1 : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec - d') (h2 : Kraken.X64.SysV.SavedRegs s st)
    (h3 : st.df = s.df) (h4 : st.regs.rdx = s.regs.rdx) (h5 : st.regs.r10 = s.regs.r10) : LRegs d' x t st := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h2
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := h.saved
  exact ⟨h1, ⟨g1.trans f1, g2.trans f2, g3.trans f3, g4.trans f4, g5.trans f5, g6.trans f6⟩, h3.trans h.df, h4.trans h.rdx, by rw [h5]; exact h.r10⟩

omit [XHost] in
theorem rsp_eq {s : MachineData} (h : LRegs 0#64 x t s) : s.regs.rsp = t.regs.rsp := by
  have h1 := h.rsp
  rw [BitVec.sub_zero] at h1
  cases hs : s.regs.rsp; cases ht : t.regs.rsp
  rw [hs, ht] at h1
  exact congrArg _ h1

omit [XHost] in
theorem popped {s : MachineData} (hL : LRegs 16#64 x t s) : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec ∧ t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 8#64 ∧
    s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec - 0#64 := by
  have h := hL.rsp
  refine ⟨h.symm, ?_, ?_⟩ <;> rw [h] <;> bv_omega

omit [XHost] in
theorem mask_first (v : BitVec 32) : ∃ j, j < 16384 ∧ BitVec.setWidth 64 (v &&& 262128#32) = BitVec.ofNat 64 (16 * j) := by
  have hv : (v &&& 262128#32).toNat = 16 * (v.toNat / 16 % 16384) := by
    rw [BitVec.toNat_and, show (262128#32 : BitVec 32).toNat = (2 ^ 14 - 1) <<< 4 by decide, ConLecheX86.Prove.Store.and_mask]
    omega
  refine ⟨v.toNat / 16 % 16384, Nat.mod_lt _ (by decide), ?_⟩
  rw [← hv, BitVec.ofNat_toNat]

omit [XHost] in
theorem mask_entry (v : BitVec 32) : ∃ e, e < 8388608 ∧ BitVec.setWidth 64 (v &&& 8388607#32) <<< 4 = BitVec.ofNat 64 (16 * e) := by
  have hv : (v &&& 8388607#32).toNat < 8388608 := by rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  refine ⟨_, hv, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

omit [XHost] in
theorem begin_addr (S : BitVec 64) : S + 7248805888#64 + 18446744073575331840#64 = ndA S 131072 ∧ S + 7248805888#64 + 18446744073575331844#64 = ndA S 131073 := by
  unfold ndA oNd
  constructor <;> bv_omega

abbrev cntSt (w : WkSt) (v : BitVec 32) : WkSt := ⟨w.tree, w.turn, w.ser, v, w.tab, w.nodes, w.mark, w.acct, w.took, w.kept⟩

omit [XHost] in
theorem cnt_open (w : WkSt) (ns : List (BitVec 64)) : ∃ Z, ∀ v : BitVec 32,
    (((t.regs.r14.toBitVec + oNd) ↦₆₄* ns) ∗ FRest x R ra t (cntSt w v)) = ((t.regs.r14.toBitVec + 3908#64) ↦₃₂ v) ∗ Z := by
  refine ⟨((t.regs.r14.toBitVec + oNd) ↦₆₄* ns) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rcx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rdi.toBitVec) ∗
    (((t.regs.r14.toBitVec + 3640#64) ↦₃₂ numW x.c.num) ∗ ((t.regs.r14.toBitVec + 3644#64) ↦₃₂ numW x.c.old) ∗ ((t.regs.r14.toBitVec + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗
      ((t.regs.r14.toBitVec + oWn) ↦₆₄* x.c.wn)) ∗
    (((t.regs.r14.toBitVec + 3896#64) ↦₃₂ w.tree) ∗ ((t.regs.r14.toBitVec + 3900#64) ↦₃₂ w.turn) ∗ ((t.regs.r14.toBitVec + 96#64) ↦₆₄ w.mark) ∗ ((t.regs.r14.toBitVec + 3936#64) ↦₆₄ w.acct) ∗
      ((t.regs.r14.toBitVec + 3944#64) ↦₆₄ w.took) ∗ ((t.regs.r14.toBitVec + 3912#64) ↦₃₂ w.kept) ∗ ((t.regs.r14.toBitVec + 3904#64) ↦₃₂ w.ser)) ∗
    (((t.regs.r14.toBitVec + oWk1) ↦₆₄* w.tab.take (2 * wkFront)) ∗ ((t.regs.r14.toBitVec + oWk) ↦₆₄* w.tab.drop (2 * wkFront))) ∗ R, fun v => ?_⟩
  simp only [FRest]
  ac_rfl

omit [XHost] in
theorem cnt_read {S : BitVec 64} (w : WkSt) (ns : List (BitVec 64)) (hS : S = t.regs.r14.toBitVec) :
    MemRd (Satisfies (((t.regs.r14.toBitVec + oNd) ↦₆₄* ns) ∗ FRest x R ra t w)) (S + 3908#64) .W32 w.ents := by
  obtain ⟨Z, e⟩ := cnt_open (x := x) (R := R) (ra := ra) (t := t) w ns
  subst hS
  exact MemRd.of_pts32 (Entails.of_eq (e w.ents))

omit [XHost] in
theorem cnt_put {S : BitVec 64} (w : WkSt) (ns : List (BitVec 64)) (v : BitVec 32) (hS : S = t.regs.r14.toBitVec) :
    MemWr (Satisfies (((t.regs.r14.toBitVec + oNd) ↦₆₄* ns) ∗ FRest x R ra t w)) (S + 3908#64) .W32 v (Satisfies (((t.regs.r14.toBitVec + oNd) ↦₆₄* ns) ∗ FRest x R ra t (cntSt w v))) := by
  obtain ⟨Z, e⟩ := cnt_open (x := x) (R := R) (ra := ra) (t := t) w ns
  subst hS
  rw [e v]
  exact MemWr.of_pts32 (Entails.of_eq (e w.ents))

omit [XHost] in
theorem root_addr (S h : BitVec 64) : ∃ i, i < 65536 ∧ S + 7248805888#64 + h >>> 48 * 8#64 - 134744064#64 = ndA S (2 * i) ∧ ndA S (2 * i) + 4#64 = ndA S (2 * i + 1) := by
  have hi : (h >>> 48).toNat < 65536 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := h.isLt; omega
  have h8 : h >>> 48 * 8#64 = BitVec.ofNat 64 (4 * (2 * (h >>> 48).toNat)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat, show 4 * (2 * (h >>> 48).toNat) = (h >>> 48).toNat * 8 by omega]
  refine ⟨_, hi, ?_, ?_⟩
  · rw [h8]
    unfold ndA oNd
    generalize BitVec.ofNat 64 (4 * (2 * (h >>> 48).toNat)) = a
    bv_omega
  · unfold ndA
    rw [show 4 * (2 * (h >>> 48).toNat + 1) = 4 * (2 * (h >>> 48).toNat) + 4 by omega]
    exact shift (S + oNd) rfl

omit [XHost] in
theorem kids_addr (S : BitVec 64) {e : Nat} (he : e < 8388608) : 65536 + 2 * e + 1 < wkNodes ∧
    S + 7248805888#64 + BitVec.ofNat 64 (16 * e) + 18446744073575331840#64 = S + oNd + BitVec.ofNat 64 (8 * (65536 + 2 * e)) ∧
    S + 7248805888#64 + BitVec.ofNat 64 (16 * e) + 18446744073575331848#64 = S + oNd + BitVec.ofNat 64 (8 * (65536 + 2 * e + 1)) := by
  refine ⟨by unfold wkNodes; omega, ?_, ?_⟩
  · rw [show 8 * (65536 + 2 * e) = 524288 + 16 * e by omega, ← BitVec.ofNat_add_ofNat 524288]
    unfold oNd
    generalize BitVec.ofNat 64 (16 * e) = a
    bv_omega
  · rw [show 8 * (65536 + 2 * e + 1) = 524296 + 16 * e by omega, ← BitVec.ofNat_add_ofNat 524296]
    unfold oNd
    generalize BitVec.ofNat 64 (16 * e) = a
    bv_omega

omit [XHost] in
theorem child_addr (S : BitVec 64) {e : Nat} (he : e < 8388608) (b : BitVec 32) (hb : b.toNat < 4) :
    131072 + 4 * e + b.toNat < 2 * wkNodes ∧
      S + 7248805888#64 + (BitVec.ofNat 64 (16 * e) + BitVec.setWidth 64 b * 4#64) + 18446744073575331840#64 = ndA S (131072 + 4 * e + b.toNat) := by
  refine ⟨by unfold wkNodes; omega, ?_⟩
  have h1 : BitVec.setWidth 64 b * 4#64 = BitVec.ofNat 64 (4 * b.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, show (4#64 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat]; omega
  rw [h1, BitVec.ofNat_add_ofNat]
  unfold ndA oNd
  rw [show 4 * (131072 + 4 * e + b.toNat) = 524288 + (16 * e + 4 * b.toNat) by omega, ← BitVec.ofNat_add_ofNat 524288]
  generalize BitVec.ofNat 64 (16 * e + 4 * b.toNat) = a
  bv_omega

def askPC : Contract PArgs :=
  { lookPC with
    post := fun x t _ => NumCells t.regs.r14.toBitVec x.c
    res := fun x t s => (s.regs.rax.toBitVec ≠ 0#64 → ∃ r : BitVec 32, s.regs.rax.toBitVec = r.setWidth 64 ∧ x.P x.e x.d r) ∧
      s.regs.rcx = t.regs.rcx ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rdx = t.regs.rdx }

def PAskRuns : Prop :=
  ∀ (x : PArgs) (R : SepProp) (ra : Int64) (t : MachineData), askPC.args x t.noMem → askPC.acc x t.noMem → t.df = false → StackOK 16 t →
    (t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 16 ∗ (NumCells t.regs.r14.toBitVec x.c ∗ R)) →
      Runs (Kraken.Labels.label! "wk_ask") t (askPC.Outcome 16 x R ra t)

def PArgs.byKey (x : PArgs) : KArgs := ⟨fun k r => ∀ e d, k = keyN e d x.c.num → e < 2 ^ 32 → d < satLbr → x.P e d r, keyN x.e x.d x.c.num, x.c⟩

omit [XHost] in
theorem second_of {P : Nat → Nat → BitVec 32 → Prop} {N : Nat} {w : WkSt} (h : PInv P N w) : Second (fun k r => ∀ e d, k = keyN e d N → e < 2 ^ 32 → d < satLbr → P e d r) w :=
  fun p hp hc e d hk he hd => h p hp e d hk he hd hc

theorem PArgs.byKey_args {x : PArgs} {t : MachineData} (h : lookPC.args x t) : lookKC.args x.byKey t := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, second_of h3, keyLe_keyN h4 h5 h2 h1.num, h6⟩

theorem pLookRuns_of (h : KLookOnly) : PLookRuns := by
  intro x R ra t hargs hacc hdf hstk hmem
  obtain ⟨-, -, -, he, hd, -⟩ := id hargs
  refine Runs.mono (h x.byKey R ra t (PArgs.byKey_args hargs) hacc hdf hstk hmem) (fun st ho => ?_)
  rcases ho with ⟨h1, ⟨h2, h3, h4, h5⟩, h6, h7⟩ | ⟨h1, -⟩
  · refine Or.inl ⟨h1, ⟨h2, h3, h4, ?_⟩, h6, h7⟩
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Satisfies.mono (sepConj_mono_left ?_) h) h) h5
    refine sepExists_elim (fun w => SepProp.pure_elim (fun ho => ?_))
    have ho' : POut x t.noMem st.data.noMem w := ⟨ho.ok, fun p hp e d hk he hd hc => ho.inv p hp hc e d hk he hd, fun h => (ho.hit h).imp fun r hr => ⟨hr.1, hr.2 _ _ rfl he hd⟩, ho.mark, ho.place⟩
    refine entails_trans (SepProp.pure_intro ho') ?_
    exact sepExists_intro (P := fun w' => ⌜POut x t.noMem st.data.noMem w'⌝ ∗ NumCells t.regs.r14.toBitVec (setWk x.c w')) w
  · exact h1.elim

theorem pAskRuns_of (h : KAskRuns) : PAskRuns := by
  intro x R ra t hargs hacc hdf hstk hmem
  obtain ⟨-, -, -, he, hd, -⟩ := id hargs
  refine Runs.mono (h x.byKey R ra t (PArgs.byKey_args hargs) hacc hdf hstk hmem) (fun st ho => ?_)
  rcases ho with ⟨h1, h2, h3, ⟨g1, g2⟩⟩ | ⟨h1, -⟩
  · exact Or.inl ⟨h1, h2, h3, ⟨fun h => (g1 h).imp fun r hr => ⟨hr.1, hr.2 _ _ rfl he hd⟩, g2⟩⟩
  · exact h1.elim

end ConLecheX86.F2.Prove.Walk.Wn.Look
