import ConLecheX86Text.Version14
import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import ConLecheX86.Isa.Bits
import Kraken.X64.Parser
import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.F9.LpRO
import ConLecheX86.Prove.F9.LpSpec
import ConLecheX86.Hand.Prove.Lpu2.SubsetC
import ConLecheX86.Hand.Prove.Lpu2.Code

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F9.Lp (PsOK names words32RO_split0 words32RO_splitB1)
open ConLecheX86.Hand.Prove.Lpu.Sub (DictAt MaskIn)

namespace ConLecheX86.Hand.Prove.Lpu2.Sub

open ConLecheX86.Hand.Prove.Lpu2.Code (codeSub)
open ConLecheX86.Hand.Lp (DictOK)

/-! ## The bits of a mask word -/

theorem getLsbD_one_shl {j i : Nat} (hj : j < 64) : (1#64 <<< j).getLsbD i = decide (i = j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  omega

theorem bit_xor_one_shl {r : BitVec 64} {j : Nat} (hj : j < 64) (i : Nat) :
    (r ^^^ (1#64 <<< j)).getLsbD i = (r.getLsbD i ^^ decide (i = j)) := by
  rw [BitVec.getLsbD_xor, getLsbD_one_shl hj]

/-- Clearing a set bit makes the word smaller. -/
theorem xor_bit_lt {r : BitVec 64} {j : Nat} (hj : j < 64) (hb : r.getLsbD j = true) :
    (r ^^^ (1#64 <<< j)).toNat < r.toNat := by
  have hand : (r ^^^ (1#64 <<< j)) &&& (1#64 <<< j) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [BitVec.getLsbD_and, bit_xor_one_shl hj, getLsbD_one_shl hj, BitVec.getLsbD_zero]
    by_cases e : i = j
    · subst e; simp [hb]
    · simp [e]
  have hor : (r ^^^ (1#64 <<< j)) ||| (1#64 <<< j) = r := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [BitVec.getLsbD_or, bit_xor_one_shl hj, getLsbD_one_shl hj]
    by_cases e : i = j
    · subst e; simp [hb]
    · simp [e]
  have hadd := BitVec.toNat_add_of_and_eq_zero hand
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hand, hor] at hadd
  have hm : (1#64 <<< j).toNat ≠ 0 := by
    intro h0
    have h1 : (1#64 <<< j).getLsbD j = true := by rw [getLsbD_one_shl hj]; simp
    rw [← BitVec.testBit_toNat, h0] at h1
    simp at h1
  omega

/-- `bsrq` of a nonzero word: the index it writes is below 64 and names a set bit. -/
theorem bsr_facts {r : BitVec 64} (h : ¬ r = 0#64) :
    (BitVec.ofNat 64 63 - r.clz).toNat < 64 ∧ r.getLsbD (BitVec.ofNat 64 63 - r.clz).toNat = true := by
  have hc : r.clz.toNat < 64 := by
    have := (BitVec.clz_lt_iff_ne_zero (x := r)).mpr h
    rw [BitVec.lt_def] at this
    simpa using this
  have e : (BitVec.ofNat 64 63 - r.clz).toNat = 63 - r.clz.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e]
  exact ⟨by omega, BitVec.getLsbD_true_clz_of_ne_zero (by decide) h⟩

/-! ## The bits looked up -/

/-- The set bits of `r` are bits of `m`, and every bit of `m` that is not in `r` names an entry of `D` in `P`. -/
def Done (D P : List Nat) (m r : BitVec 64) : Prop :=
  (∀ i, r.getLsbD i = true → m.getLsbD i = true) ∧
  (∀ i, m.getLsbD i = true → r.getLsbD i = false → ∃ hi : i < D.length, D[i] ∈ P)

/-- The bit `j` of `m` is being looked up: it is cleared in `r`, the set bits of `r` are bits of `m`, and every
other bit of `m` that is not in `r` names an entry of `D` in `P`. -/
def Cur (D P : List Nat) (m r : BitVec 64) (j : Nat) : Prop :=
  j < 64 ∧ m.getLsbD j = true ∧ r.getLsbD j = false ∧
  (∀ i, r.getLsbD i = true → m.getLsbD i = true) ∧
  (∀ i, i ≠ j → m.getLsbD i = true → r.getLsbD i = false → ∃ hi : i < D.length, D[i] ∈ P)

theorem done_init (D P : List Nat) (m : BitVec 64) : Done D P m m :=
  ⟨fun _ h => h, fun _ h1 h2 => by rw [h1] at h2; cases h2⟩

theorem done_zero {D P : List Nat} {m r : BitVec 64} (h : Done D P m r) (hr : r = 0#64) : MaskIn D P m := by
  intro j hj
  exact h.2 j hj (by rw [hr]; simp)

theorem cur_of_done {D P : List Nat} {m r : BitVec 64} {j : Nat} (h : Done D P m r) (hj : j < 64)
    (hb : r.getLsbD j = true) : Cur D P m (r ^^^ (1#64 <<< j)) j := by
  refine ⟨hj, h.1 j hb, ?_, ?_, ?_⟩
  · rw [bit_xor_one_shl hj, hb]; simp
  · intro i hi
    rw [bit_xor_one_shl hj] at hi
    by_cases e : i = j
    · subst e; simp [hb] at hi
    · simp [e] at hi; exact h.1 i hi
  · intro i hne hm hr
    rw [bit_xor_one_shl hj] at hr
    simp [hne] at hr
    exact h.2 i hm hr

theorem done_of_cur {D P : List Nat} {m r : BitVec 64} {j : Nat} (h : Cur D P m r j)
    (hf : ∃ hj : j < D.length, D[j] ∈ P) : Done D P m r := by
  refine ⟨h.2.2.2.1, fun i hm hr => ?_⟩
  by_cases e : i = j
  · subst e; exact hf
  · exact h.2.2.2.2 i e hm hr

/-! ## The names of the list -/

theorem mem_names_iff {pv : List (BitVec 32)} (hps : PsOK pv) (n : Nat) :
    n ∈ names pv ↔ ∃ i, i < (pv.getD 0 0#32).toNat ∧ (pv.getD (i + 1) 0#32).toNat = n := by
  have hk : (pv.getD 0 0#32).toNat + 1 = pv.length := hps.2
  unfold names
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, he⟩
    simp only [List.length_map, List.length_drop] at hi
    refine ⟨i, by omega, ?_⟩
    rw [← he]
    simp only [List.getElem_map, List.getElem_drop]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    congr 2 <;> omega
  · rintro ⟨i, hi, he⟩
    refine ⟨i, by simp only [List.length_map, List.length_drop]; omega, ?_⟩
    rw [← he]
    simp only [List.getElem_map, List.getElem_drop]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    congr 2 <;> omega

/-- An entry equal to handle `i` of the list is among the list's names. -/
theorem found_of_eq {D : List Nat} {dw pv : List (BitVec 32)} {j i : Nat}
    (hdict : DictOK D dw) (hps : PsOK pv) (hjD : j < D.length) (hi : i < (pv.getD 0 0#32).toNat)
    (he : dw.getD j 0#32 = pv.getD (i + 1) 0#32) : ∃ hj : j < D.length, D[j] ∈ names pv := by
  refine ⟨hjD, (mem_names_iff hps _).mpr ⟨i, hi, ?_⟩⟩
  rw [← he, DictOK.get hdict hjD]

/-- An entry that differs from every handle of the list: the mask test fails. -/
theorem not_mask_of_cur {D : List Nat} {dw pv : List (BitVec 32)} {m r : BitVec 64} {j : Nat}
    (hdict : DictOK D dw) (hps : PsOK pv) (hc : Cur D (names pv) m r j)
    (hne : ∀ i, i < (pv.getD 0 0#32).toNat → dw.getD j 0#32 ≠ pv.getD (i + 1) 0#32) :
    ¬ MaskIn D (names pv) m := by
  intro H
  obtain ⟨hjD, hmem⟩ := H j hc.2.1
  obtain ⟨i, hi, he⟩ := (mem_names_iff hps _).mp hmem
  apply hne i hi
  apply BitVec.eq_of_toNat_eq
  rw [he, DictOK.get hdict hjD]

/-! ## Facts of the machine words -/

theorem toNat_setWidth32 (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt (by decide))

theorem idx_lt {r r' : BitVec 64} {n : Nat} (hr' : r'.toNat = n) (hle : r.toNat ≤ n)
    (hne : (r == r') = false) : r.toNat < n := by
  have h1 : r ≠ r' := by simpa using hne
  have h2 : r.toNat ≠ n := fun h => h1 (BitVec.eq_of_toNat_eq (h.trans hr'.symm))
  omega

theorem succ_toNat {r : BitVec 64} {n : Nat} (hr : r.toNat < n) (hn : n < 2 ^ 64) :
    (r + 1#64).toNat = r.toNat + 1 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem shamt_eq {r : BitVec 64} (h : r.toNat < 64) : (BitVec.extractLsb' 0 8 r).toNat &&& 63 = r.toNat := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.mod_eq_of_lt (by omega : r.toNat < 2 ^ 8)]
  show r.toNat &&& (2 ^ 6 - 1) = r.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

theorem pv_count_lt (pv : List (BitVec 32)) : (pv.getD 0 0#32).toNat < 2 ^ 32 := (pv.getD 0 0#32).isLt

theorem addr_d2 (b j : BitVec 64) : b + j * 4#64 + 512#64 = b + 512#64 + BitVec.ofNat 64 (4 * j.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  have := b.isLt
  have := j.isLt
  omega

/-! ## The measure -/

theorem m_e_b (B m k : Nat) : B + m * (k + 2) + k + 1 < B + (m + 1) * (k + 2) := by
  rw [Nat.add_mul, Nat.one_mul]; omega

theorem m_b_p (B r r' k i : Nat) (h : r' < r) : B + (r' + 1) * (k + 2) + (k - i) < B + r * (k + 2) + k + 1 := by
  have h2 : (r' + 1) * (k + 2) ≤ r * (k + 2) := Nat.mul_le_mul_right (k + 2) h
  omega

theorem m_b_p0 (r r' k i : Nat) (h : r' < r) : (r' + 1) * (k + 2) + (k - i) < r * (k + 2) + k + 1 := by
  have h2 : (r' + 1) * (k + 2) ≤ r * (k + 2) := Nat.mul_le_mul_right (k + 2) h
  omega

theorem m_p_p (B r k i : Nat) (hi : i < k) :
    B + (r + 1) * (k + 2) + (k - (i + 1)) < B + (r + 1) * (k + 2) + (k - i) := by
  omega

theorem m_p_p0 (r k i : Nat) (hi : i < k) : (r + 1) * (k + 2) + (k - (i + 1)) < (r + 1) * (k + 2) + (k - i) := by
  omega

theorem m_p_b (B r k i : Nat) : B + r * (k + 2) + k + 1 < B + (r + 1) * (k + 2) + (k - i) := by
  rw [Nat.add_mul, Nat.one_mul]; omega

theorem m_p_b0 (r k i : Nat) : r * (k + 2) + k + 1 < (r + 1) * (k + 2) + (k - i) := by
  rw [Nat.add_mul, Nat.one_mul]; omega

variable [XHost]

/-! ## The cut table -/

inductive Cut | entry | b1 | p1 | b2 | p2

/-- What holds at every loop head besides the masks and the indices. -/
def Regs (x : Args) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rdi = t.regs.rdi ∧ s.regs.rbx.toBitVec = x.rb ∧ s.regs.rdx.toBitVec = x.m2 ∧
  DictAt x.D x.dw ∧ DictAt x.D2 x.dw2 ∧ PsOK x.pv ∧
  (∀ j, x.m1.getLsbD j = true → j < x.D.length) ∧ (∀ j, x.m2.getLsbD j = true → j < x.D2.length) ∧
  X86WP.RdOK x.rb 256 ∧ X86WP.RdOK (x.rb + 512#64) 256 ∧ X86WP.RdOK t.regs.rdi.toBitVec (4 * x.pv.length) ∧
  X86WP.RdOK s.regs.rsp.toBitVec 8 ∧ s.regs.r8.toBitVec.toNat = (x.pv.getD 0 0#32).toNat

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "lpu2_subset" | .b1 => "lpu2_subset__b1" | .p1 => "lpu2_subset__p1"
    | .b2 => "lpu2_subset__b2" | .p2 => "lpu2_subset__p2"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ lpu2SubsetC.args x s ∧ lpu2SubsetC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .b1 => fun s => Regs x t s ∧ Done x.D (names x.pv) x.m1 s.regs.r10.toBitVec
    | .p1 => fun s => Regs x t s ∧ Cur x.D (names x.pv) x.m1 s.regs.r10.toBitVec s.regs.rcx.toBitVec.toNat ∧
        s.regs.r9.toBitVec.toNat ≤ (x.pv.getD 0 0#32).toNat ∧
        BitVec.setWidth 32 s.regs.rax.toBitVec = x.dw.getD s.regs.rcx.toBitVec.toNat 0#32 ∧
        (∀ i, i < s.regs.r9.toBitVec.toNat → x.dw.getD s.regs.rcx.toBitVec.toNat 0#32 ≠ x.pv.getD (i + 1) 0#32)
    | .b2 => fun s => Regs x t s ∧ MaskIn x.D (names x.pv) x.m1 ∧ Done x.D2 (names x.pv) x.m2 s.regs.r10.toBitVec
    | .p2 => fun s => Regs x t s ∧ MaskIn x.D (names x.pv) x.m1 ∧
        Cur x.D2 (names x.pv) x.m2 s.regs.r10.toBitVec s.regs.rcx.toBitVec.toNat ∧
        s.regs.r9.toBitVec.toNat ≤ (x.pv.getD 0 0#32).toNat ∧
        BitVec.setWidth 32 s.regs.rax.toBitVec = x.dw2.getD s.regs.rcx.toBitVec.toNat 0#32 ∧
        (∀ i, i < s.regs.r9.toBitVec.toNat → x.dw2.getD s.regs.rcx.toBitVec.toNat 0#32 ≠ x.pv.getD (i + 1) 0#32)
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (DCells2 x ∗ (pointsToWords32RO t.regs.rdi.toBitVec x.pv ∗ R)))
  meas
    | .entry => fun _ => x.m2.toNat * ((x.pv.getD 0 0#32).toNat + 2) + 1 +
        (x.m1.toNat + 1) * ((x.pv.getD 0 0#32).toNat + 2)
    | .b1 => fun s => x.m2.toNat * ((x.pv.getD 0 0#32).toNat + 2) + 1 +
        s.regs.r10.toBitVec.toNat * ((x.pv.getD 0 0#32).toNat + 2) + (x.pv.getD 0 0#32).toNat + 1
    | .p1 => fun s => x.m2.toNat * ((x.pv.getD 0 0#32).toNat + 2) + 1 +
        (s.regs.r10.toBitVec.toNat + 1) * ((x.pv.getD 0 0#32).toNat + 2) +
        ((x.pv.getD 0 0#32).toNat - s.regs.r9.toBitVec.toNat)
    | .b2 => fun s => s.regs.r10.toBitVec.toNat * ((x.pv.getD 0 0#32).toNat + 2) + (x.pv.getD 0 0#32).toNat + 1
    | .p2 => fun s => (s.regs.r10.toBitVec.toNat + 1) * ((x.pv.getD 0 0#32).toNat + 2) +
        ((x.pv.getD 0 0#32).toNat - s.regs.r9.toBitVec.toNat)

/-! ## The loads -/

omit [XHost] in
theorem rd_pv0 {A B R : SepProp} {a a' : BitVec 64} {pv : List (BitVec 32)} (ha : a' = a) (h0 : 0 < pv.length) :
    X86WP.MemRd (SepProp.Satisfies (A ∗ B ∗ pointsToWords32RO a pv ∗ R)) a' .W32 (pv.getD 0 0#32) := by
  rw [ha]
  refine X86WP.Heap.MemRd.of_pts32RO (F := A ∗ B ∗ pointsToWords32RO (a + 4#64) (pv.drop 1) ∗ R) ?_
  rw [words32RO_split0 a pv h0]
  xent

omit [XHost] in
theorem rd_pv {A B R : SepProp} {a a' j : BitVec 64} {pv : List (BitVec 32)} (ha : a' = a)
    (hj : j.toNat + 1 < pv.length) :
    X86WP.MemRd (SepProp.Satisfies (A ∗ B ∗ pointsToWords32RO a pv ∗ R)) (a' + j * 4#64 + 4#64) .W32
      (pv.getD (j.toNat + 1) 0#32) := by
  rw [ha]
  refine X86WP.Heap.MemRd.of_pts32RO (F := A ∗ B ∗ (pointsToWords32RO a (pv.take (j.toNat + 1)) ∗
    pointsToWords32RO (a + j * 4#64 + 4#64 + 4#64) (pv.drop (j.toNat + 1 + 1))) ∗ R) ?_
  rw [words32RO_splitB1 a j pv hj]
  xent

omit [XHost] in
theorem rd_d1 {A C R : SepProp} {x : Args} {b j : BitVec 64} (hb : b = x.rb) (hj : j.toNat < x.dw.length) :
    X86WP.MemRd (SepProp.Satisfies (A ∗ DCells2 x ∗ C ∗ R)) (b + j * 4#64) .W32 (x.dw.getD j.toNat 0#32) := by
  subst hb
  rw [X86WP.Heap.WordList.ix4_addr0]
  refine X86WP.Heap.MemRd.of_pts32 (F := A ∗ ((X86WP.Heap.pointsToWords32 x.rb (x.dw.take j.toNat) ∗
    X86WP.Heap.pointsToWords32 (x.rb + BitVec.ofNat 64 (4 * j.toNat) + 4#64) (x.dw.drop (j.toNat + 1))) ∗
    X86WP.Heap.pointsToWords32 (x.rb + 512#64) x.dw2) ∗ C ∗ R) ?_
  unfold DCells2
  rw [X86WP.Heap.WordList.words32_cell x.rb x.dw _ hj]
  xent

omit [XHost] in
theorem rd_d2 {A C R : SepProp} {x : Args} {b j : BitVec 64} (hb : b = x.rb) (hj : j.toNat < x.dw2.length) :
    X86WP.MemRd (SepProp.Satisfies (A ∗ DCells2 x ∗ C ∗ R)) (b + j * 4#64 + 512#64) .W32
      (x.dw2.getD j.toNat 0#32) := by
  subst hb
  rw [addr_d2]
  refine X86WP.Heap.MemRd.of_pts32 (F := A ∗ (X86WP.Heap.pointsToWords32 x.rb x.dw ∗
    (X86WP.Heap.pointsToWords32 (x.rb + 512#64) (x.dw2.take j.toNat) ∗
    X86WP.Heap.pointsToWords32 (x.rb + 512#64 + BitVec.ofNat 64 (4 * j.toNat) + 4#64)
      (x.dw2.drop (j.toNat + 1)))) ∗ C ∗ R) ?_
  unfold DCells2
  rw [X86WP.Heap.WordList.words32_cell (x.rb + 512#64) x.dw2 _ hj]
  xent

/-! ## The access checks of the loads -/

theorem ra_d1 {x : Args} {b j : BitVec 64} (hb : b = x.rb) (hac : X86WP.RdOK x.rb 256) (hj : j.toNat < 63) :
    X86WP.RdOK (b + j * 4#64) 4 := by
  subst hb
  refine X86WP.RdOK.within hac ?_
  rw [X86WP.Heap.WordList.ix4_addr0, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
  omega

theorem ra_d2 {x : Args} {b j : BitVec 64} (hb : b = x.rb) (hac : X86WP.RdOK (x.rb + 512#64) 256)
    (hj : j.toNat < 63) : X86WP.RdOK (b + j * 4#64 + 512#64) 4 := by
  subst hb
  refine X86WP.RdOK.within hac ?_
  rw [addr_d2, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
  omega

theorem ra_pv {a a' j : BitVec 64} {pv : List (BitVec 32)} (ha : a' = a) (hac : X86WP.RdOK a (4 * pv.length))
    (hj : j.toNat + 1 < pv.length) (hl : pv.length ≤ 2 ^ 32) : X86WP.RdOK (a' + j * 4#64 + 4#64) 4 := by
  rw [ha]
  refine X86WP.RdOK.within hac ?_
  have e : a + j * 4#64 + 4#64 - a = BitVec.ofNat 64 (4 * (j.toNat + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have := a.isLt
    have := j.isLt
    omega
  rw [e, BitVec.toNat_ofNat]
  omega

/-! ## The return -/

/-- A return of `lpu2_subset`. -/
theorem l2_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : lpu2SubsetC.res x t.noMem st.noMem)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (DCells2 x ∗ (pointsToWords32RO t.regs.rdi.toBitVec x.pv ∗ R))) :
    lpu2SubsetC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [lpu2SubsetC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.sepConj_mono (pointsTo64_memRegion _ _) ?_
  rw [SepProp.sepConj_assoc]
  exact SepProp.entails_refl _

/-! ## The regions -/

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt codeSub k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (lpu2SubsetC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, ⟨hbx, hsi, hdx, hD, hD2, hps, hb1, hb2⟩, ⟨hacR, hacR2, hacP⟩, hrS⟩ := hpre
  have hdi' : s.regs.rdi.toBitVec = t.regs.rdi.toBitVec := by rw [hdi]
  have hrd0 := rd_pv0 (A := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) (B := DCells2 x) (R := R) hdi' hps.1
  have hra0 : X86WP.RdOK s.regs.rdi.toBitVec 4 :=
    X86WP.RdOK.within hacP (by rw [BitVec.sub_self, BitVec.toNat_zero]; have := hps.1; omega)
  have hacP' : X86WP.RdOK t.regs.rdi.toBitVec (4 * x.pv.length) := by rw [← hdi']; exact hacP
  xrun hk
  xcut .b1
  · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hbx, hdx, hD, hD2, hps, hb1, hb2, hacR, hacR2, hacP', hrS,
      toNat_setWidth32 _⟩, ?_⟩
    rw [hsi]
    exact done_init _ _ _
  · exact hm
  · rw [hsi]
    exact m_e_b _ _ _

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem r_b1 {k : Nat} (hk : XInfixAt codeSub k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (lpu2SubsetC.Outcome 0 x R ra t) .b1 := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hbx, hdx, hD, hD2, hps, hb1, hb2, hacR, hacR2, hacP, hrS, h8⟩,
    hdone⟩ := hpre
  have hD63 : x.D.length ≤ 63 := hD.1
  have hdw : x.dw.length = 64 := hD.2.2.1
  by_cases hz : s.regs.r10.toBitVec = 0#64
  ·
    have hmask := done_zero hdone hz
    xrun hk
    xcut .b2
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hbx, hdx, hD, hD2, hps, hb1, hb2, hacR, hacR2, hacP, hrS, h8⟩,
        hmask, ?_⟩
      rw [hdx]
      exact done_init _ _ _
    · exact hm
    · have e0 : s.regs.r10.toBitVec.toNat = 0 := by simp [hz]
      simp only [hdx, e0, Nat.zero_mul, Nat.add_zero]
      omega
  ·
    obtain ⟨hJ64, hbit⟩ := bsr_facts hz
    have hmJ := hdone.1 _ hbit
    have hJD := hb1 _ hmJ
    have hJdw : (BitVec.ofNat 64 63 - s.regs.r10.toBitVec.clz).toNat < x.dw.length := by omega
    have hrd := rd_d1 (A := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) (C := pointsToWords32RO t.regs.rdi.toBitVec x.pv)
      (R := R) (j := BitVec.ofNat 64 63 - s.regs.r10.toBitVec.clz) hbx hJdw
    have hra := ra_d1 (j := BitVec.ofNat 64 63 - s.regs.r10.toBitVec.clz) hbx hacR (by omega)
    have hsh := shamt_eq hJ64
    xrun hk
    xcut .p1
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hbx, hdx, hD, hD2, hps, hb1, hb2, hacR, hacR2, hacP, hrS, h8⟩,
        ?_, ?_, ?_, ?_⟩
      · rw [hsh]
        exact cur_of_done hdone hJ64 hbit
      · show (0#64).toNat ≤ _
        simp
      · first | rfl | exact setWidth_setWidth32 _
      · intro i hi
        simp at hi
    · exact hm
    · rw [hsh]
      exact m_b_p _ _ _ _ _ (xor_bit_lt hJ64 hbit)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem r_p1 {k : Nat} (hk : XInfixAt codeSub k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (lpu2SubsetC.Outcome 0 x R ra t) .p1 := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hbx, hdx, hD, hD2, hps, hb1, hb2, hacR, hacR2, hacP, hrS, h8⟩,
    hcur, hi, hax, hne⟩ := hpre
  have hdi' : s.regs.rdi.toBitVec = t.regs.rdi.toBitVec := by rw [hdi]
  have hkl : (x.pv.getD 0 0#32).toNat + 1 = x.pv.length := hps.2
  have hk32 := pv_count_lt x.pv
  have hJD : s.regs.rcx.toBitVec.toNat < x.D.length := hb1 _ hcur.2.1
  xrun hk
  ·
    have hne' : (s.regs.r9.toBitVec == s.regs.r8.toBitVec) = false := by assumption
    have hlt := idx_lt h8 hi hne'
    have hlt1 : s.regs.r9.toBitVec.toNat + 1 < x.pv.length := by omega
    have hrd := rd_pv (A := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) (B := DCells2 x) (R := R)
      (j := s.regs.r9.toBitVec) hdi' hlt1
    have hra := ra_pv hdi' hacP hlt1 (by omega)
    have hs9 := succ_toNat hlt (by omega)
    xrun hk
    ·
      rename_i heq2
      xcut .b1
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hbx, hdx, hD, hD2, hps, hb1, hb2, hacR, hacR2, hacP, hrS, h8⟩,
          done_of_cur hcur (found_of_eq hD.2.2 hps hJD hlt ?_)⟩
        try simp only [beq_iff_eq] at heq2
        rw [heq2, hax]
      · exact hm
      · exact m_p_b _ _ _ _
    ·
      rename_i hne2
      xcut .p1
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hbx, hdx, hD, hD2, hps, hb1, hb2, hacR, hacR2, hacP, hrS, h8⟩,
          hcur, ?_, hax, ?_⟩
        · show (s.regs.r9.toBitVec + 1#64).toNat ≤ _
          rw [hs9]; omega
        · show ∀ i, i < (s.regs.r9.toBitVec + 1#64).toNat → _
          rw [hs9]
          intro i hi'
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | h
          · exact hne i h
          · subst h
            intro he
            rw [← he, ← hax] at hne2
            simp at hne2
      · exact hm
      · show _ + _ + (_ - (s.regs.r9.toBitVec + 1#64).toNat) < _
        rw [hs9]
        exact m_p_p _ _ _ _ hlt
  ·
    have heq : s.regs.r9.toBitVec = s.regs.r8.toBitVec := by assumption
    have hik : s.regs.r9.toBitVec.toNat = (x.pv.getD 0 0#32).toNat := by rw [heq]; exact h8
    have hn := not_mask_of_cur hD.2.2 hps hcur (fun i h => hne i (by omega))
    xend
    rw [hsp] at hm
    refine l2_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ⟨?_, hdi⟩ hm
    exact ⟨false, ⟨fun h => (nomatch h), fun h => absurd h.1 hn⟩, by first | rfl | decide⟩

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem r_b2 {k : Nat} (hk : XInfixAt codeSub k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (lpu2SubsetC.Outcome 0 x R ra t) .b2 := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hbx, hdx, hD, hD2, hps, hb1, hb2, hacR, hacR2, hacP, hrS, h8⟩,
    hmask, hdone⟩ := hpre
  have hD63 : x.D2.length ≤ 63 := hD2.1
  have hdw : x.dw2.length = 64 := hD2.2.2.1
  by_cases hz : s.regs.r10.toBitVec = 0#64
  ·
    have hmask2 := done_zero hdone hz
    xrun hk
    xend
    rw [hsp] at hm
    refine l2_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ⟨?_, hdi⟩ hm
    exact ⟨true, iff_of_true rfl ⟨hmask, hmask2⟩, by first | rfl | decide⟩
  ·
    obtain ⟨hJ64, hbit⟩ := bsr_facts hz
    have hmJ := hdone.1 _ hbit
    have hJD := hb2 _ hmJ
    have hJdw : (BitVec.ofNat 64 63 - s.regs.r10.toBitVec.clz).toNat < x.dw2.length := by omega
    have hrd := rd_d2 (A := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) (C := pointsToWords32RO t.regs.rdi.toBitVec x.pv)
      (R := R) (j := BitVec.ofNat 64 63 - s.regs.r10.toBitVec.clz) hbx hJdw
    have hra := ra_d2 (j := BitVec.ofNat 64 63 - s.regs.r10.toBitVec.clz) hbx hacR2 (by omega)
    have hsh := shamt_eq hJ64
    xstep 2
    all_goals try contradiction
    xstep 1
    all_goals try contradiction
    xstep 1
    generalize hJdef : (BitVec.ofNat 64 63 - s.regs.r10.toBitVec.clz) = J at *
    clear hJdef
    xrun hk
    xcut .p2
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hbx, hdx, hD, hD2, hps, hb1, hb2, hacR, hacR2, hacP, hrS, h8⟩,
        hmask, ?_, ?_, ?_, ?_⟩
      · rw [hsh]
        exact cur_of_done hdone hJ64 hbit
      · show (0#64).toNat ≤ _
        simp
      · first | rfl | exact setWidth_setWidth32 _
      · intro i hi
        simp at hi
    · exact hm
    · rw [hsh]
      exact m_b_p0 _ _ _ _ (xor_bit_lt hJ64 hbit)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem r_p2 {k : Nat} (hk : XInfixAt codeSub k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (lpu2SubsetC.Outcome 0 x R ra t) .p2 := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hbx, hdx, hD, hD2, hps, hb1, hb2, hacR, hacR2, hacP, hrS, h8⟩,
    hmask, hcur, hi, hax, hne⟩ := hpre
  have hdi' : s.regs.rdi.toBitVec = t.regs.rdi.toBitVec := by rw [hdi]
  have hkl : (x.pv.getD 0 0#32).toNat + 1 = x.pv.length := hps.2
  have hk32 := pv_count_lt x.pv
  have hJD : s.regs.rcx.toBitVec.toNat < x.D2.length := hb2 _ hcur.2.1
  xrun hk
  ·
    have hne' : (s.regs.r9.toBitVec == s.regs.r8.toBitVec) = false := by assumption
    have hlt := idx_lt h8 hi hne'
    have hlt1 : s.regs.r9.toBitVec.toNat + 1 < x.pv.length := by omega
    have hrd := rd_pv (A := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) (B := DCells2 x) (R := R)
      (j := s.regs.r9.toBitVec) hdi' hlt1
    have hra := ra_pv hdi' hacP hlt1 (by omega)
    have hs9 := succ_toNat hlt (by omega)
    xrun hk
    ·
      rename_i heq2
      xcut .b2
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hbx, hdx, hD, hD2, hps, hb1, hb2, hacR, hacR2, hacP, hrS, h8⟩,
          hmask, done_of_cur hcur (found_of_eq hD2.2.2 hps hJD hlt ?_)⟩
        try simp only [beq_iff_eq] at heq2
        rw [heq2, hax]
      · exact hm
      · exact m_p_b0 _ _ _
    ·
      rename_i hne2
      xcut .p2
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hbx, hdx, hD, hD2, hps, hb1, hb2, hacR, hacR2, hacP, hrS, h8⟩,
          hmask, hcur, ?_, hax, ?_⟩
        · show (s.regs.r9.toBitVec + 1#64).toNat ≤ _
          rw [hs9]; omega
        · show ∀ i, i < (s.regs.r9.toBitVec + 1#64).toNat → _
          rw [hs9]
          intro i hi'
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | h
          · exact hne i h
          · subst h
            intro he
            rw [← he, ← hax] at hne2
            simp at hne2
      · exact hm
      · show _ + (_ - (s.regs.r9.toBitVec + 1#64).toNat) < _
        rw [hs9]
        exact m_p_p0 _ _ _ hlt
  ·
    have heq : s.regs.r9.toBitVec = s.regs.r8.toBitVec := by assumption
    have hik : s.regs.r9.toBitVec.toNat = (x.pv.getD 0 0#32).toNat := by rw [heq]; exact h8
    have hn := not_mask_of_cur hD2.2.2 hps hcur (fun i h => hne i (by omega))
    xend
    rw [hsp] at hm
    refine l2_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ⟨?_, hdi⟩ hm
    exact ⟨false, ⟨fun h => (nomatch h), fun h => absurd h.2 hn⟩, by first | rfl | decide⟩

/-- **`lpu2_subset` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem lpu2Subset_meets_code {k : Nat} (hk : XInfixAt codeSub k) :
    lpu2SubsetC.Meets 0 (Kraken.Labels.label! "lpu2_subset") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  refine (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .b1 => r_b1 hk x R ra t | .p1 => r_p1 hk x R ra t
         | .b2 => r_b2 hk x R ra t | .p2 => r_p2 hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, hargs, hacc,
      hstk.ret (by decide)⟩ ?_
  refine SepProp.Satisfies.mono ?_ hmem
  simp only [lpu2SubsetC]
  xent

/-- **`lpu2_subset` meets `lpu2SubsetC`**: the code the reader reads from the text (the last function of
`lpu2.s`), placed anywhere in any host program, for every input, every caller's frame and return address. -/
theorem lpu2_subset_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.lpu2 k) :
    lpu2SubsetC.Meets 0 (Kraken.Labels.label! "lpu2_subset") := by
  rw [ConLecheX86.Hand.Prove.Lpu2.Code.code_eq_text] at hk
  exact lpu2Subset_meets_code hk.append_right

end ConLecheX86.Hand.Prove.Lpu2.Sub
