import ConLecheX86Text.Version14
import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.Isa.Bits
import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.F9.LpRO
import ConLecheX86.Prove.F9.LpSpec
import ConLecheX86.Hand.Prove.Lpu.SubsetC
import ConLecheX86.Hand.Prove.Lpu.Code

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F1.Decl (u32At)
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F9.Lp (PsOK names words32RO_split0 words32RO_splitB1)

namespace ConLecheX86.Hand.Prove.Lpu.Sub

open ConLecheX86.Hand.Prove.Lpu.Code (k24 k25 k26 k27 k28 k29 k30 codeSub)
open ConLecheX86.Hand.Lp (DictOK)

/-! ## The bits of a mask -/

theorem getLsbD_one_shl {j i : Nat} (hj : j < 64) : (1#64 <<< j).getLsbD i = decide (i = j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- Two numbers that agree above bit `j`, where the first has bit `j` clear and the second has it set: the first is
the smaller. -/
theorem lt_of_bits {x y j : Nat} (hx : x.testBit j = false) (hy : y.testBit j = true)
    (hab : ∀ i, j < i → x.testBit i = y.testBit i) : x < y := by
  have hq : x >>> (j + 1) = y >>> (j + 1) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    exact hab _ (by omega)
  have hxm : x % 2 ^ (j + 1) < 2 ^ j := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [Nat.testBit_mod_two_pow]
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · have e : i = j := by omega
      subst e
      simp [hx]
    · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      left; omega
  have hym : 2 ^ j ≤ y % 2 ^ (j + 1) := by
    apply Nat.ge_two_pow_of_testBit
    rw [Nat.testBit_mod_two_pow]
    simp [hy]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at hq
  have e1 := Nat.div_add_mod x (2 ^ (j + 1))
  have e2 := Nat.div_add_mod y (2 ^ (j + 1))
  rw [hq] at e1
  omega

/-- Clearing a set bit makes the word smaller. -/
theorem xor_bit_lt {r : BitVec 64} {j : Nat} (hj : j < 64) (hb : r.getLsbD j = true) :
    (r ^^^ (1#64 <<< j)).toNat < r.toNat := by
  apply lt_of_bits (j := j)
  · rw [BitVec.testBit_toNat, BitVec.getLsbD_xor, getLsbD_one_shl hj, hb]
    simp
  · rw [BitVec.testBit_toNat]
    exact hb
  · intro i hi
    rw [BitVec.testBit_toNat, BitVec.testBit_toNat, BitVec.getLsbD_xor, getLsbD_one_shl hj]
    have e : i ≠ j := by omega
    simp [e]

/-- The bit `bsrq` names in a nonzero word (`63 - clz a`): below 64 and set. -/
theorem bsr_bit {a : BitVec 64} (ha : a ≠ 0#64) :
    (63#64 - BitVec.clz a).toNat < 64 ∧ a.getLsbD (63#64 - BitVec.clz a).toNat = true := by
  have h2 := BitVec.toNat_lt_two_pow_sub_clz (x := a)
  have hne : a.toNat ≠ 0 := by
    intro h; apply ha; apply BitVec.eq_of_toNat_eq; simp [h]
  have hc : (BitVec.clz a).toNat < 64 := by
    apply Nat.lt_of_not_le
    intro hc
    have h0 : 64 - (BitVec.clz a).toNat = 0 := by omega
    rw [h0] at h2
    omega
  have he : (63#64 - BitVec.clz a).toNat = 63 - (BitVec.clz a).toNat := by
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  have hb := BitVec.getLsbD_true_clz_of_ne_zero (by decide : 0 < 64) ha
  rw [show 64 - 1 - (BitVec.clz a).toNat = 63 - (BitVec.clz a).toNat by omega] at hb
  rw [he]
  exact ⟨by omega, hb⟩

/-! ## The answer on the bits left -/

theorem maskIn_zero (D P : List Nat) : MaskIn D P 0#64 := by
  intro j h
  simp at h

theorem maskIn_fail {D P : List Nat} {r : BitVec 64} {j : Nat} (hb : r.getLsbD j = true)
    (hn : ¬ ∃ hj : j < D.length, D[j] ∈ P) : ¬ MaskIn D P r :=
  fun h => hn (h j hb)

theorem maskIn_clear {D P : List Nat} {r : BitVec 64} {j : Nat} (hj64 : j < 64) (hin : ∃ hj : j < D.length, D[j] ∈ P) :
    MaskIn D P r ↔ MaskIn D P (r ^^^ (1#64 <<< j)) := by
  constructor
  · intro h i hi
    rw [BitVec.getLsbD_xor, getLsbD_one_shl hj64] at hi
    by_cases hij : i = j
    · subst hij; exact hin
    · exact h i (by simpa [hij] using hi)
  · intro h i hi
    by_cases hij : i = j
    · subst hij; exact hin
    · exact h i (by rw [BitVec.getLsbD_xor, getLsbD_one_shl hj64]; simp [hij, hi])

/-! ## The list's names -/

theorem names_take_succ {pv : List (BitVec 32)} {i : Nat} (hi : i + 1 < pv.length) :
    (names pv).take (i + 1) = (names pv).take i ++ [(pv.getD (i + 1) 0#32).toNat] := by
  have hl : i < (names pv).length := by simp only [names, List.length_map, List.length_drop]; omega
  rw [List.take_add_one, List.getElem?_eq_getElem hl]
  congr 1
  simp only [names, List.getElem_map, List.getElem_drop, Option.toList_some, List.cons.injEq, and_true]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  congr 2
  omega

theorem names_take_all {pv : List (BitVec 32)} (hps : PsOK pv) :
    (names pv).take (pv.getD 0 0#32).toNat = names pv := by
  apply List.take_of_length_le
  simp only [names, List.length_map, List.length_drop]
  have := hps.2
  omega

variable [XHost]

/-! ## The cut table -/

inductive Cut | entry | bit | scan

/-- What holds at both loop heads besides the bits left and the indices. -/
def LoopRegs (x : Args) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rdi = t.regs.rdi ∧ s.regs.rbx.toBitVec = x.rb ∧
  DictAt x.D x.dw ∧ PsOK x.pv ∧
  X86WP.RdOK x.rb 260 ∧ X86WP.RdOK t.regs.rdi.toBitVec (4 * x.pv.length) ∧
  X86WP.RdOK s.regs.rsp.toBitVec 8 ∧
  s.regs.r8.toBitVec.toNat = (x.pv.getD 0 0#32).toNat ∧ s.regs.r10.toBitVec.toNat = x.D.length

/-- The bits left in `r`: some, and they decide the answer for the whole mask. -/
def Left (x : Args) (r : BitVec 64) : Prop :=
  r ≠ 0#64 ∧ (MaskIn x.D (names x.pv) x.m ↔ MaskIn x.D (names x.pv) r)

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "lpu_subset" | .bit => "lpu_subset__b" | .scan => "lpu_subset__s"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ lpuSubsetC.args x s ∧ lpuSubsetC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .bit => fun s => LoopRegs x t s ∧ Left x s.regs.rsi.toBitVec
    | .scan => fun s => LoopRegs x t s ∧ Left x s.regs.rsi.toBitVec ∧
        s.regs.rcx.toBitVec.toNat < x.D.length ∧
        s.regs.rsi.toBitVec.getLsbD s.regs.rcx.toBitVec.toNat = true ∧
        s.regs.rdx.toBitVec.setWidth 32 = x.dw.getD s.regs.rcx.toBitVec.toNat 0#32 ∧
        s.regs.r9.toBitVec.toNat ≤ (x.pv.getD 0 0#32).toNat ∧
        (x.dw.getD s.regs.rcx.toBitVec.toNat 0#32).toNat ∉ (names x.pv).take s.regs.r9.toBitVec.toNat
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (DCells x ∗ (pointsToWords32RO t.regs.rdi.toBitVec x.pv ∗ R)))
  meas
    | .entry => fun _ => (x.m.toNat + 1) * ((x.pv.getD 0 0#32).toNat + 2)
    | .bit => fun s => s.regs.rsi.toBitVec.toNat * ((x.pv.getD 0 0#32).toNat + 2) + (x.pv.getD 0 0#32).toNat + 1
    | .scan => fun s => s.regs.rsi.toBitVec.toNat * ((x.pv.getD 0 0#32).toNat + 2) +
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
theorem rd_cnt {A C R : SepProp} {x : Args} {b : BitVec 64} (hb : b = x.rb) :
    X86WP.MemRd (SepProp.Satisfies (A ∗ DCells x ∗ C ∗ R)) (b + 256#64) .W32 (BitVec.ofNat 32 x.D.length) := by
  subst hb
  refine X86WP.Heap.MemRd.of_pts32 (F := A ∗ X86WP.Heap.pointsToWords32 x.rb x.dw ∗ C ∗ R) ?_
  unfold DCells
  xent

omit [XHost] in
theorem rd_dict {A C R : SepProp} {x : Args} {b j : BitVec 64} (hb : b = x.rb) (hj : j.toNat < x.dw.length) :
    X86WP.MemRd (SepProp.Satisfies (A ∗ DCells x ∗ C ∗ R)) (b + j * 4#64) .W32 (x.dw.getD j.toNat 0#32) := by
  subst hb
  rw [X86WP.Heap.WordList.ix4_addr0]
  refine X86WP.Heap.MemRd.of_pts32 (F := A ∗ ((X86WP.Heap.pointsToWords32 x.rb (x.dw.take j.toNat) ∗
    X86WP.Heap.pointsToWords32 (x.rb + BitVec.ofNat 64 (4 * j.toNat) + 4#64) (x.dw.drop (j.toNat + 1))) ∗
    ((x.rb + 256#64) ↦₃₂ BitVec.ofNat 32 x.D.length)) ∗ C ∗ R) ?_
  unfold DCells
  rw [X86WP.Heap.WordList.words32_cell x.rb x.dw _ hj]
  xent

/-! ## Facts of the machine words -/

omit [XHost] in
theorem toNat_setWidth32 (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt (by decide))

omit [XHost] in
theorem idx_lt {r r' : BitVec 64} {n : Nat} (hr' : r'.toNat = n) (hle : r.toNat ≤ n)
    (hne : (r == r') = false) : r.toNat < n := by
  have h1 : r ≠ r' := by simpa using hne
  have h2 : r.toNat ≠ n := fun h => h1 (BitVec.eq_of_toNat_eq (h.trans hr'.symm))
  omega

omit [XHost] in
theorem succ_toNat {r : BitVec 64} {n : Nat} (hr : r.toNat < n) (hn : n < 2 ^ 64) :
    (r + 1#64).toNat = r.toNat + 1 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem shamt_eq {r : BitVec 64} (h : r.toNat < 64) : (BitVec.extractLsb' 0 8 r).toNat &&& 63 = r.toNat := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.mod_eq_of_lt (by omega : r.toNat < 2 ^ 8)]
  show r.toNat &&& (2 ^ 6 - 1) = r.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

omit [XHost] in
theorem pv_count_lt (pv : List (BitVec 32)) : (pv.getD 0 0#32).toNat < 2 ^ 32 := (pv.getD 0 0#32).isLt

/-! ## The measure -/

omit [XHost] in
theorem m_entry (n d : Nat) : n * (d + 2) + d + 1 < (n + 1) * (d + 2) := by
  rw [Nat.succ_mul]; omega

omit [XHost] in
theorem m_bit_scan (n d : Nat) : n * (d + 2) + (d - 0) < n * (d + 2) + d + 1 := by
  omega

omit [XHost] in
theorem m_scan (n d i : Nat) (hi : i < d) : n * (d + 2) + (d - (i + 1)) < n * (d + 2) + (d - i) := by
  omega

omit [XHost] in
theorem m_scan_bit (a b d i : Nat) (hab : a < b) : a * (d + 2) + d + 1 < b * (d + 2) + (d - i) := by
  have := Nat.mul_le_mul_right (d + 2) (Nat.succ_le_of_lt hab)
  rw [Nat.succ_mul] at this
  omega

/-! ## The returns -/

/-- A return of `lpu_subset`. -/
theorem ls_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : lpuSubsetC.res x t.noMem st.noMem)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (DCells x ∗ (pointsToWords32RO t.regs.rdi.toBitVec x.pv ∗ R))) :
    lpuSubsetC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [lpuSubsetC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.sepConj_mono (pointsTo64_memRegion _ _) ?_
  rw [SepProp.sepConj_assoc]
  exact SepProp.entails_refl _

omit [XHost] in
/-- The answer word `1` (`movl $1, %eax`). -/
theorem one_val : (BitVec.setWidth 64 (1#32)).toNat = true.toNat := by decide

/-! ## The regions -/

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt codeSub k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (lpuSubsetC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, ⟨hbx, hsi, hD, hps⟩, ⟨hacR, hacP⟩, hrS⟩ := hpre
  have hdi' : s.regs.rdi.toBitVec = t.regs.rdi.toBitVec := by rw [hdi]
  have hrd0 := rd_pv0 (A := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) (B := DCells x) (R := R) hdi' hps.1
  have hra0 : X86WP.RdOK s.regs.rdi.toBitVec 4 :=
    X86WP.RdOK.within hacP (by rw [BitVec.sub_self, BitVec.toNat_zero]; have := hps.1; omega)
  have hrdc := rd_cnt (A := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) (C := pointsToWords32RO t.regs.rdi.toBitVec x.pv)
    (R := R) hbx
  have hrac : X86WP.RdOK (s.regs.rbx.toBitVec + 256#64) 4 := by rw [hbx]; exact hacR.sub 256 4 (by omega)
  have hD63 : x.D.length ≤ 63 := hD.1
  have hacP' : X86WP.RdOK t.regs.rdi.toBitVec (4 * x.pv.length) := by rw [← hdi']; exact hacP
  have hr10 : (BitVec.setWidth 64 (BitVec.ofNat 32 x.D.length)).toNat = x.D.length := by
    rw [toNat_setWidth32, BitVec.toNat_ofNat]; omega
  xrun hk
  ·
    rename_i hnz
    have hm0 : s.regs.rsi.toBitVec ≠ 0#64 := by simpa using hnz
    xcut .bit
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hbx, hD, hps, hacR, hacP', hrS, toNat_setWidth32 _, hr10⟩,
        hm0, by rw [hsi]⟩
    · exact hm
    · rw [hsi]
      exact m_entry _ _
  ·
    rename_i hz
    have hm0 : x.m = 0#64 := by rw [← hsi]; simpa using hz
    xend
    rw [hsp] at hm
    refine ls_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ⟨?_, hdi⟩ hm
    refine ⟨true, ?_, one_val⟩
    rw [hm0]
    exact ⟨fun _ => maskIn_zero _ _, fun _ => rfl⟩
  all_goals
    exfalso
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at *
    omega

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem r_bit {k : Nat} (hk : XInfixAt codeSub k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (lpuSubsetC.Outcome 0 x R ra t) .bit := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hbx, hD, hps, hacR, hacP, hrS, h8, h10⟩, hnz, hL⟩ := hpre
  have hdw : x.dw.length = 64 := hD.2.2.1
  obtain ⟨hj64, hjb⟩ := bsr_bit hnz
  xstep
  xrun hk
  ·
    have hjl : ¬ (63#64 - BitVec.clz s.regs.rsi.toBitVec).toNat < x.D.length := by
      intro h
      simp only [BitVec.ult, decide_eq_false_iff_not] at *
      omega
    xend
    rw [hsp] at hm
    refine ls_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ⟨?_, hdi⟩ hm
    refine ⟨false, ?_, rfl⟩
    rw [hL]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (maskIn_fail hjb (fun ⟨hj, _⟩ => hjl hj))⟩
  ·
    have hjl : (63#64 - BitVec.clz s.regs.rsi.toBitVec).toNat < x.D.length := by
      first
      | omega
      | (simp only [BitVec.ult, decide_eq_true_eq] at *; omega)
    generalize 63#64 - BitVec.clz s.regs.rsi.toBitVec = J at hj64 hjb hjl ⊢
    have hjd : J.toNat < x.dw.length := by omega
    have hrd := rd_dict (A := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) (C := pointsToWords32RO t.regs.rdi.toBitVec x.pv)
      (R := R) (j := J) hbx hjd
    have hra : X86WP.RdOK (s.regs.rbx.toBitVec + J * 4#64) 4 := by
      rw [hbx]
      refine X86WP.RdOK.within hacR ?_
      have e : x.rb + J * 4#64 - x.rb = BitVec.ofNat 64 (4 * J.toNat) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        omega
      rw [e, BitVec.toNat_ofNat]
      omega
    xrun hk
    xcut .scan
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hbx, hD, hps, hacR, hacP, hrS, h8, h10⟩, ⟨hnz, hL⟩, hjl, hjb,
        rfl, by simp, by simp⟩
    · exact hm
    · exact m_bit_scan _ _

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem r_scan {k : Nat} (hk : XInfixAt codeSub k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (lpuSubsetC.Outcome 0 x R ra t) .scan := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hbx, hD, hps, hacR, hacP, hrS, h8, h10⟩, ⟨hnz, hL⟩, hjl, hjb, hdx, hi,
    hno⟩ := hpre
  have hdi' : s.regs.rdi.toBitVec = t.regs.rdi.toBitVec := by rw [hdi]
  have hkl : (x.pv.getD 0 0#32).toNat + 1 = x.pv.length := hps.2
  have hk32 := pv_count_lt x.pv
  have hDj : (x.dw.getD s.regs.rcx.toBitVec.toNat 0#32).toNat = x.D[s.regs.rcx.toBitVec.toNat] :=
    DictOK.get hD.2.2 hjl
  xrun hk
  ·
    rename_i hne
    have hlt := idx_lt h8 hi hne
    have hlt1 : s.regs.r9.toBitVec.toNat + 1 < x.pv.length := by omega
    have hrd := rd_pv (A := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) (B := DCells x) (R := R)
      (j := s.regs.r9.toBitVec) hdi' hlt1
    have hra : X86WP.RdOK (s.regs.rdi.toBitVec + s.regs.r9.toBitVec * 4#64 + 4#64) 4 := by
      rw [hdi']
      refine X86WP.RdOK.within hacP ?_
      have e : t.regs.rdi.toBitVec + s.regs.r9.toBitVec * 4#64 + 4#64 - t.regs.rdi.toBitVec =
          BitVec.ofNat 64 (4 * (s.regs.r9.toBitVec.toNat + 1)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        omega
      rw [e, BitVec.toNat_ofNat]
      omega
    have hs9 := succ_toNat hlt (by omega)
    have hj64 : s.regs.rcx.toBitVec.toNat < 64 := by have := hD.1; omega
    have hsh : (BitVec.extractLsb' 0 8 s.regs.rcx.toBitVec).toNat &&& 63 = s.regs.rcx.toBitVec.toNat :=
      shamt_eq hj64
    have hinOf : x.pv.getD (s.regs.r9.toBitVec.toNat + 1) 0#32 = BitVec.setWidth 32 s.regs.rdx.toBitVec →
        ∃ hj : s.regs.rcx.toBitVec.toNat < x.D.length, x.D[s.regs.rcx.toBitVec.toNat] ∈ names x.pv := by
      intro heq2
      refine ⟨hjl, ?_⟩
      rw [← hDj]
      have hw : x.pv.getD (s.regs.r9.toBitVec.toNat + 1) 0#32 = x.dw.getD s.regs.rcx.toBitVec.toNat 0#32 := by
        rw [← hdx]; exact heq2
      rw [← names_take_all hps]
      refine List.mem_of_mem_take (i := s.regs.r9.toBitVec.toNat + 1) ?_
      rw [List.take_take, Nat.min_eq_left (by omega), names_take_succ hlt1, hw]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    have hdec := xor_bit_lt hj64 hjb
    xrun hk
    ·
      have hne2 : (x.pv.getD (s.regs.r9.toBitVec.toNat + 1) 0#32 == BitVec.setWidth 32 s.regs.rdx.toBitVec) =
          false := by
        assumption
      xcut .scan
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hbx, hD, hps, hacR, hacP, hrS, h8, h10⟩, ⟨hnz, hL⟩, hjl, hjb, hdx,
          ?_, ?_⟩
        · show (s.regs.r9.toBitVec + 1#64).toNat ≤ _
          rw [hs9]; omega
        · show _ ∉ List.take (s.regs.r9.toBitVec + 1#64).toNat (names x.pv)
          rw [hs9, names_take_succ hlt1]
          intro hmem
          rcases List.mem_append.mp hmem with h | h
          · exact hno h
          · rw [List.mem_singleton] at h
            have hw : x.pv.getD (s.regs.r9.toBitVec.toNat + 1) 0#32 = BitVec.setWidth 32 s.regs.rdx.toBitVec := by
              rw [hdx]; exact (BitVec.toNat_inj.mp h).symm
            rw [hw] at hne2
            simp at hne2
      · exact hm
      · show _ + (_ - (s.regs.r9.toBitVec + 1#64).toNat) < _
        rw [hs9]
        exact m_scan _ _ _ hlt
    ·
      have heq2 : x.pv.getD (s.regs.r9.toBitVec.toNat + 1) 0#32 = BitVec.setWidth 32 s.regs.rdx.toBitVec := by
        assumption
      have hLc := maskIn_clear (r := s.regs.rsi.toBitVec) hj64 (hinOf heq2)
      have hnz' : s.regs.rsi.toBitVec ^^^ 1#64 <<< ((BitVec.extractLsb' 0 8 s.regs.rcx.toBitVec).toNat &&& 63) ≠
          0#64 := by
        have hb : (s.regs.rsi.toBitVec ^^^ 1#64 <<< ((BitVec.extractLsb' 0 8 s.regs.rcx.toBitVec).toNat &&& 63) ==
            0#64) = false := by
          assumption
        intro h
        rw [h] at hb
        exact absurd hb (by decide)
      rw [hsh] at hnz'
      xcut .bit
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hbx, hD, hps, hacR, hacP, hrS, h8, h10⟩, ?_, ?_⟩
        · rw [hsh]; exact hnz'
        · rw [hsh]; exact hL.trans hLc
      · exact hm
      · rw [hsh]
        exact m_scan_bit _ _ _ _ hdec
    ·
      have heq2 : x.pv.getD (s.regs.r9.toBitVec.toNat + 1) 0#32 = BitVec.setWidth 32 s.regs.rdx.toBitVec := by
        assumption
      have hLc := maskIn_clear (r := s.regs.rsi.toBitVec) hj64 (hinOf heq2)
      have hz' : s.regs.rsi.toBitVec ^^^ 1#64 <<< ((BitVec.extractLsb' 0 8 s.regs.rcx.toBitVec).toNat &&& 63) =
          0#64 := by
        first
        | assumption
        | exact beq_iff_eq.mp (by assumption)
      rw [hsh] at hz'
      xend
      rw [hsp] at hm
      refine ls_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ⟨?_, hdi⟩ hm
      refine ⟨true, ?_, rfl⟩
      rw [hL, hLc, hz']
      exact ⟨fun _ => maskIn_zero _ _, fun _ => rfl⟩
  ·
    have heq : s.regs.r9.toBitVec = s.regs.r8.toBitVec := by assumption
    have hik : s.regs.r9.toBitVec.toNat = (x.pv.getD 0 0#32).toNat := by rw [heq]; exact h8
    rw [hik, names_take_all hps] at hno
    xend
    rw [hsp] at hm
    refine ls_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ⟨?_, hdi⟩ hm
    refine ⟨false, ?_, rfl⟩
    rw [hL]
    exact ⟨fun h => absurd h (by decide),
      fun h => absurd h (maskIn_fail hjb (fun ⟨_, hmem⟩ => hno (by rw [hDj]; exact hmem)))⟩

/-- **`lpu_subset` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem lpuSubset_meets_code {k : Nat} (hk : XInfixAt codeSub k) :
    lpuSubsetC.Meets 0 (Kraken.Labels.label! "lpu_subset") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  refine (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .bit => r_bit hk x R ra t | .scan => r_scan hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, hargs, hacc,
      hstk.ret (by decide)⟩ ?_
  refine SepProp.Satisfies.mono ?_ hmem
  simp only [lpuSubsetC]
  xent

/-- **`lpu_subset` meets `lpuSubsetC`**: the code the reader reads from the text (the last function of `lpu.s`),
placed anywhere in any host program, for every input, every caller's frame and return address. -/
theorem lpu_subset_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.lpu k) :
    lpuSubsetC.Meets 0 (Kraken.Labels.label! "lpu_subset") := by
  rw [ConLecheX86.Hand.Prove.Lpu.Code.code_eq_text] at hk
  exact lpuSubset_meets_code hk.append_right

end ConLecheX86.Hand.Prove.Lpu.Sub
