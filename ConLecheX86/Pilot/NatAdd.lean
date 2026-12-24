import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.Isa.Carry
import ConLecheX86.Pilot.Words
import ConLecheX86.Pilot.WordArrays
import AsmRead

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Pilot

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

/-! ## The contract -/

/-- `NOFIT = 2^64 - 1`: the result does not fit in the caller's buffer. -/
def NOFIT : BitVec 64 := BitVec.allOnes 64

/-- The ghost values of a call: the three buffers' addresses and the words they hold at entry. -/
structure Args where
  pa : BitVec 64
  pb : BitVec 64
  po : BitVec 64
  a : List (BitVec 64)
  b : List (BitVec 64)
  o : List (BitVec 64)

/-- What the caller reads after the call: the returned `r` and the out buffer's words `o'`. -/
def AddResult (x : Args) (r : BitVec 64) (o' : List (BitVec 64)) : Prop :=
  o'.length = x.o.length ∧
  if x.o.length ≤ max x.a.length x.b.length then r = NOFIT ∧ o' = x.o
  else r.toNat ≤ x.o.length ∧
    natOfWords (o'.take r.toNat) = Nat.add (natOfWords x.a) (natOfWords x.b) ∧
    o'.drop r.toNat = x.o.drop r.toNat ∧
    (Canonical x.a → Canonical x.b → Canonical (o'.take r.toNat))

/-- The contract of `pilot_nat_add` (System V: rdi a.ptr, rsi a.len, rdx b.ptr, rcx b.len, r8 out.ptr,
r9 out.cap). `a` and `b` are lent read-only and may overlap; `out` is owned. No stack beyond the return cell. -/
def natAddC [XHost] : Contract Args where
  pre x _ := (x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.po ↦₆₄* x.o)
  args x t := t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧
    t.regs.rdx.toBitVec = x.pb ∧ t.regs.rcx.toBitVec = BitVec.ofNat 64 x.b.length ∧
    t.regs.r8.toBitVec = x.po ∧ t.regs.r9.toBitVec = BitVec.ofNat 64 x.o.length ∧
    x.a.length < 2 ^ 53 ∧ x.b.length < 2 ^ 53 ∧ x.o.length < 2 ^ 53
  post x _ s := ∃∗ o' : List (BitVec 64), ⌜AddResult x s.regs.rax.toBitVec o'⌝ ∗
    ((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.po ↦₆₄* o'))
  acc x _ := X86WP.RdOK x.pa (8 * x.a.length) ∧ X86WP.RdOK x.pb (8 * x.b.length) ∧
    X86WP.WrOK x.po (8 * x.o.length)

/-! ## The loop in Lean: what the code computes, word by word -/

/-- The words and the carry after `i` iterations: word `j` is `A[j] + B[j] + carry` (missing words read as 0). -/
def addLoop (A B : List (BitVec 64)) : Nat → List (BitVec 64) × Bool
  | 0 => ([], false)
  | i + 1 =>
    let r := addLoop A B i
    let s := (A.getD i 0#64).toNat + (B.getD i 0#64).toNat + r.2.toNat
    (r.1 ++ [BitVec.ofNat 64 s], decide (2 ^ 64 ≤ s))

theorem addLoop_length (A B : List (BitVec 64)) : ∀ i, (addLoop A B i).1.length = i
  | 0 => rfl
  | i + 1 => by simp only [addLoop, List.length_append, addLoop_length A B i, List.length_singleton]

/-- The loop's words and carry hold the sum of the two prefixes. -/
theorem addLoop_value (A B : List (BitVec 64)) : ∀ i,
    natOfWords (addLoop A B i).1 + (addLoop A B i).2.toNat * 2 ^ (64 * i) =
      natOfWords (A.take i) + natOfWords (B.take i)
  | 0 => by simp [addLoop]
  | i + 1 => by
    have ih := addLoop_value A B i
    have hc : (addLoop A B i).2.toNat ≤ 1 := by cases (addLoop A B i).2 <;> decide
    have key := add_step (addLoop A B i).1 A B i (addLoop A B i).2.toNat (addLoop_length A B i) ih
    simp only at key
    simp only [addLoop]
    have hx := (A.getD i 0#64).isLt
    have hy := (B.getD i 0#64).isLt
    have hd : ((A.getD i 0#64).toNat + (B.getD i 0#64).toNat + (addLoop A B i).2.toNat) / 2 ^ 64 =
        (decide (2 ^ 64 ≤ (A.getD i 0#64).toNat + (B.getD i 0#64).toNat + (addLoop A B i).2.toNat)).toNat := by
      by_cases h : 2 ^ 64 ≤ (A.getD i 0#64).toNat + (B.getD i 0#64).toNat + (addLoop A B i).2.toNat
      · simp only [h, decide_true, Bool.toNat_true]; omega
      · simp only [h, decide_false, Bool.toNat_false]; omega
    rw [← hd]; exact key

theorem addLoop_succ_fst (A B : List (BitVec 64)) (i : Nat) :
    (addLoop A B (i + 1)).1 = (addLoop A B i).1 ++
      [BitVec.ofNat 64 ((A.getD i 0#64).toNat + (B.getD i 0#64).toNat + (addLoop A B i).2.toNat)] := rfl

/-! ## Machine words of the loop -/

theorem addLoop_comm (A B : List (BitVec 64)) : ∀ i, addLoop B A i = addLoop A B i
  | 0 => rfl
  | i + 1 => by simp only [addLoop, addLoop_comm A B i, Nat.add_comm (B.getD i 0#64).toNat]

theorem ult_ofNat_ofNat {m n : Nat} (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 m).ult (BitVec.ofNat 64 n) = decide (m < n) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn]

theorem getD_of_le (B : List (BitVec 64)) {i : Nat} (h : B.length ≤ i) : B.getD i 0#64 = 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

/-! ## The out buffer, word by word -/

theorem out_take (W o : List (BitVec 64)) {i : Nat} (hW : W.length = i) : (W ++ o.drop i).take i = W :=
  List.take_left' hW

theorem out_drop (W o : List (BitVec 64)) {i : Nat} (hW : W.length = i) :
    (W ++ o.drop i).drop (i + 1) = o.drop (i + 1) := by
  subst hW; simp [List.drop_append, List.drop_drop, Nat.add_comm]

theorem new_take (W o : List (BitVec 64)) (v : BitVec 64) {i : Nat} (hW : W.length = i) :
    ((W ++ [v]) ++ o.drop (i + 1)).take i = W := by
  subst hW; rw [List.append_assoc, List.take_left' rfl]

theorem new_getD (W o : List (BitVec 64)) (v : BitVec 64) {i : Nat} (hW : W.length = i) :
    ((W ++ [v]) ++ o.drop (i + 1)).getD i 0#64 = v := by
  subst hW; simp [List.getD_eq_getElem?_getD]

theorem new_drop (W o : List (BitVec 64)) (v : BitVec 64) {i : Nat} (hW : W.length = i) :
    ((W ++ [v]) ++ o.drop (i + 1)).drop (i + 1) = o.drop (i + 1) :=
  List.drop_left' (by simp [hW])

/-! ## The results at the loop's exit -/

theorem result_nofit (x : Args) (hfit : x.o.length ≤ max x.a.length x.b.length) :
    AddResult x NOFIT x.o := by
  unfold AddResult
  exact ⟨rfl, by rw [ite_eq_left_of_eq_true _ _ (eq_true hfit)]; exact ⟨rfl, rfl⟩⟩

theorem result_nocarry (x : Args) (n : Nat) (hN : max x.a.length x.b.length = n) (hn : n < 2 ^ 64)
    (hfit : ¬x.o.length ≤ n) (hc : (addLoop x.a x.b n).2 = false) :
    AddResult x (BitVec.ofNat 64 n) ((addLoop x.a x.b n).1 ++ x.o.drop n) := by
  have hl := addLoop_length x.a x.b n
  have hv := addLoop_value x.a x.b n
  rw [hc] at hv
  simp only [Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at hv
  have hna : x.a.length ≤ n := hN ▸ Nat.le_max_left _ _
  have hnb : x.b.length ≤ n := hN ▸ Nat.le_max_right _ _
  have hr : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
  unfold AddResult
  refine ⟨by rw [List.length_append, List.length_drop, hl]; omega, ?_⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (hN ▸ hfit)), hr]
  have hval : natOfWords (addLoop x.a x.b n).1 = natOfWords x.a + natOfWords x.b := by
    rw [hv, natOfWords_take_of_le _ hna, natOfWords_take_of_le _ hnb]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [List.take_left' hl, hval]; rfl
  · rw [List.drop_left' hl]
  · intro hca hcb
    rw [List.take_left' hl]
    apply canonical_of_ge
    by_cases hn0 : n = 0
    · exact Or.inl (List.eq_nil_of_length_eq_zero (hl.trans hn0))
    · refine Or.inr ?_
      rw [hl, hval]
      rcases Nat.le_total x.b.length x.a.length with hab | hab
      · have hla : x.a.length = n := by omega
        have hane : x.a ≠ [] := fun h => by rw [h] at hla; simp at hla; omega
        have := natOfWords_ge_of_canonical x.a hca hane
        rw [hla] at this; omega
      · have hlb : x.b.length = n := by omega
        have hbne : x.b ≠ [] := fun h => by rw [h] at hlb; simp at hlb; omega
        have := natOfWords_ge_of_canonical x.b hcb hbne
        rw [hlb] at this; omega

theorem result_carry (x : Args) (n : Nat) (hN : max x.a.length x.b.length = n) (hn : n + 1 < 2 ^ 64)
    (hfit : ¬x.o.length ≤ n) (hc : (addLoop x.a x.b n).2 = true) :
    AddResult x (BitVec.ofNat 64 (n + 1)) (((addLoop x.a x.b n).1 ++ [1#64]) ++ x.o.drop (n + 1)) := by
  have hl := addLoop_length x.a x.b n
  have hv := addLoop_value x.a x.b n
  rw [hc] at hv
  simp only [Bool.toNat_true, Nat.one_mul] at hv
  have hna : x.a.length ≤ n := hN ▸ Nat.le_max_left _ _
  have hnb : x.b.length ≤ n := hN ▸ Nat.le_max_right _ _
  have hr : (BitVec.ofNat 64 (n + 1)).toNat = n + 1 := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
  have hl1 : ((addLoop x.a x.b n).1 ++ [1#64]).length = n + 1 := by
    rw [List.length_append, hl, List.length_singleton]
  unfold AddResult
  refine ⟨by rw [List.length_append, List.length_append, List.length_drop, hl]; simp; omega, ?_⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (hN ▸ hfit)), hr]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [List.take_left' hl1, natOfWords_concat, hl]
    show _ = natOfWords x.a + natOfWords x.b
    rw [← natOfWords_take_of_le _ hna, ← natOfWords_take_of_le _ hnb, ← hv]
    simp only [BitVec.toNat_ofNat, Nat.one_mod, Nat.mul_one]
  · rw [List.drop_left' hl1]
  · intro _ _
    rw [List.take_left' hl1]
    apply canonical_of_ge
    refine Or.inr ?_
    rw [hl1, Nat.add_sub_cancel, natOfWords_concat, hl]
    simp only [BitVec.toNat_ofNat, Nat.one_mod, Nat.mul_one]
    omega

/-! ## The cut table -/

/-- The two inputs in the loop's order: `A` the longer (after the entry's swap when `sw`). -/
def Args.A (x : Args) (sw : Bool) : List (BitVec 64) := if sw then x.b else x.a
def Args.B (x : Args) (sw : Bool) : List (BitVec 64) := if sw then x.a else x.b
def Args.pA (x : Args) (sw : Bool) : BitVec 64 := if sw then x.pb else x.pa
def Args.pB (x : Args) (sw : Bool) : BitVec 64 := if sw then x.pa else x.pb

theorem max_sw (x : Args) (sw : Bool) (h : (x.B sw).length ≤ (x.A sw).length) :
    max x.a.length x.b.length = (x.A sw).length := by
  cases sw <;> simp only [Args.A, Args.B, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega

theorem addLoop_sw (x : Args) (sw : Bool) (n : Nat) : addLoop (x.A sw) (x.B sw) n = addLoop x.a x.b n := by
  cases sw
  · rfl
  · exact addLoop_comm x.a x.b n

theorem arrays_sw (x : Args) (sw : Bool) (P : SepProp) :
    ((x.pA sw ↦₆₄ᵣ* x.A sw) ∗ (x.pB sw ↦₆₄ᵣ* x.B sw) ∗ P) = ((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ P) := by
  cases sw
  · rfl
  · exact SepProp.sepConj_left_comm _ _ _

variable [XHost]

/-- The access facts at the loop's cuts, at the registers that hold the buffers. -/
def Acc (x : Args) (sw : Bool) (s : MachineData) : Prop :=
  X86WP.RdOK s.regs.rdi.toBitVec (8 * (x.A sw).length) ∧ X86WP.RdOK s.regs.rdx.toBitVec (8 * (x.B sw).length) ∧
  X86WP.WrOK s.regs.r8.toBitVec (8 * x.o.length) ∧ X86WP.RdOK s.regs.rsp.toBitVec 8

/-- A return of `pilot_nat_add`: what the contract's outcome asks, from the result relation and the memory. -/
theorem na_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} (o' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : AddResult x st.regs.rax.toBitVec o')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.po ↦₆₄* o')) ∗ R)) :
    natAddC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [natAddC, BitVec.sub_zero]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono (SepProp.entails_refl _) ?_)
  refine SepProp.sepConj_mono_left ?_
  exact X86WP.Heap.Entails.sepExists_right o' (SepProp.pure_intro hres)

end ConLecheX86.Pilot
