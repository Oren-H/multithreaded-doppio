import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.Pilot.Words
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.Prove.Nat.Limbs
import AsmRead

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.Nat.And

open ConLecheX86 ConLecheX86.Limbs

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
def AndResult (x : Args) (r : BitVec 64) (o' : List (BitVec 64)) : Prop :=
  o'.length = x.o.length ∧
  if x.o.length < min x.a.length x.b.length then r = NOFIT ∧ o' = x.o
  else r.toNat ≤ min x.a.length x.b.length ∧
    natOfWords (o'.take r.toNat) = (natOfWords x.a &&& natOfWords x.b) ∧
    Canonical (o'.take r.toNat) ∧
    o'.drop (min x.a.length x.b.length) = x.o.drop (min x.a.length x.b.length)

/-- The contract of `nat_and` (System V: rdi a.ptr, rsi a.len, rdx b.ptr, rcx b.len, r8 out.ptr, r9 out.cap).
`a` and `b` are lent read-only and may overlap; `out` is owned. No stack beyond the return cell. -/
def natAndC [XHost] : Contract Args where
  pre x _ := (x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.po ↦₆₄* x.o)
  args x t := t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧
    t.regs.rdx.toBitVec = x.pb ∧ t.regs.rcx.toBitVec = BitVec.ofNat 64 x.b.length ∧
    t.regs.r8.toBitVec = x.po ∧ t.regs.r9.toBitVec = BitVec.ofNat 64 x.o.length ∧
    x.a.length < 2 ^ 53 ∧ x.b.length < 2 ^ 53 ∧ x.o.length < 2 ^ 53
  acc x _ := X86WP.RdOK x.pa (8 * x.a.length) ∧ X86WP.RdOK x.pb (8 * x.b.length) ∧
    X86WP.WrOK x.po (8 * x.o.length)
  post x _ s := ∃∗ o' : List (BitVec 64), ⌜AndResult x s.regs.rax.toBitVec o'⌝ ∗
    ((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.po ↦₆₄* o'))

/-! ## The loop in Lean: what the code computes, word by word -/

/-- The word operation of the loop. -/
def andW (u v : BitVec 64) : BitVec 64 := u &&& v

theorem andW_toNat (u v : BitVec 64) : (andW u v).toNat = Nat.bitwise and u.toNat v.toNat :=
  toNat_and_bitwise u v

/-! ## Candidates for Limbs -/

/-- The strip loop's exit, for the words of a word-wise loop run to `n` in front of the old buffer: the
returned `r` and the buffer give the number `Nat.bitwise f` of the inputs, canonical, with the words past `n`
those of the old buffer. -/
theorem strip_result (op : BitVec 64 → BitVec 64 → BitVec 64) (f : Bool → Bool → Bool)
    (hf : f false false = false) (hop : ∀ u v : BitVec 64, (op u v).toNat = Nat.bitwise f u.toNat v.toNat)
    (A B o : List (BitVec 64)) (n r : Nat) (hrn : r ≤ n) (hno : n ≤ o.length)
    (hz : ∀ j, r ≤ j → j < n → (opLoop op A B n ++ o.drop n).getD j 0#64 = 0#64)
    (htop : r = 0 ∨ (opLoop op A B n ++ o.drop n).getD (r - 1) 0#64 ≠ 0#64) :
    (opLoop op A B n ++ o.drop n).length = o.length ∧
    natOfWords ((opLoop op A B n ++ o.drop n).take r) =
      Nat.bitwise f (natOfWords (A.take n)) (natOfWords (B.take n)) ∧
    Canonical ((opLoop op A B n ++ o.drop n).take r) ∧
    (opLoop op A B n ++ o.drop n).drop n = o.drop n := by
  have hl := opLoop_length op A B n
  have hlen : (opLoop op A B n ++ o.drop n).length = o.length := by
    rw [List.length_append, List.length_drop, hl]; omega
  obtain ⟨hv, hc⟩ := strip_exit (opLoop op A B n ++ o.drop n) hrn (by omega) hz htop
  refine ⟨hlen, ?_, hc, List.drop_left' hl⟩
  rw [hv, List.take_left' hl, opLoop_value op f hf hop]

/-! ## Machine words -/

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

/-! ## The strip's load: the cell `r - 1` of the out buffer at the address `po + r * 8 - 8` -/

theorem words_splitTop (a j : BitVec 64) (ws : List (BitVec 64)) (h0 : 0 < j.toNat) (hj : j.toNat ≤ ws.length) :
    (a ↦₆₄* ws) =
      (a ↦₆₄* ws.take (j.toNat - 1)) ∗ ((a + j * 8#64 - 8#64) ↦₆₄ ws.getD (j.toNat - 1) 0#64) ∗
        ((a + j * 8#64) ↦₆₄* ws.drop j.toNat) := by
  have hj1 : (j - 1#64).toNat = j.toNat - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h := ConLecheX86.WordArrays.words_splitB a (j - 1#64) ws (by omega)
  have e1 : a + (j - 1#64) * 8#64 = a + j * 8#64 - 8#64 := by
    rw [BitVec.mul_comm (j - 1#64), BitVec.mul_sub, BitVec.mul_one, BitVec.mul_comm 8#64 j,
      BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have e2 : a + j * 8#64 - 8#64 + 8#64 = a + j * 8#64 := BitVec.sub_add_cancel _ _
  rw [hj1, e1, e2, Nat.sub_add_cancel h0] at h
  exact h

/-! ## The results -/

theorem result_nofit (x : Args) (hfit : x.o.length < min x.a.length x.b.length) :
    AndResult x NOFIT x.o := by
  unfold AndResult
  exact ⟨rfl, by rw [ite_eq_left_of_eq_true _ _ (eq_true hfit)]; exact ⟨rfl, rfl⟩⟩

/-- The number of words the loop writes: the shorter input's length. -/
def Args.n (x : Args) : Nat := min x.a.length x.b.length

/-- The out buffer at the strip: the loop's words in front of the old buffer. -/
def Args.W (x : Args) : List (BitVec 64) := opLoop andW x.a x.b x.n ++ x.o.drop x.n

theorem result_strip (x : Args) (r : BitVec 64) (hrn : r.toNat ≤ x.n) (hno : x.n ≤ x.o.length)
    (hz : ∀ j, r.toNat ≤ j → j < x.n → x.W.getD j 0#64 = 0#64)
    (htop : r.toNat = 0 ∨ x.W.getD (r.toNat - 1) 0#64 ≠ 0#64) :
    AndResult x r x.W := by
  obtain ⟨hlen, hv, hc, hd⟩ := strip_result andW and rfl andW_toNat x.a x.b x.o x.n r.toNat hrn hno hz htop
  unfold AndResult
  refine ⟨hlen, ?_⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by unfold Args.n at hno; omega))]
  refine ⟨hrn, ?_, hc, hd⟩
  rw [Args.W, hv]
  show _ = Nat.land _ _
  rw [land_take_min x.a x.b x.n rfl]
  rfl

/-! ## The cut table -/

variable [XHost]

/-- The access facts at the loop head, at the registers that hold the buffers. -/
def Acc (x : Args) (s : MachineData) : Prop :=
  X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) ∧ X86WP.RdOK s.regs.rdx.toBitVec (8 * x.b.length) ∧
  X86WP.WrOK s.regs.r8.toBitVec (8 * x.o.length) ∧ X86WP.RdOK s.regs.rsp.toBitVec 8

/-- A return of `nat_and`: what the contract's outcome asks, from the result relation and the memory. -/
theorem and_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} (o' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : AndResult x st.regs.rax.toBitVec o')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.po ↦₆₄* o')) ∗ R)) :
    natAndC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [natAndC, BitVec.sub_zero]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono (SepProp.entails_refl _) ?_)
  refine SepProp.sepConj_mono_left ?_
  exact X86WP.Heap.Entails.sepExists_right o' (SepProp.pure_intro hres)

end ConLecheX86.Prove.Nat.And
