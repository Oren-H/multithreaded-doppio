import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.Pilot.Words
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.Prove.Nat.Limbs
import ConLecheX86.Isa.Flags
import AsmRead

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86 ConLecheX86.Limbs

namespace ConLecheX86.Prove.Nat.Sub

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
def SubResult (x : Args) (r : BitVec 64) (o' : List (BitVec 64)) : Prop :=
  o'.length = x.o.length ∧
  if x.o.length < x.a.length then r = NOFIT ∧ o' = x.o
  else r.toNat ≤ x.a.length ∧
    natOfWords (o'.take r.toNat) = natOfWords x.a - natOfWords x.b ∧
    Canonical (o'.take r.toNat) ∧ o'.drop x.a.length = x.o.drop x.a.length

/-- The contract of `nat_sub` (System V: rdi a.ptr, rsi a.len, rdx b.ptr, rcx b.len, r8 out.ptr, r9 out.cap).
`a` and `b` are lent read-only and may overlap; `out` is owned. No stack beyond the return cell. -/
def natSubC [XHost] : Contract Args where
  pre x _ := (x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.po ↦₆₄* x.o)
  args x t := t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧
    t.regs.rdx.toBitVec = x.pb ∧ t.regs.rcx.toBitVec = BitVec.ofNat 64 x.b.length ∧
    t.regs.r8.toBitVec = x.po ∧ t.regs.r9.toBitVec = BitVec.ofNat 64 x.o.length ∧
    x.a.length < 2 ^ 53 ∧ x.b.length < 2 ^ 53 ∧ x.o.length < 2 ^ 53 ∧ Canonical x.a ∧ Canonical x.b
  post x _ s := ∃∗ o' : List (BitVec 64), ⌜SubResult x s.regs.rax.toBitVec o'⌝ ∗
    ((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.po ↦₆₄* o'))
  acc x _ := X86WP.RdOK x.pa (8 * x.a.length) ∧ X86WP.RdOK x.pb (8 * x.b.length) ∧
    X86WP.WrOK x.po (8 * x.o.length)

/-- `sbbq %r11, %rax` with `r11 = y`, `rax = x`: the borrow out. -/
theorem sbb_cf (x y : BitVec 64) (c : Bool) :
    (X86WP.Flags.sbb (w := .W64) x y c).cf = decide (x.toNat < y.toNat + c.toNat) :=
  ConLecheX86.Isa.sbb_cf_64 x y c

theorem ult_ofNat_ofNat {m n : Nat} (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 m).ult (BitVec.ofNat 64 n) = decide (m < n) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn]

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

/-! ## The results -/

theorem result_nofit (x : Args) (hfit : x.o.length < x.a.length) : SubResult x NOFIT x.o := by
  unfold SubResult
  exact ⟨rfl, by rw [ite_eq_left_of_eq_true _ _ (eq_true hfit)]; exact ⟨rfl, rfl⟩⟩

/-- The result 0, with the out buffer `o'` as long as `o` and unchanged from `|a|` on. -/
theorem result_zero (x : Args) (o' : List (BitVec 64)) (hfit : ¬x.o.length < x.a.length)
    (hlt : natOfWords x.a ≤ natOfWords x.b) (hl : o'.length = x.o.length)
    (hd : o'.drop x.a.length = x.o.drop x.a.length) : SubResult x 0#64 o' := by
  unfold SubResult
  refine ⟨hl, ?_⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false hfit)]
  refine ⟨Nat.zero_le _, ?_, Or.inl rfl, hd⟩
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.take_zero, natOfWords_nil]
  omega

theorem addr_top (a j : BitVec 64) (hj : 1 ≤ j.toNat) :
    a + BitVec.ofNat 64 (j.toNat - 1) * 8#64 = a + j * 8#64 - 8#64 := by
  apply BitVec.eq_of_toNat_eq
  have := j.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem addr_top_succ (a j : BitVec 64) (hj : 1 ≤ j.toNat) :
    a + BitVec.ofNat 64 (j.toNat - 1) * 8#64 + 8#64 = a + j * 8#64 := by
  apply BitVec.eq_of_toNat_eq
  have := j.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- An owned word array around cell `j - 1` (`j` a machine word, `1 ≤ j`), with the cell's address
`a + j * 8 - 8` (the form of the operand `-8(%a,%j,8)`). -/
theorem words_split_top (a j : BitVec 64) (ws : List (BitVec 64)) (hj : 1 ≤ j.toNat) (hjl : j.toNat ≤ ws.length) :
    (a ↦₆₄* ws) =
      (a ↦₆₄* ws.take (j.toNat - 1)) ∗ ((a + j * 8#64 - 8#64) ↦₆₄ ws.getD (j.toNat - 1) 0#64) ∗
        ((a + j * 8#64) ↦₆₄* ws.drop j.toNat) := by
  have h := ConLecheX86.WordArrays.words_split a ws (j.toNat - 1) (by omega)
  rw [addr_top_succ a j hj, addr_top a j hj, Nat.sub_add_cancel hj] at h
  exact h

/-- A return from the strip loop: `r` with the zero words `out[r, n)` and `r = 0` or `out[r-1] ≠ 0`. -/
theorem result_strip (x : Args) (r : BitVec 64) (hAo : x.a.length ≤ x.o.length) (hBA : x.b.length ≤ x.a.length)
    (hc : (subLoop x.a x.b x.a.length).2 = false) (hr : r.toNat ≤ x.a.length)
    (hz : ∀ j, r.toNat ≤ j → j < x.a.length →
      ((subLoop x.a x.b x.a.length).1 ++ x.o.drop x.a.length).getD j 0#64 = 0#64)
    (htop : r.toNat = 0 ∨
      ((subLoop x.a x.b x.a.length).1 ++ x.o.drop x.a.length).getD (r.toNat - 1) 0#64 ≠ 0#64) :
    SubResult x r ((subLoop x.a x.b x.a.length).1 ++ x.o.drop x.a.length) := by
  have hl := subLoop_length x.a x.b x.a.length
  have hL : ((subLoop x.a x.b x.a.length).1 ++ x.o.drop x.a.length).length = x.o.length := by
    rw [List.length_append, List.length_drop, hl]; omega
  obtain ⟨hv, hcan⟩ := strip_exit _ hr (by omega) hz htop
  unfold SubResult
  refine ⟨hL, ?_⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  refine ⟨hr, ?_, hcan, List.drop_left' hl⟩
  rw [hv, out_take _ _ hl, subLoop_exit_noborrow _ _ _ (Nat.le_refl _) hBA hc]

/-! ## The cut table -/

variable [XHost]

/-- The access facts at the loop's cuts, at the registers that hold the buffers. -/
def Acc (x : Args) (s : MachineData) : Prop :=
  X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) ∧ X86WP.RdOK s.regs.rdx.toBitVec (8 * x.b.length) ∧
  X86WP.WrOK s.regs.r8.toBitVec (8 * x.o.length) ∧ X86WP.RdOK s.regs.rsp.toBitVec 8

/-- A return of `nat_sub`: what the contract's outcome asks, from the result relation and the memory. -/
theorem ns_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} (o' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : SubResult x st.regs.rax.toBitVec o')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.po ↦₆₄* o')) ∗ R)) :
    natSubC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [natSubC, BitVec.sub_zero]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono (SepProp.entails_refl _) ?_)
  refine SepProp.sepConj_mono_left ?_
  exact X86WP.Heap.Entails.sepExists_right o' (SepProp.pure_intro hres)

end ConLecheX86.Prove.Nat.Sub
