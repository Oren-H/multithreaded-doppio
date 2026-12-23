import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.Pilot.Words
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.Prove.Nat.Limbs
import ConLecheX86Text.Nat6

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.Nat.And

open ConLecheX86 ConLecheX86.Limbs

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

def b0 : Program := ⸨prog|
nat_and:
  cmpq %rcx, %rsi
  jbe nat_and__min
  movq %rcx, %rsi⸩

def b1 : Program := ⸨prog|
nat_and__min:
  cmpq %rsi, %r9
  jb nat_and__nofit
  xorl %r10d, %r10d⸩

def b2 : Program := ⸨prog|
nat_and__loop:
  cmpq %rsi, %r10
  jae nat_and__end
  movq (%rdi,%r10,8), %rax
  andq (%rdx,%r10,8), %rax
  movq %rax, (%r8,%r10,8)
  incq %r10
  jmp nat_and__loop⸩

def b3 : Program := ⸨prog|
nat_and__end:
  movq %rsi, %rax⸩

def b4 : Program := ⸨prog|
nat_and__strip:
  testq %rax, %rax
  je nat_and__done
  cmpq $0, -8(%r8,%rax,8)
  jne nat_and__done
  decq %rax
  jmp nat_and__strip⸩

def b5 : Program := ⸨prog|
nat_and__done:
  retq⸩

def b6 : Program := ⸨prog|
nat_and__nofit:
  movq $-1, %rax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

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

theorem ult_ofNat (j : BitVec 64) {n : Nat} (hn : n < 2 ^ 64) :
    j.ult (BitVec.ofNat 64 n) = decide (j.toNat < n) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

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

inductive Cut | entry | loop | strip

variable [XHost]

/-- The access facts at the loop head, at the registers that hold the buffers. -/
def Acc (x : Args) (s : MachineData) : Prop :=
  X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) ∧ X86WP.RdOK s.regs.rdx.toBitVec (8 * x.b.length) ∧
  X86WP.WrOK s.regs.r8.toBitVec (8 * x.o.length) ∧ X86WP.RdOK s.regs.rsp.toBitVec 8

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "nat_and" | .loop => "nat_and__loop" | .strip => "nat_and__strip"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        natAndC.args x s ∧ natAndC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .loop => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi.toBitVec = x.pa ∧ s.regs.rdx.toBitVec = x.pb ∧ s.regs.r8.toBitVec = x.po ∧
        s.regs.rsi.toBitVec = BitVec.ofNat 64 x.n ∧ x.n ≤ x.o.length ∧ x.o.length < 2 ^ 53 ∧
        s.regs.r10.toBitVec.toNat ≤ x.n ∧ Acc x s
    | .strip => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.r8.toBitVec = x.po ∧ x.n ≤ x.o.length ∧ x.o.length < 2 ^ 53 ∧
        s.regs.rax.toBitVec.toNat ≤ x.n ∧
        X86WP.WrOK s.regs.r8.toBitVec (8 * x.o.length) ∧ X86WP.RdOK s.regs.rsp.toBitVec 8 ∧
        ∀ j, s.regs.rax.toBitVec.toNat ≤ j → j < x.n → x.W.getD j 0#64 = 0#64
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (natAndC.pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((s.regs.rdi.toBitVec ↦₆₄ᵣ* x.a) ∗ (s.regs.rdx.toBitVec ↦₆₄ᵣ* x.b) ∗
          (s.regs.r8.toBitVec ↦₆₄* (opLoop andW x.a x.b s.regs.r10.toBitVec.toNat ++
            x.o.drop s.regs.r10.toBitVec.toNat))) ∗ R))
    | .strip => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (s.regs.r8.toBitVec ↦₆₄* x.W)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop => fun s => (x.n - s.regs.r10.toBitVec.toNat) + x.n + 1
    | .strip => fun s => s.regs.rax.toBitVec.toNat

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

theorem r_strip {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natAndC.Outcome 0 x R ra t) .strip := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hr8, hno, ho, hrn, hwO, hrS, hz⟩ := hpre
  have hWl : x.W.length = x.o.length := by
    rw [Args.W, List.length_append, List.length_drop, opLoop_length]; omega
  xrun hk
  ·
    rename_i hne
    have h0 : 0 < s.regs.rax.toBitVec.toNat := by
      have h1 : s.regs.rax.toBitVec ≠ 0#64 := by simpa using hne
      have h2 : s.regs.rax.toBitVec.toNat ≠ 0 := fun h => h1 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
      omega
    rw [words_splitTop _ s.regs.rax.toBitVec x.W h0 (by omega)]
    xrun hk
    ·
      rename_i h00
      have hdec : (s.regs.rax.toBitVec - 1#64).toNat = s.regs.rax.toBitVec.toNat - 1 := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      xcut .strip
      · refine ⟨hsp, hsaved, hdf, hkept, hr8, hno, ho, by rw [hdec]; omega, hwO, hrS, ?_⟩
        rw [hdec]
        exact strip_step x.W h0 hz h00
      · rw [words_splitTop _ s.regs.rax.toBitVec x.W h0 (by omega)]
        exact hm
      · rw [hdec]; omega
    ·
      rename_i hnz
      have hnz' : x.W.getD (s.regs.rax.toBitVec.toNat - 1) 0#64 ≠ 0#64 := by simpa using hnz
      xend
      rw [← words_splitTop _ s.regs.rax.toBitVec x.W h0 (by omega), hr8, hsp] at hm
      refine and_ret _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
      exact result_strip x _ hrn hno hz (Or.inr hnz')
  ·
    rename_i hz0
    have h0 : s.regs.rax.toBitVec.toNat = 0 := by rw [hz0]; rfl
    xend
    rw [hr8, hsp] at hm
    refine and_ret _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    exact result_strip x _ hrn hno hz (Or.inl h0)

theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natAndC.Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hsi, hno, ho, hi, hacc⟩ := hpre
  obtain ⟨hrA, hrB, hwO, hrS⟩ := hacc
  have hna : x.n ≤ x.a.length := Nat.min_le_left _ _
  have hnb : x.n ≤ x.b.length := Nat.min_le_right _ _
  have hsn : s.regs.rsi.toBitVec.toNat = x.n := by
    rw [hsi, BitVec.toNat_ofNat]; omega
  xrun hk
  ·
    rename_i hlt
    rw [hsi, ult_ofNat _ (by omega)] at hlt
    simp only [decide_eq_true_eq] at hlt
    have hlenO : s.regs.r10.toBitVec.toNat <
        (opLoop andW x.a x.b s.regs.r10.toBitVec.toNat ++ x.o.drop s.regs.r10.toBitVec.toNat).length := by
      simp only [List.length_append, List.length_drop, opLoop_length]; omega
    rw [ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec x.a (by omega),
      ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec x.b (by omega),
      ConLecheX86.WordArrays.words_splitB _ s.regs.r10.toBitVec _ hlenO,
      out_take _ _ (opLoop_length _ _ _ _), out_drop _ _ (opLoop_length _ _ _ _)]
    have hi1 : (s.regs.r10.toBitVec + 1#64).toNat = s.regs.r10.toBitVec.toNat + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    xrun hk
    xcut .loop
    · exact ⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hsi, hno, ho, by rw [hi1]; omega, hrA, hrB, hwO, hrS⟩
    · rw [hi1, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec x.a (by omega),
        ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec x.b (by omega)]
      have hlen' : s.regs.r10.toBitVec.toNat <
          (opLoop andW x.a x.b (s.regs.r10.toBitVec.toNat + 1) ++
            x.o.drop (s.regs.r10.toBitVec.toNat + 1)).length := by
        simp only [List.length_append, List.length_drop, opLoop_length]; omega
      rw [ConLecheX86.WordArrays.words_splitB _ s.regs.r10.toBitVec _ hlen', opLoop_succ,
        new_take _ _ _ (opLoop_length _ _ _ _), new_getD _ _ _ (opLoop_length _ _ _ _),
        new_drop _ _ _ (opLoop_length _ _ _ _)]
      have e : x.a.getD s.regs.r10.toBitVec.toNat 0#64 &&& x.b.getD s.regs.r10.toBitVec.toNat 0#64 =
          andW (x.a.getD s.regs.r10.toBitVec.toNat 0#64) (x.b.getD s.regs.r10.toBitVec.toNat 0#64) := rfl
      rw [e] at hm
      xsep hm
    · rw [hi1]; omega
  ·
    rename_i hge
    rw [hsi, ult_ofNat _ (by omega)] at hge
    simp only [decide_eq_false_iff_not] at hge
    have hn : s.regs.r10.toBitVec.toNat = x.n := by omega
    xcut .strip
    · exact ⟨hsp, hsaved, hdf, hkept, hr8, hno, ho, by rw [hsn]; exact Nat.le_refl _, hwO, hrS,
        fun j h1 h2 => absurd h2 (by rw [hsn] at h1; omega)⟩
    · rw [hdi, hdx, hn] at hm
      exact hm
    · rw [hsn]; omega

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natAndC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, hdx, hcx, hr8, hr9, ha53, hb53, ho53⟩, ⟨hra, hrb, hwo⟩, hrS⟩ :=
    hpre
  have hrA : X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) := hdi ▸ hra
  have hrB : X86WP.RdOK s.regs.rdx.toBitVec (8 * x.b.length) := hdx ▸ hrb
  have hwO : X86WP.WrOK s.regs.r8.toBitVec (8 * x.o.length) := hr8 ▸ hwo
  simp only [natAndC] at hmem
  xrun hk
  ·
    rename_i hle hfit _
    rw [hsi, hcx, ult_ofNat_ofNat (by omega) (by omega)] at hle
    rw [hsi, hr9, ult_ofNat_ofNat (by omega) (by omega)] at hfit
    simp only [decide_eq_false_iff_not] at hle hfit
    have hN : x.n = x.a.length := Nat.min_eq_left (by omega)
    xcut .loop
    · exact ⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, by rw [hsi, hN], by omega, ho53,
        show (0#64).toNat ≤ x.n from Nat.zero_le _, hrA, hrB, hwO, hrS⟩
    · simp only [opLoop, List.drop_zero, List.nil_append]
      simp only [natAndC] at hm
      rw [hdi, hdx, hr8]
      xsep hm
    · show x.n - 0 + x.n + 1 < 2 ^ 64; omega
  ·
    rename_i hle hfit
    rw [hsi, hcx, ult_ofNat_ofNat (by omega) (by omega)] at hle
    rw [hsi, hr9, ult_ofNat_ofNat (by omega) (by omega)] at hfit
    simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hle hfit
    xend
    rw [hsp] at hm
    refine and_ret x.o (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      (result_nofit x (by omega)) hm
  ·
    rename_i hlt hfit _
    rw [hsi, hcx, ult_ofNat_ofNat (by omega) (by omega)] at hlt
    rw [hcx, hr9, ult_ofNat_ofNat (by omega) (by omega)] at hfit
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hlt hfit
    have hN : x.n = x.b.length := Nat.min_eq_right (by omega)
    xcut .loop
    · exact ⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, by rw [hcx, hN], by omega, ho53,
        show (0#64).toNat ≤ x.n from Nat.zero_le _, hrA, hrB, hwO, hrS⟩
    · simp only [opLoop, List.drop_zero, List.nil_append]
      simp only [natAndC] at hm
      rw [hdi, hdx, hr8]
      xsep hm
    · show x.n - 0 + x.n + 1 < 2 ^ 64; omega
  ·
    rename_i hlt hfit
    rw [hsi, hcx, ult_ofNat_ofNat (by omega) (by omega)] at hlt
    rw [hcx, hr9, ult_ofNat_ofNat (by omega) (by omega)] at hfit
    simp only [decide_eq_true_eq] at hlt hfit
    xend
    rw [hsp] at hm
    refine and_ret x.o (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      (result_nofit x (by omega)) hm

/-- **`nat_and` meets its contract** on every host that holds its code, at every placement `k`: the
composition of the three regions. -/
theorem nat_and_meets_code {k : Nat} (hk : XInfixAt code k) :
    natAndC.Meets 0 (Kraken.Labels.label! "nat_and") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop => r_loop hk x R ra t | .strip => r_strip hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

end ConLecheX86.Prove.Nat.And
