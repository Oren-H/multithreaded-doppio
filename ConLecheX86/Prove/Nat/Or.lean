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

namespace ConLecheX86.Prove.Nat.Or

open ConLecheX86 ConLecheX86.Limbs

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

def b0 : Program := ⸨prog|
nat_or:
  cmpq %rcx, %rsi
  jae nat_or__ordered
  movq %rdi, %rax
  movq %rdx, %rdi
  movq %rax, %rdx
  movq %rsi, %rax
  movq %rcx, %rsi
  movq %rax, %rcx⸩

def b1 : Program := ⸨prog|
nat_or__ordered:
  cmpq %rsi, %r9
  jb nat_or__nofit
  xorl %r10d, %r10d⸩

def b2 : Program := ⸨prog|
nat_or__loop:
  cmpq %rsi, %r10
  jae nat_or__end
  xorl %r11d, %r11d
  cmpq %rcx, %r10
  jae nat_or__skipb
  movq (%rdx,%r10,8), %r11⸩

def b3 : Program := ⸨prog|
nat_or__skipb:
  orq (%rdi,%r10,8), %r11
  movq %r11, (%r8,%r10,8)
  incq %r10
  jmp nat_or__loop⸩

def b4 : Program := ⸨prog|
nat_or__end:
  movq %rsi, %rax
  retq⸩

def b5 : Program := ⸨prog|
nat_or__nofit:
  movq $-1, %rax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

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
def OrResult (x : Args) (r : BitVec 64) (o' : List (BitVec 64)) : Prop :=
  o'.length = x.o.length ∧
  if x.o.length < max x.a.length x.b.length then r = NOFIT ∧ o' = x.o
  else r.toNat = max x.a.length x.b.length ∧
    natOfWords (o'.take r.toNat) = (natOfWords x.a ||| natOfWords x.b) ∧
    Canonical (o'.take r.toNat) ∧
    o'.drop (max x.a.length x.b.length) = x.o.drop (max x.a.length x.b.length)

/-- The contract of `nat_or` (System V: rdi a.ptr, rsi a.len, rdx b.ptr, rcx b.len, r8 out.ptr, r9 out.cap).
`a` and `b` are lent read-only and may overlap; `out` is owned. No stack beyond the return cell. -/
def natOrC [XHost] : Contract Args where
  pre x _ := (x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.po ↦₆₄* x.o)
  args x t := t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧
    t.regs.rdx.toBitVec = x.pb ∧ t.regs.rcx.toBitVec = BitVec.ofNat 64 x.b.length ∧
    t.regs.r8.toBitVec = x.po ∧ t.regs.r9.toBitVec = BitVec.ofNat 64 x.o.length ∧
    x.a.length < 2 ^ 53 ∧ x.b.length < 2 ^ 53 ∧ x.o.length < 2 ^ 53 ∧
    Canonical x.a ∧ Canonical x.b
  post x _ s := ∃∗ o' : List (BitVec 64), ⌜OrResult x s.regs.rax.toBitVec o'⌝ ∗
    ((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.po ↦₆₄* o'))
  acc x _ := X86WP.RdOK x.pa (8 * x.a.length) ∧ X86WP.RdOK x.pb (8 * x.b.length) ∧
    X86WP.WrOK x.po (8 * x.o.length)

/-! ## The loop in Lean: what the code computes, word by word -/

/-- The word operation of the loop. -/
def orW (u v : BitVec 64) : BitVec 64 := u ||| v

theorem orW_toNat (u v : BitVec 64) : (orW u v).toNat = Nat.bitwise or u.toNat v.toNat :=
  toNat_or_bitwise u v

/-! ## Candidates for Limbs -/

/-- A word-wise loop of a commutative word operation does not see the order of its inputs. -/
theorem opLoop_comm (op : BitVec 64 → BitVec 64 → BitVec 64) (hc : ∀ u v, op u v = op v u)
    (A B : List (BitVec 64)) : ∀ i, opLoop op B A i = opLoop op A B i
  | 0 => rfl
  | i + 1 => by rw [opLoop_succ, opLoop_succ, opLoop_comm op hc A B i, hc]

/-- Word `j < i` of the loop's words. -/
theorem opLoop_getD (op : BitVec 64 → BitVec 64 → BitVec 64) (A B : List (BitVec 64)) :
    ∀ i j, j < i → (opLoop op A B i).getD j 0#64 = op (A.getD j 0#64) (B.getD j 0#64)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | i + 1, j, h => by
    rw [opLoop_succ, List.getD_eq_getElem?_getD]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · rw [List.getElem?_append_left (by rw [opLoop_length]; exact h'), ← List.getD_eq_getElem?_getD]
      exact opLoop_getD op A B i j h'
    · subst h'
      rw [List.getElem?_append_right (by rw [opLoop_length]; exact Nat.le_refl _), opLoop_length, Nat.sub_self]
      rfl

/-! ## Machine words -/

theorem ult_ofNat (j : BitVec 64) {n : Nat} (hn : n < 2 ^ 64) :
    j.ult (BitVec.ofNat 64 n) = decide (j.toNat < n) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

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

/-! ## The results -/

theorem result_nofit (x : Args) (hfit : x.o.length < max x.a.length x.b.length) :
    OrResult x NOFIT x.o := by
  unfold OrResult
  exact ⟨rfl, by rw [ite_eq_left_of_eq_true _ _ (eq_true hfit)]; exact ⟨rfl, rfl⟩⟩

/-- The or of two canonical lists, run to the longer length, is canonical. -/
theorem or_canonical (A B : List (BitVec 64)) (hA : Canonical A) (hBA : B.length ≤ A.length) :
    Canonical (opLoop orW A B A.length) := by
  by_cases h0 : A = []
  · subst h0; exact Or.inl rfl
  · have hl := opLoop_length orW A B A.length
    have hn : 0 < A.length := List.length_pos_iff.mpr h0
    have htop : (opLoop orW A B A.length).getD (A.length - 1) 0#64 ≠ 0#64 := by
      rw [opLoop_getD orW A B A.length (A.length - 1) (by omega)]
      intro hz
      have := (BitVec.or_eq_zero_iff.mp hz).1
      rcases hA with hA | hA
      · exact h0 hA
      · apply hA
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), ← this,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have := canonical_take_of_top (opLoop orW A B A.length) (r := A.length) (by omega) (Or.inr htop)
    rwa [List.take_of_length_le (by omega)] at this

theorem result_done (x : Args) (A B : List (BitVec 64)) (hAB : opLoop orW A B A.length = opLoop orW x.a x.b A.length)
    (hN : max x.a.length x.b.length = A.length) (hBA : B.length ≤ A.length) (hcA : Canonical A)
    (hn : A.length < 2 ^ 64) (hfit : A.length ≤ x.o.length) :
    OrResult x (BitVec.ofNat 64 A.length) (opLoop orW A B A.length ++ x.o.drop A.length) := by
  have hl := opLoop_length orW A B A.length
  have hr : (BitVec.ofNat 64 A.length).toNat = A.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
  have hna : x.a.length ≤ A.length := hN ▸ Nat.le_max_left _ _
  have hnb : x.b.length ≤ A.length := hN ▸ Nat.le_max_right _ _
  unfold OrResult
  refine ⟨by rw [List.length_append, List.length_drop, hl]; omega, ?_⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hr, hN]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [List.take_left' hl, hAB, opLoop_value_full orW or rfl orW_toNat x.a x.b A.length hna hnb]
    rfl
  · rw [List.take_left' hl]; exact or_canonical A B hcA hBA
  · rw [List.drop_left' hl]

/-! ## The cut table -/

/-- The two inputs in the loop's order: `A` the longer (after the entry's swap when `sw`). -/
def Args.A (x : Args) (sw : Bool) : List (BitVec 64) := if sw then x.b else x.a
def Args.B (x : Args) (sw : Bool) : List (BitVec 64) := if sw then x.a else x.b
def Args.pA (x : Args) (sw : Bool) : BitVec 64 := if sw then x.pb else x.pa
def Args.pB (x : Args) (sw : Bool) : BitVec 64 := if sw then x.pa else x.pb

theorem max_sw (x : Args) (sw : Bool) (h : (x.B sw).length ≤ (x.A sw).length) :
    max x.a.length x.b.length = (x.A sw).length := by
  cases sw <;> simp only [Args.A, Args.B, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega

theorem orLoop_sw (x : Args) (sw : Bool) (n : Nat) :
    opLoop orW (x.A sw) (x.B sw) n = opLoop orW x.a x.b n := by
  cases sw
  · rfl
  · exact opLoop_comm orW (fun u v => BitVec.or_comm u v) x.a x.b n

theorem arrays_sw (x : Args) (sw : Bool) (P : SepProp) :
    ((x.pA sw ↦₆₄ᵣ* x.A sw) ∗ (x.pB sw ↦₆₄ᵣ* x.B sw) ∗ P) = ((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ P) := by
  cases sw
  · rfl
  · exact SepProp.sepConj_left_comm _ _ _

inductive Cut | entry | loop (sw : Bool) | skipb (sw : Bool)

variable [XHost]

/-- The access facts at the loop's cuts, at the registers that hold the buffers. -/
def Acc (x : Args) (sw : Bool) (s : MachineData) : Prop :=
  X86WP.RdOK s.regs.rdi.toBitVec (8 * (x.A sw).length) ∧ X86WP.RdOK s.regs.rdx.toBitVec (8 * (x.B sw).length) ∧
  X86WP.WrOK s.regs.r8.toBitVec (8 * x.o.length) ∧ X86WP.RdOK s.regs.rsp.toBitVec 8

/-- What holds at the loop head and at `skipb`, besides the counter. -/
def LoopRegs (x : Args) (t : MachineData) (sw : Bool) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rdi.toBitVec = x.pA sw ∧ s.regs.rdx.toBitVec = x.pB sw ∧ s.regs.r8.toBitVec = x.po ∧
  s.regs.rsi.toBitVec = BitVec.ofNat 64 (x.A sw).length ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 (x.B sw).length ∧
  (x.B sw).length ≤ (x.A sw).length ∧ (x.A sw).length ≤ x.o.length ∧ x.o.length < 2 ^ 53 ∧
  Canonical (x.A sw)

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "nat_or" | .loop _ => "nat_or__loop" | .skipb _ => "nat_or__skipb"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        natOrC.args x s ∧ natOrC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .loop sw => fun s => LoopRegs x t sw s ∧ s.regs.r10.toBitVec.toNat ≤ (x.A sw).length ∧ Acc x sw s
    | .skipb sw => fun s => LoopRegs x t sw s ∧ s.regs.r10.toBitVec.toNat < (x.A sw).length ∧
        s.regs.r11.toBitVec = (x.B sw).getD s.regs.r10.toBitVec.toNat 0#64 ∧ Acc x sw s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (natOrC.pre x t.noMem ∗ R))
    | .loop sw => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((s.regs.rdi.toBitVec ↦₆₄ᵣ* x.A sw) ∗ (s.regs.rdx.toBitVec ↦₆₄ᵣ* x.B sw) ∗
          (s.regs.r8.toBitVec ↦₆₄* (opLoop orW (x.A sw) (x.B sw) s.regs.r10.toBitVec.toNat ++
            x.o.drop s.regs.r10.toBitVec.toNat))) ∗ R))
    | .skipb sw => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((s.regs.rdi.toBitVec ↦₆₄ᵣ* x.A sw) ∗ (s.regs.rdx.toBitVec ↦₆₄ᵣ* x.B sw) ∗
          (s.regs.r8.toBitVec ↦₆₄* (opLoop orW (x.A sw) (x.B sw) s.regs.r10.toBitVec.toNat ++
            x.o.drop s.regs.r10.toBitVec.toNat))) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop sw => fun s => 2 * ((x.A sw).length - s.regs.r10.toBitVec.toNat) + 1
    | .skipb sw => fun s => 2 * ((x.A sw).length - s.regs.r10.toBitVec.toNat)

/-- A return of `nat_or`: what the contract's outcome asks, from the result relation and the memory. -/
theorem or_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} (o' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : OrResult x st.regs.rax.toBitVec o')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.po ↦₆₄* o')) ∗ R)) :
    natOrC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [natOrC, BitVec.sub_zero]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono (SepProp.entails_refl _) ?_)
  refine SepProp.sepConj_mono_left ?_
  exact X86WP.Heap.Entails.sepExists_right o' (SepProp.pure_intro hres)

theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (sw : Bool) :
    (cuts x R ra t).Region (natOrC.Outcome 0 x R ra t) (.loop sw) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hsi, hcx, hBA, hAo, ho, hcA⟩, hi, hacc⟩ := hpre
  obtain ⟨hrA, hrB, hwO, hrS⟩ := hacc
  have hA53 : (x.A sw).length < 2 ^ 53 := by omega
  have hsn : s.regs.rsi.toBitVec.toNat = (x.A sw).length := by
    rw [hsi, BitVec.toNat_ofNat]; omega
  have hcn : s.regs.rcx.toBitVec.toNat = (x.B sw).length := by
    rw [hcx, BitVec.toNat_ofNat]; omega
  xrun hk
  ·
    rename_i hlt _ hge
    rw [hsi, ult_ofNat _ (by omega)] at hlt
    rw [hcx, ult_ofNat _ (by omega)] at hge
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hlt hge
    xcut (.skipb sw)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hsi, hcx, hBA, hAo, ho, hcA⟩, hlt,
        (getD_of_le _ (by omega)).symm, hrA, hrB, hwO, hrS⟩
    · exact hm
    · omega
  ·
    rename_i hlt _ hltB
    rw [hsi, ult_ofNat _ (by omega)] at hlt
    rw [hcx, ult_ofNat _ (by omega)] at hltB
    simp only [decide_eq_true_eq] at hlt hltB
    rw [ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec (x.B sw) hltB]
    xrun hk
    xcut (.skipb sw)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hsi, hcx, hBA, hAo, ho, hcA⟩, hlt, rfl, hrA, hrB, hwO, hrS⟩
    · rw [ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec (x.B sw) hltB]
      exact hm
    · omega
  ·
    rename_i hge
    rw [hsi, ult_ofNat _ (by omega)] at hge
    simp only [decide_eq_false_iff_not] at hge
    have hn : s.regs.r10.toBitVec.toNat = (x.A sw).length := by omega
    xend
    rw [hdi, hdx, hr8, hsp, arrays_sw, hn] at hm
    refine or_ret _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    show OrResult x s.regs.rsi.toBitVec _
    rw [hsi]
    exact result_done x (x.A sw) (x.B sw) (orLoop_sw x sw _) (max_sw x sw hBA) hBA hcA (by omega) hAo

theorem r_skipb {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (sw : Bool) :
    (cuts x R ra t).Region (natOrC.Outcome 0 x R ra t) (.skipb sw) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hsi, hcx, hBA, hAo, ho, hcA⟩, hi, hr11, hacc⟩ := hpre
  obtain ⟨hrA, hrB, hwO, hrS⟩ := hacc
  have hlenO : s.regs.r10.toBitVec.toNat <
      (opLoop orW (x.A sw) (x.B sw) s.regs.r10.toBitVec.toNat ++ x.o.drop s.regs.r10.toBitVec.toNat).length := by
    simp only [List.length_append, List.length_drop, opLoop_length]; omega
  rw [ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec (x.A sw) hi,
    ConLecheX86.WordArrays.words_splitB _ s.regs.r10.toBitVec _ hlenO,
    out_take _ _ (opLoop_length _ _ _ _), out_drop _ _ (opLoop_length _ _ _ _)]
  have hi1 : (s.regs.r10.toBitVec + 1#64).toNat = s.regs.r10.toBitVec.toNat + 1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  xrun hk
  xcut (.loop sw)
  · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hsi, hcx, hBA, hAo, ho, hcA⟩, by rw [hi1]; omega,
      hrA, hrB, hwO, hrS⟩
  · rw [hi1, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec (x.A sw) hi]
    have hlen' : s.regs.r10.toBitVec.toNat <
        (opLoop orW (x.A sw) (x.B sw) (s.regs.r10.toBitVec.toNat + 1) ++
          x.o.drop (s.regs.r10.toBitVec.toNat + 1)).length := by
      simp only [List.length_append, List.length_drop, opLoop_length]; omega
    rw [ConLecheX86.WordArrays.words_splitB _ s.regs.r10.toBitVec _ hlen', opLoop_succ,
      new_take _ _ _ (opLoop_length _ _ _ _), new_getD _ _ _ (opLoop_length _ _ _ _),
      new_drop _ _ _ (opLoop_length _ _ _ _)]
    have e : (x.B sw).getD s.regs.r10.toBitVec.toNat 0#64 ||| (x.A sw).getD s.regs.r10.toBitVec.toNat 0#64 =
        orW ((x.A sw).getD s.regs.r10.toBitVec.toNat 0#64) ((x.B sw).getD s.regs.r10.toBitVec.toNat 0#64) :=
      BitVec.or_comm _ _
    rw [hr11, e] at hm
    xsep hm
  · rw [hi1]; omega

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natOrC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, hdx, hcx, hr8, hr9, ha53, hb53, ho53, hca, hcb⟩,
    ⟨hra, hrb, hwo⟩, hrS⟩ := hpre
  have hrA : X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) := hdi ▸ hra
  have hrB : X86WP.RdOK s.regs.rdx.toBitVec (8 * x.b.length) := hdx ▸ hrb
  have hrA' : X86WP.RdOK s.regs.rdx.toBitVec (8 * x.b.length) := hrB
  have hrB' : X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) := hrA
  have hwO : X86WP.WrOK s.regs.r8.toBitVec (8 * x.o.length) := hr8 ▸ hwo
  simp only [natOrC] at hmem
  xrun hk
  ·
    rename_i hge hfit _
    rw [hsi, hcx, ult_ofNat_ofNat (by omega) (by omega)] at hge
    rw [hsi, hr9, ult_ofNat_ofNat (by omega) (by omega)] at hfit
    simp only [decide_eq_false_iff_not] at hge hfit
    xcut (.loop false)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hsi, hcx, show x.b.length ≤ x.a.length by omega,
        show x.a.length ≤ x.o.length by omega, ho53, hca⟩, Nat.zero_le _, hrA, hrB, hwO, hrS⟩
    · simp only [opLoop, List.drop_zero, List.nil_append, Args.A, Args.B, Bool.false_eq_true, ↓reduceIte]
      simp only [natOrC] at hm
      rw [hdi, hdx, hr8]
      xsep hm
    · show 2 * (x.a.length - 0) + 1 < 2 ^ 64; omega
  ·
    rename_i hge hfit
    rw [hsi, hcx, ult_ofNat_ofNat (by omega) (by omega)] at hge
    rw [hsi, hr9, ult_ofNat_ofNat (by omega) (by omega)] at hfit
    simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hge hfit
    xend
    rw [hsp] at hm
    refine or_ret x.o (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      (result_nofit x (by omega)) hm
  ·
    rename_i hlt hfit _
    rw [hsi, hcx, ult_ofNat_ofNat (by omega) (by omega)] at hlt
    rw [hcx, hr9, ult_ofNat_ofNat (by omega) (by omega)] at hfit
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hlt hfit
    xcut (.loop true)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdx, hdi, hr8, hcx, hsi, show x.a.length ≤ x.b.length by omega,
        show x.b.length ≤ x.o.length by omega, ho53, hcb⟩, Nat.zero_le _, hrA', hrB', hwO, hrS⟩
    · simp only [opLoop, List.drop_zero, List.nil_append, Args.A, Args.B, ↓reduceIte]
      simp only [natOrC] at hm
      rw [hdi, hdx, hr8]
      xsep hm
    · show 2 * (x.b.length - 0) + 1 < 2 ^ 64; omega
  ·
    rename_i hlt hfit
    rw [hsi, hcx, ult_ofNat_ofNat (by omega) (by omega)] at hlt
    rw [hcx, hr9, ult_ofNat_ofNat (by omega) (by omega)] at hfit
    simp only [decide_eq_true_eq] at hlt hfit
    xend
    rw [hsp] at hm
    refine or_ret x.o (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      (result_nofit x (by omega)) hm

/-- **`nat_or` meets its contract** on every host that holds its code, at every placement `k`: the
composition of the three regions. -/
theorem nat_or_meets_code {k : Nat} (hk : XInfixAt code k) :
    natOrC.Meets 0 (Kraken.Labels.label! "nat_or") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop sw => r_loop hk x R ra t sw
         | .skipb sw => r_skipb hk x R ra t sw)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

omit [XHost] in
/-- The hand-written blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Nat6.fn.nat_or := by rfl

/-- **`nat_or`.** The code the reader reads from the pinned text of `nat_or`, placed anywhere in any host
program, meets `natOrC`: for every input, every caller's frame and return address, the call returns with the
System V registers kept and `rax`, `out` as `OrResult` says (`Nat.lor` through `natOfWords`), nothing outside
`out` changed. -/
theorem nat_or_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Nat6.fn.nat_or k) :
    natOrC.Meets 0 (Kraken.Labels.label! "nat_or") :=
  nat_or_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.Nat.Or
