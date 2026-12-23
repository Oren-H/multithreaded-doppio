import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.Pilot.Words
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.Prove.Nat.Limbs
import ConLecheX86Text.Nat6
import ConLecheX86.Isa.Flags

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86 ConLecheX86.Limbs

namespace ConLecheX86.Prove.Nat.Sub

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

def b0 : Program := ⸨prog|
nat_sub:
  cmpq %rsi, %r9
  jb nat_sub__nofit
  cmpq %rcx, %rsi
  jb nat_sub__zero
  xorl %r10d, %r10d
  xorl %r9d, %r9d⸩

def b1 : Program := ⸨prog|
nat_sub__loop:
  cmpq %rsi, %r10
  jae nat_sub__end
  xorl %r11d, %r11d
  cmpq %rcx, %r10
  jae nat_sub__skipb
  movq (%rdx,%r10,8), %r11⸩

def b2 : Program := ⸨prog|
nat_sub__skipb:
  movq (%rdi,%r10,8), %rax
  negq %r9
  sbbq %r11, %rax
  sbbq %r9, %r9
  movq %rax, (%r8,%r10,8)
  incq %r10
  jmp nat_sub__loop⸩

def b3 : Program := ⸨prog|
nat_sub__end:
  testq %r9, %r9
  jne nat_sub__zero
  movq %rsi, %rax⸩

def b4 : Program := ⸨prog|
nat_sub__strip:
  testq %rax, %rax
  je nat_sub__done
  cmpq $0, -8(%r8,%rax,8)
  jne nat_sub__done
  decq %rax
  jmp nat_sub__strip⸩

def b5 : Program := ⸨prog|
nat_sub__done:
  retq⸩

def b6 : Program := ⸨prog|
nat_sub__zero:
  xorl %eax, %eax
  retq⸩

def b7 : Program := ⸨prog|
nat_sub__nofit:
  movq $-1, %rax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7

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

/-- The borrow register: 0 or all ones. -/
def mask (c : Bool) : BitVec 64 := if c then BitVec.allOnes 64 else 0#64

theorem allOnes_ne_zero : BitVec.allOnes 64 ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_allOnes, BitVec.toNat_ofNat] at this
  omega

theorem mask_ne (c : Bool) : (mask c != 0#64) = c := by
  cases c
  · simp only [mask, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
  · simp only [mask, ↓reduceIte, bne_iff_ne, ne_eq]; exact allOnes_ne_zero

/-- `sbbq %r9, %r9`: `v - v - c = mask c`. -/
theorem sbb_self (v : BitVec 64) (c : Bool) : v - v - BitVec.ofNat 64 c.toNat = mask c := by
  rw [BitVec.sub_self]
  cases c
  · rfl
  · apply BitVec.eq_of_toNat_eq
    simp only [mask, Bool.toNat_true, ↓reduceIte, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_allOnes]

/-- `sbbq %r11, %rax` with `r11 = y`, `rax = x`: the borrow out. -/
theorem sbb_cf (x y : BitVec 64) (c : Bool) :
    (X86WP.Flags.sbb (w := .W64) x y c).cf = decide (x.toNat < y.toNat + c.toNat) :=
  ConLecheX86.Isa.sbb_cf_64 x y c

theorem ult_ofNat (j : BitVec 64) {n : Nat} (hn : n < 2 ^ 64) :
    j.ult (BitVec.ofNat 64 n) = decide (j.toNat < n) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem ult_ofNat_ofNat {m n : Nat} (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 m).ult (BitVec.ofNat 64 n) = decide (m < n) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn]

theorem mask_eq_zero {c : Bool} (h : mask c = 0#64) : c = false := by
  cases c
  · rfl
  · exact absurd h (by simp only [mask, ↓reduceIte]; exact allOnes_ne_zero)

theorem mask_ne_zero {c : Bool} (h : (mask c == 0#64) = false) : c = true := by
  cases c
  · simp only [mask, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at h; exact Bool.noConfusion h
  · rfl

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

/-- The hand-written blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Nat6.fn.nat_sub := by rfl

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

inductive Cut | entry | loop | skipb | strip

variable [XHost]

/-- The access facts at the loop's cuts, at the registers that hold the buffers. -/
def Acc (x : Args) (s : MachineData) : Prop :=
  X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) ∧ X86WP.RdOK s.regs.rdx.toBitVec (8 * x.b.length) ∧
  X86WP.WrOK s.regs.r8.toBitVec (8 * x.o.length) ∧ X86WP.RdOK s.regs.rsp.toBitVec 8

/-- What holds at the loop head and at `skipb`, besides the counter. -/
def LoopRegs (x : Args) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rdi.toBitVec = x.pa ∧ s.regs.rdx.toBitVec = x.pb ∧ s.regs.r8.toBitVec = x.po ∧
  s.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 x.b.length ∧
  x.b.length ≤ x.a.length ∧ x.a.length ≤ x.o.length ∧ x.o.length < 2 ^ 53 ∧
  s.regs.r9.toBitVec = mask (subLoop x.a x.b s.regs.r10.toBitVec.toNat).2

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "nat_sub" | .loop => "nat_sub__loop" | .skipb => "nat_sub__skipb"
      | .strip => "nat_sub__strip"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        natSubC.args x s ∧ natSubC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .loop => fun s => LoopRegs x t s ∧ s.regs.r10.toBitVec.toNat ≤ x.a.length ∧ Acc x s
    | .skipb => fun s => LoopRegs x t s ∧ s.regs.r10.toBitVec.toNat < x.a.length ∧
        s.regs.r11.toBitVec = x.b.getD s.regs.r10.toBitVec.toNat 0#64 ∧ Acc x s
    | .strip => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.r8.toBitVec = x.po ∧ x.b.length ≤ x.a.length ∧ x.a.length ≤ x.o.length ∧ x.o.length < 2 ^ 53 ∧
        (subLoop x.a x.b x.a.length).2 = false ∧ s.regs.rax.toBitVec.toNat ≤ x.a.length ∧
        X86WP.WrOK s.regs.r8.toBitVec (8 * x.o.length) ∧ X86WP.RdOK s.regs.rsp.toBitVec 8 ∧
        ∀ j, s.regs.rax.toBitVec.toNat ≤ j → j < x.a.length →
          ((subLoop x.a x.b x.a.length).1 ++ x.o.drop x.a.length).getD j 0#64 = 0#64
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (natSubC.pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((s.regs.rdi.toBitVec ↦₆₄ᵣ* x.a) ∗ (s.regs.rdx.toBitVec ↦₆₄ᵣ* x.b) ∗
          (s.regs.r8.toBitVec ↦₆₄* ((subLoop x.a x.b s.regs.r10.toBitVec.toNat).1 ++
            x.o.drop s.regs.r10.toBitVec.toNat))) ∗ R))
    | .skipb => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((s.regs.rdi.toBitVec ↦₆₄ᵣ* x.a) ∗ (s.regs.rdx.toBitVec ↦₆₄ᵣ* x.b) ∗
          (s.regs.r8.toBitVec ↦₆₄* ((subLoop x.a x.b s.regs.r10.toBitVec.toNat).1 ++
            x.o.drop s.regs.r10.toBitVec.toNat))) ∗ R))
    | .strip => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗
          (s.regs.r8.toBitVec ↦₆₄* ((subLoop x.a x.b x.a.length).1 ++ x.o.drop x.a.length))) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop => fun s => 2 * (x.a.length - s.regs.r10.toBitVec.toNat) + 2 ^ 54 + 1
    | .skipb => fun s => 2 * (x.a.length - s.regs.r10.toBitVec.toNat) + 2 ^ 54
    | .strip => fun s => s.regs.rax.toBitVec.toNat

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

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natSubC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, hdx, hcx, hr8, hr9, ha53, hb53, ho53, hca, hcb⟩,
    ⟨hra, hrb, hwo⟩, hrS⟩ := hpre
  have hrA : X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) := hdi ▸ hra
  have hrB : X86WP.RdOK s.regs.rdx.toBitVec (8 * x.b.length) := hdx ▸ hrb
  have hwO : X86WP.WrOK s.regs.r8.toBitVec (8 * x.o.length) := hr8 ▸ hwo
  simp only [natSubC] at hmem
  xrun hk
  ·
    rename_i hfit hge _ _
    rw [hsi, hr9, ult_ofNat_ofNat (by omega) (by omega)] at hfit
    rw [hsi, hcx, ult_ofNat_ofNat (by omega) (by omega)] at hge
    simp only [decide_eq_false_iff_not] at hge hfit
    xcut .loop
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hsi, hcx, show x.b.length ≤ x.a.length by omega,
        show x.a.length ≤ x.o.length by omega, ho53, rfl⟩, Nat.zero_le _, hrA, hrB, hwO, hrS⟩
    · simp only [subLoop, List.drop_zero, List.nil_append]
      simp only [natSubC] at hm
      rw [hdi, hdx, hr8]
      xsep hm
    · show 2 * (x.a.length - 0) + 2 ^ 54 + 1 < 2 ^ 64; omega
  ·
    rename_i hfit
    rw [hsi, hr9, ult_ofNat_ofNat (by omega) (by omega)] at hfit
    simp only [decide_eq_true_eq] at hfit
    xend
    rw [hsp] at hm
    refine ns_ret x.o (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      (result_nofit x hfit) hm
  ·
    rename_i hfit hlt _
    rw [hsi, hr9, ult_ofNat_ofNat (by omega) (by omega)] at hfit
    rw [hsi, hcx, ult_ofNat_ofNat (by omega) (by omega)] at hlt
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hlt hfit
    xend
    rw [hsp] at hm
    refine ns_ret x.o (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      (result_zero x x.o hfit (Nat.le_of_lt (natOfWords_lt_of_length_lt _ _ hcb hlt)) rfl rfl) hm

theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natSubC.Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hsi, hcx, hBA, hAo, ho, hr9⟩, hi, hacc⟩ := hpre
  obtain ⟨hrA, hrB, hwO, hrS⟩ := hacc
  have hA53 : x.a.length < 2 ^ 53 := by omega
  have hsn : s.regs.rsi.toBitVec.toNat = x.a.length := by
    rw [hsi, BitVec.toNat_ofNat]; omega
  have hcn : s.regs.rcx.toBitVec.toNat = x.b.length := by
    rw [hcx, BitVec.toNat_ofNat]; omega
  xrun hk
  ·
    rename_i hlt _ hge
    rw [hsi, ult_ofNat _ (by omega)] at hlt
    rw [hcx, ult_ofNat _ (by omega)] at hge
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hlt hge
    xcut .skipb
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hsi, hcx, hBA, hAo, ho, hr9⟩, hlt,
        (getD_eq_zero_of_le _ (by omega)).symm, hrA, hrB, hwO, hrS⟩
    · exact hm
    · omega
  ·
    rename_i hlt _ hltB
    rw [hsi, ult_ofNat _ (by omega)] at hlt
    rw [hcx, ult_ofNat _ (by omega)] at hltB
    simp only [decide_eq_true_eq] at hlt hltB
    rw [ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec x.b hltB]
    xrun hk
    xcut .skipb
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hsi, hcx, hBA, hAo, ho, hr9⟩, hlt, rfl, hrA, hrB, hwO, hrS⟩
    · rw [ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec x.b hltB]
      exact hm
    · omega
  ·
    rename_i hge _ hz
    rw [hsi, ult_ofNat _ (by omega)] at hge
    simp only [decide_eq_false_iff_not] at hge
    have hn : s.regs.r10.toBitVec.toNat = x.a.length := by omega
    have hc : (subLoop x.a x.b x.a.length).2 = false := by
      rw [hr9, hn] at hz; exact mask_eq_zero hz
    xcut .strip
    · refine ⟨hsp, hsaved, hdf, hkept, hr8, hBA, hAo, ho, hc, by omega, hwO, hrS, ?_⟩
      intro j h1 h2; omega
    · rw [hdi, hdx, hn] at hm
      xsep hm
    · omega
  ·
    rename_i hge _ hnz _
    rw [hsi, ult_ofNat _ (by omega)] at hge
    simp only [decide_eq_false_iff_not] at hge
    have hn : s.regs.r10.toBitVec.toNat = x.a.length := by omega
    have hc : (subLoop x.a x.b x.a.length).2 = true := by
      rw [hr9, hn] at hnz; exact mask_ne_zero hnz
    xend
    rw [hdi, hdx, hr8, hsp, hn] at hm
    have hl := subLoop_length x.a x.b x.a.length
    refine ns_ret _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    refine result_zero x _ (by omega)
      (Nat.le_of_lt (subLoop_exit_borrow _ _ _ (Nat.le_refl _) hBA hc)) ?_ (List.drop_left' hl)
    rw [List.length_append, List.length_drop, hl]; omega

theorem r_skipb {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natSubC.Outcome 0 x R ra t) .skipb := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hsi, hcx, hBA, hAo, ho, hr9⟩, hi, hr11, hacc⟩ := hpre
  obtain ⟨hrA, hrB, hwO, hrS⟩ := hacc
  have hlenO : s.regs.r10.toBitVec.toNat <
      ((subLoop x.a x.b s.regs.r10.toBitVec.toNat).1 ++ x.o.drop s.regs.r10.toBitVec.toNat).length := by
    simp only [List.length_append, List.length_drop, subLoop_length]; omega
  rw [ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec x.a hi,
    ConLecheX86.WordArrays.words_splitB _ s.regs.r10.toBitVec _ hlenO,
    out_take _ _ (subLoop_length _ _ _), out_drop _ _ (subLoop_length _ _ _)]
  have hc : (s.regs.r9.toBitVec != 0#64) = (subLoop x.a x.b s.regs.r10.toBitVec.toNat).2 := by
    rw [hr9, mask_ne]
  have hi1 : (s.regs.r10.toBitVec + 1#64).toNat = s.regs.r10.toBitVec.toNat + 1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  xrun hk
  xcut .loop
  · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hsi, hcx, hBA, hAo, ho, ?_⟩, by rw [hi1]; omega,
      hrA, hrB, hwO, hrS⟩
    rw [sbb_self, sbb_cf, hi1, hr11, hc]
    rfl
  · rw [hi1, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec x.a hi]
    have hlen' : s.regs.r10.toBitVec.toNat <
        ((subLoop x.a x.b (s.regs.r10.toBitVec.toNat + 1)).1 ++
          x.o.drop (s.regs.r10.toBitVec.toNat + 1)).length := by
      simp only [List.length_append, List.length_drop, subLoop_length]; omega
    rw [ConLecheX86.WordArrays.words_splitB _ s.regs.r10.toBitVec _ hlen', subLoop_succ_fst,
      new_take _ _ _ (subLoop_length _ _ _), new_getD _ _ _ (subLoop_length _ _ _),
      new_drop _ _ _ (subLoop_length _ _ _)]
    rw [hr11, hc] at hm
    xsep hm
  · rw [hi1]; omega

theorem r_strip {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natSubC.Outcome 0 x R ra t) .strip := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hr8, hBA, hAo, ho, hc, hr, hwO, hrS, hz⟩ := hpre
  have hl := subLoop_length x.a x.b x.a.length
  have hL : ((subLoop x.a x.b x.a.length).1 ++ x.o.drop x.a.length).length = x.o.length := by
    rw [List.length_append, List.length_drop, hl]; omega
  xrun hk
  ·
    rename_i hnz
    have hpos : 1 ≤ s.regs.rax.toBitVec.toNat := by
      have : s.regs.rax.toBitVec ≠ 0#64 := by simpa using hnz
      have h0 : s.regs.rax.toBitVec.toNat ≠ 0 := fun h => this (BitVec.eq_of_toNat_eq (by simpa using h))
      omega
    rw [words_split_top _ s.regs.rax.toBitVec _ hpos (by omega)]
    have hdec : (s.regs.rax.toBitVec - 1#64).toNat = s.regs.rax.toBitVec.toNat - 1 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    xrun hk
    ·
      rename_i h0
      xcut .strip
      · refine ⟨hsp, hsaved, hdf, hkept, hr8, hBA, hAo, ho, hc, by rw [hdec]; omega, hwO, hrS, ?_⟩
        rw [hdec]
        exact strip_step _ (by omega) hz h0
      · rw [words_split_top _ s.regs.rax.toBitVec _ hpos (by omega)]
        xsep hm
      · rw [hdec]; omega
    ·
      rename_i hne
      xend
      rw [← words_split_top _ s.regs.rax.toBitVec _ hpos (by omega), hr8, hsp] at hm
      refine ns_ret _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
      refine result_strip x _ hAo hBA hc hr hz (Or.inr ?_)
      simpa using hne
  ·
    rename_i h0
    xend
    rw [hr8, hsp] at hm
    refine ns_ret _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    refine result_strip x _ hAo hBA hc hr hz (Or.inl ?_)
    show s.regs.rax.toBitVec.toNat = 0
    rw [h0]; rfl

/-- **`nat_sub` meets its contract** on every host that holds its code, at every placement `k`: the
composition of the four regions. -/
theorem nat_sub_meets_code {k : Nat} (hk : XInfixAt code k) :
    natSubC.Meets 0 (Kraken.Labels.label! "nat_sub") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop => r_loop hk x R ra t
         | .skipb => r_skipb hk x R ra t | .strip => r_strip hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

/-- **`nat_sub`.** The code the reader reads from the pinned text of `nat_sub`, placed anywhere in any host
program, meets `natSubC`: for every input, every caller's frame and return address, the call returns with the
System V registers kept and `rax`, `out` as `SubResult` says (truncated `Nat.sub` through `natOfWords`),
nothing outside `out[0, |a|)` changed. -/
theorem nat_sub_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Nat6.fn.nat_sub k) :
    natSubC.Meets 0 (Kraken.Labels.label! "nat_sub") :=
  nat_sub_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.Nat.Sub
