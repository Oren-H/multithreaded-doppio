import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Heap.Window
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLeche.Json.Text
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.Prove.F1.PiBool
import ConLecheX86.Prove.F1.KeyLemmas

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.F1.Key

def b0 : Program := ⸨prog|
pi_key:
  cmpb $34, (%rdi)
  jne cl_reject
  addq $1, %rdi
  xorl %eax, %eax
  xorl %r8d, %r8d
  xorl %ecx, %ecx⸩

def b1 : Program := ⸨prog|
pi_key__next:
  movzbl (%rdi), %r9d
  cmpl $34, %r9d
  je pi_key__end
  cmpl $15, %ecx
  jae cl_reject
  cmpl $92, %r9d
  je pi_key__esc
  addq $1, %rdi⸩

def b2 : Program := ⸨prog|
pi_key__char:
  movl %r9d, %r10d
  orl $32, %r10d
  subl $97, %r10d
  cmpl $25, %r10d
  ja cl_reject
  shlq $8, %r8
  movq %rax, %r10
  shrq $56, %r10
  orq %r10, %r8
  shlq $8, %rax
  orq %r9, %rax
  addl $1, %ecx
  jmp pi_key__next⸩

def b3 : Program := ⸨prog|
pi_key__esc:
  cmpb $117, 1(%rdi)
  jne cl_reject
  cmpb $48, 2(%rdi)
  jne cl_reject
  cmpb $48, 3(%rdi)
  jne cl_reject
  movzbl 4(%rdi), %r9d
  subl $48, %r9d
  cmpl $7, %r9d
  ja cl_reject
  movzbl 5(%rdi), %r10d
  movl %r10d, %r11d
  subl $48, %r11d
  cmpl $9, %r11d
  jbe pi_key__hex
  orl $32, %r10d
  subl $97, %r10d
  cmpl $5, %r10d
  ja cl_reject
  leal 10(%r10), %r11d⸩

def b4 : Program := ⸨prog|
pi_key__hex:
  shll $4, %r9d
  orl %r11d, %r9d
  addq $6, %rdi
  jmp pi_key__char⸩

def b5 : Program := ⸨prog|
pi_key__end:
  leaq 1(%rdi), %r11
  movq %rcx, %r9
  shlq $56, %r9
  orq %r9, %r8
  xorl %r10d, %r10d⸩

def b6 : Program := ⸨prog|
pi_key__scan:
  cmpl %edx, %r10d
  jae cl_reject
  cmpq (%rsi), %rax
  jne pi_key__skip
  cmpq 8(%rsi), %r8
  je pi_key__found⸩

def b7 : Program := ⸨prog|
pi_key__skip:
  addq $32, %rsi
  addl $1, %r10d
  jmp pi_key__scan⸩

def b8 : Program := ⸨prog|
pi_key__found:
  movl %r10d, %eax
  movq %r11, %rdx
  retq⸩

/-- The ghost values of a call: the cursor and the bytes from it on, the rows' address, their words, their
number. -/
structure Args where
  p : BitVec 64
  L : List (BitVec 8)
  rs : BitVec 64
  W : List (BitVec 64)
  m : Nat

/-- Row `r`'s packed spelling: words `4r` and `4r + 1` of the rows. -/
def rowPack (W : List (BitVec 64)) (r : Nat) : Nat :=
  (W.getD (4 * r) 0#64).toNat + 2 ^ 64 * (W.getD (4 * r + 1) 0#64).toNat

def KeyRes (x : Args) (rax rdx : BitVec 64) : Prop :=
  ∃ n cs r, rdx = x.p + BitVec.ofNat 64 n ∧ rax = BitVec.ofNat 64 r ∧ r < x.m ∧ n ≤ x.L.length ∧
    0x0A#8 ∉ x.L.take n ∧ ConLeche.Json.StringText (bytesU (x.L.take n)) (String.ofList cs) ∧
    (∀ c ∈ cs, IsLetter c) ∧ cs.length ≤ 15 ∧ PACK cs = rowPack x.W r

variable [XHost]

def keyC : Contract Args where
  pre x _ := (x.p ↦ᵣ x.L) ∗ (x.rs ↦₆₄ᵣ* x.W)
  args x t := t.regs.rdi.toBitVec = x.p ∧ LineInv x.L ∧
    t.regs.rsi.toBitVec = x.rs ∧ t.regs.rdx.toBitVec.toNat % 2 ^ 32 = x.m ∧ x.m < 2 ^ 31 ∧
    4 * x.m ≤ x.W.length
  post x _ _ := (x.p ↦ᵣ x.L) ∗ (x.rs ↦₆₄ᵣ* x.W)
  acc x _ := X86WP.RdOK x.p x.L.length ∧ X86WP.RdOK x.rs (8 * x.W.length)
  res x _ s := KeyRes x s.regs.rax.toBitVec s.regs.rdx.toBitVec
  ends _ t a s := (a = Kraken.Labels.label! "cl_decline" ∨ a = Kraken.Labels.label! "cl_reject" ∨
      a = Kraken.Labels.label! "cl_exhausted") ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s

/-- What holds at every cut besides the loop's own facts. -/
def Common (x : Args) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  LineInv x.L ∧ s.regs.rdx.toBitVec.toNat % 2 ^ 32 = x.m ∧ x.m < 2 ^ 31 ∧
  4 * x.m ≤ x.W.length ∧ keyC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8

/-- The decode loop's facts about the bytes read and the characters decoded. -/
def DecInv (x : Args) (i : Nat) (cs : List Char) : Prop :=
  1 ≤ i ∧ i ≤ x.L.length ∧ x.L.take 1 = [0x22#8] ∧ 0x0A#8 ∉ x.L.take i ∧
  ConLeche.Json.StrChars (bytesU ((x.L.drop 1).take (i - 1))) cs ∧ (∀ c ∈ cs, IsLetter c) ∧ cs.length ≤ 15

/-- The registers of the decode loop. -/
def DecRegs (x : Args) (cs : List Char) (j : Nat) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec = x.p + BitVec.ofNat 64 j ∧ s.regs.rsi.toBitVec = x.rs ∧
  s.regs.rcx.toBitVec = BitVec.ofNat 64 cs.length ∧
  s.regs.r8.toBitVec.toNat * 2 ^ 64 + s.regs.rax.toBitVec.toNat = packNat cs

omit [XHost] in
theorem rdw_at {Q F : SepProp} {a : BitVec 64} {W : List (BitVec 64)} (j : Nat)
    (h : Q ⊢ (a ↦₆₄ᵣ* W) ∗ F) (hj : j < W.length) {addr : BitVec 64}
    (haddr : addr = a + BitVec.ofNat 64 (8 * j)) :
    X86WP.MemRd (SepProp.Satisfies Q) addr .W64 (W.getD j 0#64) := by
  rw [ConLecheX86.WordArrays.wordsRO_split a W j hj, ConLecheX86.WordArrays.ofNat_mul8,
    SepProp.sepConj_assoc, SepProp.sepConj_assoc, SepProp.sepConj_left_comm] at h
  exact haddr ▸ MemRd.of_pts64RO h

omit [XHost] in
/-- No LF among the first `i` bytes, a LF at `e`, 7 bytes after it: 8 bytes from `i` on are there. -/
theorem lf_bound {L : List (BitVec 8)} {e i : Nat} (he : L[e]? = some 0x0A#8) (hlen : e + 8 ≤ L.length)
    (hno : 0x0A#8 ∉ L.take i) : i + 8 ≤ L.length := by
  rcases Nat.lt_or_ge e i with h | h
  · exfalso; apply hno
    rw [List.mem_iff_getElem?]
    exact ⟨e, by rw [List.getElem?_take, if_pos h, he]⟩
  · omega

omit [XHost] in
theorem addr_off (p : BitVec 64) (i c : Nat) :
    p + BitVec.ofNat 64 i + BitVec.ofNat 64 c = p + BitVec.ofNat 64 (i + c) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem key_rej {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} {A B : SepProp}
    (hm : st.dmem ⊨ A ∗ B ∗ keyC.pre x t.noMem ∗ R)
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st)
    (ha : a = Kraken.Labels.label! "cl_decline" ∨ a = Kraken.Labels.label! "cl_reject" ∨
      a = Kraken.Labels.label! "cl_exhausted" := by
      first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr rfl)) :
    keyC.Outcome 0 x R ra t ⟨st, a⟩ := by
  refine Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, ?_⟩
  rw [← SepProp.sepConj_assoc, ← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

theorem key_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : KeyRes x st.regs.rax.toBitVec st.regs.rdx.toBitVec)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      (keyC.pre x t.noMem ∗ R)) :
    keyC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [keyC, BitVec.sub_zero] at hm ⊢
  exact SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

omit [XHost] in
theorem off_toNat' {p : BitVec 64} {j : Nat} (hj : j < 2 ^ 64) :
    (p + BitVec.ofNat 64 j - p).toNat = j := by
  rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj]

/-- A readable span from the cursor on, from the contract's access fact. -/
theorem rd_from {p a : BitVec 64} {N j : Nat} (h : X86WP.RdOK p N) (ha : a = p + BitVec.ofNat 64 j)
    (hj : j ≤ N) (hj64 : j < 2 ^ 64) : X86WP.RdOK a (N - j) := by
  subst ha
  apply h.within
  rw [off_toNat' hj64]; omega

end ConLecheX86.Prove.F1.Key
