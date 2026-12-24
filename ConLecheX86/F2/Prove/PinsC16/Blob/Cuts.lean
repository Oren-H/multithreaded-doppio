import ConLecheX86.F2.Prove.PinsC16.BlobLemmas
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.Prove.Pins.Lit
import ConLecheX86.Prove.F1.PsNat
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Mech.CallRoom
import Kraken.X64.Parser
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Pins.Lines
import ConLecheX86.F2.Prove.Pins.RefSpec
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.PinsC16.BlobShort
import ConLecheX86.F2.Prove.PinsC16.Num4
import ConLecheX86.F2.Prove.PinsC16.MkWhole
import ConLecheX86.Isa.Bits
import ConLecheX86.Prove.Store.WordsSub

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.PinsC16.Blob
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins hiding DeclLive EntArgs Env EnvCells StoreEnvOK StoreOK TabDec WGeo
open_if_ns ConLecheX86.F2.Prove.Pins

open ConLecheX86.Prove.F1
open_if_ns ConLecheX86.F2.Prove.PinsC16
open ConLecheX86.Prove.F1.PsNat (psNatC NatRes)
open ConLecheX86.F2.Compose.Bridge (FreshFrom)

def b0 : Program := ⸨prog|
pn_blob:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rsi, %rbp
  leaq pn_blob__lits(%rip), %rdx
  movl $8, %ecx
  callq pn_lit
  movq %rax, %rdi
  callq ps_nat
  movq %rax, (%rsp)
  movq %rdx, %rdi
  movq %rbp, %rsi
  leaq pn_blob__lits(%rip), %rdx
  addq $8, %rdx
  movl $13, %ecx
  callq pn_lit
  movq %rax, %rbx
  movq 840(%r14), %r12
  addq $32768, %r12
  xorl %r13d, %r13d⸩

def b_entry : Program := ⸨prog|
pn_blob__entry:
  cmpq $131072, %r13
  jae cl_exhausted
  cmpl $576791131, (%rbx)
  jne pn_blob__other
  cmpb $44, 4(%rbx)
  jne pn_blob__any
  leaq 5(%rbx), %rdi
  movl (%rdi), %eax
  xorl $808464432, %eax
  leal 1987475062(%rax), %edx
  orl %eax, %edx
  andl $-2139062144, %edx
  je pn_blob__f_four
  testb %al, %al
  je pn_blob__any
  bswapl %edx
  bsrl %edx, %ecx
  xorl $31, %ecx
  je pn_blob__any
  movl %ecx, %edx
  shrl $3, %edx
  addq %rdx, %rdi
  negl %ecx
  shll %cl, %eax⸩

def b_f_val : Program := ⸨prog|
pn_blob__f_val:
  imull $2561, %eax, %eax
  shrl $8, %eax
  andl $16711935, %eax
  imull $6553601, %eax, %eax
  shrl $16, %eax
  cmpq %r13, %rax
  jae pn_blob__any
  cmpl $3, 4(%r12,%rax,8)
  jne pn_blob__any
  movl (%r12,%rax,8), %r8d
  cmpb $44, (%rdi)
  jne pn_blob__any
  addq $1, %rdi
  movl (%rdi), %eax
  xorl $808464432, %eax
  leal 1987475062(%rax), %edx
  orl %eax, %edx
  andl $-2139062144, %edx
  je pn_blob__g_four
  testb %al, %al
  je pn_blob__any
  bswapl %edx
  bsrl %edx, %ecx
  xorl $31, %ecx
  je pn_blob__any
  movl %ecx, %edx
  shrl $3, %edx
  addq %rdx, %rdi
  negl %ecx
  shll %cl, %eax⸩

def b_g_val : Program := ⸨prog|
pn_blob__g_val:
  imull $2561, %eax, %eax
  shrl $8, %eax
  andl $16711935, %eax
  imull $6553601, %eax, %eax
  shrl $16, %eax
  cmpq %r13, %rax
  jae pn_blob__any
  cmpl $3, 4(%r12,%rax,8)
  jne pn_blob__any
  movl (%r12,%rax,8), %esi
  cmpb $93, (%rdi)
  jne pn_blob__any
  leaq 1(%rdi), %rbx
  movl %r8d, %edi
  callq st_mk_app⸩

def b_made : Program := ⸨prog|
pn_blob__made:
  movl %eax, (%r12,%r13,8)
  movl $3, 4(%r12,%r13,8)⸩

def b_next : Program := ⸨prog|
pn_blob__next:
  addq $1, %r13
  cmpw $2604, (%rbx)
  jne pn_blob__last
  addq $2, %rbx
  cmpq %rbp, %rbx
  jbe pn_blob__entry
  jmp cl_exhausted⸩

def b_f_four : Program := ⸨prog|
pn_blob__f_four:
  testb %al, %al
  je pn_blob__any
  addq $4, %rdi
  jmp pn_blob__f_val⸩

def b_g_four : Program := ⸨prog|
pn_blob__g_four:
  testb %al, %al
  je pn_blob__any
  addq $4, %rdi
  jmp pn_blob__g_val⸩

def b_other : Program := ⸨prog|
pn_blob__other:
  movl (%rbx), %r9d
  cmpl $1634476635, %r9d
  jne pn_blob__fa
  cmpl $740453729, 3(%rbx)
  jne pn_blob__any
  leaq 7(%rbx), %rdi
  jmp pn_blob__pair⸩

def b_fa : Program := ⸨prog|
pn_blob__fa:
  cmpl $1634083419, %r9d
  jne pn_blob__any
  cmpw $11298, 4(%rbx)
  jne pn_blob__any
  leaq 6(%rbx), %rdi⸩

def b_pair : Program := ⸨prog|
pn_blob__pair:
  movl (%rdi), %eax
  xorl $808464432, %eax
  leal 1987475062(%rax), %edx
  orl %eax, %edx
  andl $-2139062144, %edx
  je pn_blob__h_four
  testb %al, %al
  je pn_blob__any
  bswapl %edx
  bsrl %edx, %ecx
  xorl $31, %ecx
  je pn_blob__any
  movl %ecx, %edx
  shrl $3, %edx
  addq %rdx, %rdi
  negl %ecx
  shll %cl, %eax⸩

def b_h_val : Program := ⸨prog|
pn_blob__h_val:
  imull $2561, %eax, %eax
  shrl $8, %eax
  andl $16711935, %eax
  imull $6553601, %eax, %eax
  shrl $16, %eax
  cmpq %r13, %rax
  jae pn_blob__any
  cmpl $3, 4(%r12,%rax,8)
  jne pn_blob__any
  movl (%r12,%rax,8), %r8d
  cmpb $44, (%rdi)
  jne pn_blob__any
  addq $1, %rdi
  movl (%rdi), %eax
  xorl $808464432, %eax
  leal 1987475062(%rax), %edx
  orl %eax, %edx
  andl $-2139062144, %edx
  je pn_blob__i_four
  testb %al, %al
  je pn_blob__any
  bswapl %edx
  bsrl %edx, %ecx
  xorl $31, %ecx
  je pn_blob__any
  movl %ecx, %edx
  shrl $3, %edx
  addq %rdx, %rdi
  negl %ecx
  shll %cl, %eax⸩

def b_i_val : Program := ⸨prog|
pn_blob__i_val:
  imull $2561, %eax, %eax
  shrl $8, %eax
  andl $16711935, %eax
  imull $6553601, %eax, %eax
  shrl $16, %eax
  cmpq %r13, %rax
  jae pn_blob__any
  cmpl $3, 4(%r12,%rax,8)
  jne pn_blob__any
  movl (%r12,%rax,8), %esi
  cmpb $93, (%rdi)
  jne pn_blob__any
  leaq 1(%rdi), %rbx
  movl %r8d, %edi
  cmpl $1634083419, %r9d
  je pn_blob__mk_pi
  callq st_mk_lam
  jmp pn_blob__made⸩

def b_mk_pi : Program := ⸨prog|
pn_blob__mk_pi:
  callq st_mk_pi
  jmp pn_blob__made⸩

def b_h_four : Program := ⸨prog|
pn_blob__h_four:
  testb %al, %al
  je pn_blob__any
  addq $4, %rdi
  jmp pn_blob__h_val⸩

def b_i_four : Program := ⸨prog|
pn_blob__i_four:
  testb %al, %al
  je pn_blob__any
  addq $4, %rdi
  jmp pn_blob__i_val⸩

def b_any : Program := ⸨prog|
pn_blob__any:
  movq %rbx, %rdi
  movq %r13, %rsi
  callq pn_entry
  movq %rax, (%r12,%r13,8)
  movq %rdx, %rbx
  jmp pn_blob__next⸩

def b_last : Program := ⸨prog|
pn_blob__last:
  cmpb $44, (%rbx)
  je cl_exhausted⸩

def b2 : Program := ⸨prog|
pn_blob__close:
  movq %rbx, %rdi
  movq %rbp, %rsi
  leaq pn_blob__lits(%rip), %rdx
  addq $23, %rdx
  movl $4, %ecx
  callq pn_lit
  movq %rax, %rdx
  movq (%rsp), %rcx
  cmpq %r13, %rcx
  jae cl_exhausted
  movq (%r12,%rcx,8), %rax
  movq %rax, %rcx
  shrq $32, %rcx
  cmpq $3, %rcx
  jne cl_exhausted
  movl %eax, %eax
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b_entry ++ b_f_val ++ b_g_val ++ b_made ++ b_next ++ b_f_four ++ b_g_four ++ b_other ++ b_fa ++ b_pair ++ b_h_val ++ b_i_val ++ b_mk_pi ++ b_h_four ++ b_i_four ++ b_any ++ b_last ++ b2

/-! ## The window, the literals, the frame -/

/-- The bytes the readers below read: the slice up to its sentinel LF at `m` and the 15 bytes after it. -/
def win (x : BlobArgs) : List (BitVec 8) := x.L.take (x.m + 16)

theorem win_length {x : BlobArgs} (h : EndInv x.L x.m) : (win x).length = x.m + 16 := by
  rw [win, List.length_take]; have := h.1; omega

theorem win_lf {x : BlobArgs} (h : EndInv x.L x.m) : (win x)[x.m]? = some 0x0A#8 := by
  rw [win, List.getElem?_take]; simp only [show x.m < x.m + 16 by omega, ↓reduceIte]; exact h.2.1

theorem lits_split (a : BitVec 64) :
    (a ↦ᵣ Tabs.blobLits) =
      (a ↦ᵣ lit0) ∗ ((a + 8#64) ↦ᵣ lit1) ∗ ((a + 21#64) ↦ᵣ lit2) ∗ ((a + 23#64) ↦ᵣ lit3) := by
  rw [blobLits_eq, pointsToBytesRO_append, pointsToBytesRO_append, pointsToBytesRO_append]
  have e1 : a + BitVec.ofNat 64 lit0.length = a + 8#64 := rfl
  have e2 : a + BitVec.ofNat 64 lit0.length + BitVec.ofNat 64 lit1.length = a + 21#64 := by
    rw [BitVec.add_assoc]; rfl
  have e3 : a + BitVec.ofNat 64 lit0.length + BitVec.ofNat 64 lit1.length + BitVec.ofNat 64 lit2.length =
      a + 23#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [e3, e2, e1]

theorem ro_cut (p : BitVec 64) (L : List (BitVec 8)) {c : Nat} (hc : c ≤ L.length) :
    (p ↦ᵣ L) = (p ↦ᵣ L.take c) ∗ ((p + BitVec.ofNat 64 c) ↦ᵣ L.drop c) := by
  conv => lhs; rw [← List.take_append_drop c L]
  rw [pointsToBytesRO_append, List.length_take, Nat.min_eq_left hc]

/-- The bytes before the cursor `c`, the `d` bytes from it, the rest. -/
theorem ro_cut3 (p : BitVec 64) (L : List (BitVec 8)) {c d : Nat} (hcd : c + d ≤ L.length) :
    (p ↦ᵣ L) = (p ↦ᵣ L.take c) ∗ ((p + BitVec.ofNat 64 c) ↦ᵣ (L.drop c).take d) ∗
      ((p + BitVec.ofNat 64 c + BitVec.ofNat 64 d) ↦ᵣ (L.drop c).drop d) := by
  rw [ro_cut p L (c := c) (by omega), ro_cut (p + BitVec.ofNat 64 c) (L.drop c) (c := d)
    (by rw [List.length_drop]; omega)]

theorem room_split (r0 : BitVec 64) (G : Nat) (hG : G + 40 < 2 ^ 64) :
    memRegion (r0 - 32#64 - BitVec.ofNat 64 (G + 8)) (G + 8) =
      memRegion (r0 - 40#64 - BitVec.ofNat 64 G) G ∗ memRegion (r0 - 40#64) 8 := by
  rw [memRegion_split _ G 8 (by omega)]
  have e1 : r0 - 32#64 - BitVec.ofNat 64 (G + 8) = r0 - 40#64 - BitVec.ofNat 64 G := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have e2 : r0 - 40#64 - BitVec.ofNat 64 G + BitVec.ofNat 64 G = r0 - 40#64 := by
    rw [BitVec.sub_add_cancel]
  rw [e1, e2]

theorem off_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem off_sub (p : BitVec 64) {a b : Nat} (h : a ≤ b) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 (b - a) = p + BitVec.ofNat 64 b := by
  rw [off_add, Nat.add_sub_cancel' h]

variable [XHost]

omit [XHost] in
theorem kept_trans {a b c : MachineData} (h1 : Kept a b) (h2 : Kept b c) : Kept a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

/-- The readers' cells besides the stack: the window and the bytes after it, the store, the reader's cells and the
literals. -/
def dat (x : BlobArgs) (B S : BitVec 64) (w : WholeImg2) (e : Env) : SepProp :=
  (x.p ↦ᵣ win x) ∗ ((x.p + BitVec.ofNat 64 (x.m + 16)) ↦ᵣ x.L.drop (x.m + 16)) ∗ WholeCells2 B S w ∗
    EnvCells S e ∗ ((Kraken.Labels.label! "pn_blob__lits").toBitVec ↦ᵣ Tabs.blobLits)

theorem frame_acc {r0 : BitVec 64} {G : Nat} (hG : G + 40 < 2 ^ 64)
    (hr : X86WP.RdOK (r0 - BitVec.ofNat 64 (G + 40)) (G + 40 + 8))
    (hw : X86WP.WrOK (r0 - BitVec.ofNat 64 (G + 40)) (G + 40 + 8)) :
    X86WP.RdOK (r0 - 40#64 - BitVec.ofNat 64 G) G ∧ X86WP.WrOK (r0 - 40#64 - BitVec.ofNat 64 G) G ∧
      X86WP.RdOK (r0 - 40#64) 48 ∧ X86WP.WrOK (r0 - 40#64) 48 := by
  have e1 : r0 - 40#64 - BitVec.ofNat 64 G = r0 - BitVec.ofNat 64 (G + 40) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have e2 : ((r0 - 40#64) - (r0 - BitVec.ofNat 64 (G + 40))).toNat = G := by
    have := r0.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine ⟨?_, ?_, hr.within (by rw [e2]; omega), hw.within (by rw [e2]; omega)⟩
  · rw [e1]; exact hr.within (by simp only [BitVec.sub_self, BitVec.toNat_zero]; omega)
  · rw [e1]; exact hw.within (by simp only [BitVec.sub_self, BitVec.toNat_zero]; omega)

/-- The stack of a callee of reservation `d` called from a frame whose room of `G` bytes is below `r`. -/
theorem stk_room {r : BitVec 64} {G d : Nat} (hr : X86WP.RdOK (r - BitVec.ofNat 64 G) G)
    (hw : X86WP.WrOK (r - BitVec.ofNat 64 G) G) (hd : 8 + d ≤ G) (hG : G < 2 ^ 64) :
    StackAt d (r - 8#64) := by
  have e : ((r - 8#64 - BitVec.ofNat 64 d) - (r - BitVec.ofNat 64 G)).toNat = G - 8 - d := by
    have := r.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  exact ⟨hr.within (by rw [e]; omega), hw.within (by rw [e]; omega)⟩

/-! ## The ends -/

omit [XHost] in
/-- At a give-up: any heap, the caller's frame `R` kept. -/
theorem any_of {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

/-- An end of `pn_blob` at a give-up `a` (its own jump to `cl_exhausted`, or a callee's end). -/
theorem blob_end {D : Nat} {x : BlobArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (hg : GiveUp a) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    pnBlobC.Outcome D x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hg, h14, h15, hdf, hkept⟩, hm⟩

omit [XHost] in
/-- The memory after a call whose post opens three ghost values under a pure fact. -/
theorem sat_open3 {α β γ : Type} {A F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

/-- `sat_open3` under a WP judgement. -/
theorem wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → X86WP.wpS p Q E s (Satisfies (A ∗ (C a b c ∗ F)))) :
    X86WP.wpS p Q E s (Satisfies (A ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3 hm; h a b c hφ m hm'

omit [XHost] in
/-- The grant of `G + 40` bytes below the entry's `rsp = r + 40`: the room of `G`, the root slot and the four saved
registers' words. -/
theorem frame_split (r : BitVec 64) (G : Nat) (hG : G + 40 < 2 ^ 64) :
    memRegion (r + 40#64 - BitVec.ofNat 64 (G + 40)) (G + 40) =
      memRegion (r - BitVec.ofNat 64 G) G ∗ memRegion r 8 ∗ memRegion (r + 8#64) 8 ∗ memRegion (r + 16#64) 8 ∗
        memRegion (r + 24#64) 8 ∗ memRegion (r + 32#64) 8 := by
  have e0 : r + 40#64 - BitVec.ofNat 64 (G + 40) = r - BitVec.ofNat 64 G := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have a1 : memRegion r 40 = memRegion r 8 ∗ memRegion (r + 8#64) 32 := memRegion_split r 8 32 (by omega)
  have a2 : memRegion (r + 8#64) 32 = memRegion (r + 8#64) 8 ∗ memRegion (r + 16#64) 24 := by
    rw [show r + 16#64 = r + 8#64 + 8#64 by rw [BitVec.add_assoc]; rfl]
    exact memRegion_split _ 8 24 (by omega)
  have a3 : memRegion (r + 16#64) 24 = memRegion (r + 16#64) 8 ∗ memRegion (r + 24#64) 16 := by
    rw [show r + 24#64 = r + 16#64 + 8#64 by rw [BitVec.add_assoc]; rfl]
    exact memRegion_split _ 8 16 (by omega)
  have a4 : memRegion (r + 24#64) 16 = memRegion (r + 24#64) 8 ∗ memRegion (r + 32#64) 8 := by
    rw [show r + 32#64 = r + 24#64 + 8#64 by rw [BitVec.add_assoc]; rfl]
    exact memRegion_split _ 8 8 (by omega)
  rw [e0, memRegion_split _ G 40 (by omega), BitVec.sub_add_cancel, a1, a2, a3, a4]

/-- A return of `pn_blob`: what the contract's outcome asks, from the result, the images and the cells, and the
memory as the epilogue leaves it (the frame at `r = rsp - 40` of the entry). -/
theorem blob_ret {G : Nat} {x : BlobArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {r a0 : BitVec 64}
    (st' : Store) (w' : WholeImg2) (e' : Env) (hD : G + 40 < 2 ^ 64) (hm16 : x.m + 16 ≤ x.L.length)
    (ht : t.regs.rsp.toBitVec = r + 40#64) (hrsp : st.regs.rsp.toBitVec = r + 48#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hφ : BlobRes x st' st.regs.rax.toBitVec st.regs.rdx.toBitVec ∧ StoreOK st' w' x.anonH x.lzH ∧
      StoreEnvOK st' w' e' ∧ WGrow2 x.w w' ∧ WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∧ EnvOK e' ∧
      EnvKeepB x.e e' ∧ Store.Ext x.st st' ∧ FreshFrom x.st st' w'.img ∧ WGeo x.w w' ∧
      (ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 st' w'.img.us))
    (hm : st.dmem ⊨ memRegion (r - BitVec.ofNat 64 G) G ∗ (r ↦₆₄ a0) ∗ ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
      ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 40#64) ↦₆₄ ra.toBitVec) ∗
      (dat x t.regs.r15.toBitVec t.regs.r14.toBitVec w' e' ∗ R)) :
    pnBlobC.Outcome (G + 40) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨?_, hdf, hsaved, ?_⟩, hkept, trivial⟩
  · rw [hrsp, ht, BitVec.add_assoc]; rfl
  · apply sysv_ret_mem (by omega)
    rw [ht, frame_split r G hD]
    refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (Entails.sepExists_right st' (Entails.sepExists_right w' (Entails.sepExists_right e' (pure_intro hφ))))))) ?_
    have hm2 := Satisfies.mono (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _)))))))) hm
    simp only [dat, win] at hm2
    rw [ro_cut x.p x.L (c := x.m + 16) hm16]
    xsep hm2

/-! ## The cuts -/

/-- The digits of a number before the byte behind it is looked at, and the word that the two multiplications take. -/
structure Dig (D : List (BitVec 8)) (k : Nat) (y : BitVec 32) : Prop where
  pos : 1 ≤ k
  le : k ≤ 4
  len : k < D.length
  dig : ∀ i (hi : i < k), ConLecheX86.Prove.F1.Swar.IsD (D[i]'(by omega))
  lead : D[0]'(by omega) ≠ 0x30#8
  value : (ConLecheX86.F2.Prove.PinsC16.Num4.v4 y).toNat = ConLecheX86.Prove.F1.Swar.val D k

/-- With a byte behind it that is no digit it is a number. -/
theorem Dig.num {D : List (BitVec 8)} {k : Nat} {y : BitVec 32} (h : Dig D k y) (hs : ¬ ConLecheX86.Prove.F1.Swar.IsD (D[k]'h.len)) :
    BlobShort.Num D k (ConLecheX86.F2.Prove.PinsC16.Num4.v4 y).toNat :=
  ⟨h.pos, h.le, h.len, h.dig, h.lead, hs, h.value⟩

def LoopPre (G : Nat) (x : BlobArgs) (t : MachineData) (R c : Nat) (st : Store) (w : WholeImg2) (e : Env)
    (tab : Array HVal) (pre : Lines) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    X86WP.RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 G) G ∧ X86WP.WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 G) G ∧
    X86WP.RdOK s.regs.rsp.toBitVec 48 ∧ X86WP.WrOK s.regs.rsp.toBitVec 48 ∧
    s.regs.rbp.toBitVec = x.p + BitVec.ofNat 64 x.m ∧ s.regs.r12.toBitVec = x.e.W + 32768#64 ∧
    s.regs.r13.toBitVec = BitVec.ofNat 64 tab.size ∧ s.regs.rbx.toBitVec = x.p + BitVec.ofNat 64 c ∧
    EndInv x.L x.m ∧ X86WP.RdOK x.p (x.m + 16) ∧ X86WP.RdOK (Kraken.Labels.label! "pn_blob__lits").toBitVec 27 ∧
    StoreOK st w x.anonH x.lzH ∧ StoreEnvOK st w e ∧ EnvOK e ∧ EnvKeepB x.e e ∧ WGrow2 x.w w ∧
    WholeAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec w ∧ EnvAcc s.regs.r14.toBitVec e ∧
    TmpOK e.scr.tmp tab ∧ TabDec st tab ∧ entriesPre x.anonH x.lzH pre #[] x.st = some (tab, st) ∧
    HdrOK (win x) R ∧ R < 10 ^ 19 ∧ LinesAt (win x) c (line (win x) :: pre) ∧ c ≤ x.m ∧
    Store.Ext x.st st ∧ FreshFrom x.st st w.img ∧ WGeo x.w w ∧
    (ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 st w.img.us)

def ClosePre (G : Nat) (x : BlobArgs) (t : MachineData) (R c0 n : Nat) (st0 st : Store) (w : WholeImg2) (e : Env)
    (tab0 : Array HVal) (hv : HVal) (en : PEnt) (pre : Lines) (j : Nat) (tt : Array HVal) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    X86WP.RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 G) G ∧ X86WP.WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 G) G ∧
    X86WP.RdOK s.regs.rsp.toBitVec 48 ∧ X86WP.WrOK s.regs.rsp.toBitVec 48 ∧
    s.regs.rbp.toBitVec = x.p + BitVec.ofNat 64 x.m ∧ s.regs.r12.toBitVec = x.e.W + 32768#64 ∧
    s.regs.r13.toBitVec = BitVec.ofNat 64 j ∧ s.regs.rbx.toBitVec = x.p + BitVec.ofNat 64 (c0 + n) ∧
    EndInv x.L x.m ∧ X86WP.RdOK x.p (x.m + 16) ∧ X86WP.RdOK (Kraken.Labels.label! "pn_blob__lits").toBitVec 27 ∧
    StoreOK st w x.anonH x.lzH ∧ StoreEnvOK st w e ∧ EnvOK e ∧ EnvKeepB x.e e ∧ WGrow2 x.w w ∧
    WholeAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec w ∧ EnvAcc s.regs.r14.toBitVec e ∧
    TmpOK e.scr.tmp tt ∧ entriesPre x.anonH x.lzH pre #[] x.st = some (tab0, st0) ∧
    rdEntry (line ((win x).drop c0)) = some (en, (line ((win x).drop c0)).drop n) ∧
    0x0A#8 ∉ ((win x).drop c0).take n ∧ entHMkF2 x.anonH x.lzH tab0 en st0 = some (hv, st) ∧
    HdrOK (win x) R ∧ R < 10 ^ 19 ∧ LinesAt (win x) c0 (line (win x) :: pre) ∧ c0 + n ≤ x.m ∧
    Store.Ext x.st st ∧ FreshFrom x.st st w.img ∧ WGeo x.w w ∧
    (ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 st w.img.us)

/-- The ghosts of the loop. -/
structure LG where
  R : Nat
  c : Nat
  st : Store
  w : WholeImg2
  e : Env
  tab : Array HVal
  pre : Lines

/-- Inside a line: the loop's facts, and there is a slot left. -/
def InP (G : Nat) (x : BlobArgs) (t : MachineData) (g : LG) (s : MachineData) : Prop :=
  LoopPre G x t g.R g.c g.st g.w g.e g.tab g.pre s ∧ g.tab.size < 131072

/-- The loop's facts name `rsp`, `rbx`, `rbp`, `r12` to `r15` and what a call keeps, nothing else. -/
theorem InP.same {G : Nat} {x : BlobArgs} {t s s' : MachineData} {g : LG} (h : InP G x t g s) (h1 : s'.regs.rsp = s.regs.rsp) (h2 : s'.regs.rbx = s.regs.rbx)
    (h3 : s'.regs.rbp = s.regs.rbp) (h4 : s'.regs.r12 = s.regs.r12) (h5 : s'.regs.r13 = s.regs.r13) (h6 : s'.regs.r14 = s.regs.r14) (h7 : s'.regs.r15 = s.regs.r15)
    (h8 : s'.df = s.df) (h9 : Kept s s') : InP G x t g s' := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩, b⟩ := h
  refine ⟨?_, b⟩
  unfold LoopPre
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  exact ⟨a1, a2, a3, a4, a5, kept_trans a6 h9, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩

/-- A short line's beginning was read. -/
def Beg (x : BlobArgs) (g : LG) (K : BlobShort.Kind) : Prop := ((win x).drop g.c).take K.len = K.bytes

/-- `r9d` tells lambda and arrow apart. -/
def R9 (K : BlobShort.Kind) (s : MachineData) : Prop := K = .a ∨ BitVec.setWidth 32 s.regs.r9.toBitVec = K.word

/-- The first number is done: it names an expression of the table, its handle is in `r8`, a comma is behind it. -/
structure Fst (x : BlobArgs) (g : LG) (K : BlobShort.Kind) (k1 u1 : Nat) (h1 : Handle) (s : MachineData) : Prop where
  num : BlobShort.Num ((win x).drop (g.c + K.len)) k1 u1
  lt : u1 < g.tab.size
  slot : g.tab[u1] = .e h1
  comma : (win x)[g.c + K.len + k1]? = some 0x2C#8
  r8 : BitVec.setWidth 32 s.regs.r8.toBitVec = BitVec.ofNat 32 h1

inductive Cut
  | entry
  /-- the loop head: the root `R`, the cursor `c`, the store, the images, the reader's cells, the table, the lines -/
  | loop (R c : Nat) (st : Store) (w : WholeImg2) (e : Env) (tab : Array HVal) (pre : Lines)
  /-- the first number of a lambda's or an arrow's line begins -/
  | pair (K : BlobShort.Kind) (g : LG)
  /-- the first number's digits -/
  | v1 (K : BlobShort.Kind) (g : LG) (k : Nat) (y : BitVec 32)
  /-- the second number's digits -/
  | v2 (K : BlobShort.Kind) (g : LG) (k1 u1 : Nat) (h1 : Handle) (k : Nat) (y : BitVec 32)
  /-- the line goes to `pn_entry` -/
  | any (g : LG)
  /-- a short line's node was made -/
  | made (g : LG) (n : Nat) (en : PEnt) (h : Handle) (st' : Store) (w' : WholeImg2) (e' : Env)
  | next (g : LG) (n : Nat) (en : PEnt) (hv : HVal) (st' : Store) (w' : WholeImg2) (e' : Env)
  /-- the close: the root, the last entry's line `c0` and length `n`, the stores before and after it, the images,
  the cells, the table before it, its handle, the entry, the lines before it -/
  | close (R c0 n : Nat) (st0 st : Store) (w : WholeImg2) (e : Env) (tab0 : Array HVal) (hv : HVal) (en : PEnt)
      (pre : Lines)

def v1Lab : BlobShort.Kind → String
  | .a => "pn_blob__f_val" | .lam => "pn_blob__h_val" | .fa => "pn_blob__h_val"
def v2Lab : BlobShort.Kind → String
  | .a => "pn_blob__g_val" | .lam => "pn_blob__i_val" | .fa => "pn_blob__i_val"

theorem envAcc_of {S : BitVec 64} {e e' : Env} (h : EnvAcc S e) (hW : e'.W = e.W) (hs : e'.sbase = e.sbase)
    (hc : e'.cap = e.cap) : EnvAcc S e' := by
  unfold EnvAcc at *
  rw [hW, hs, hc]
  exact h

/-- The reader's cells with PNTMP's slot `j` set to `v`. -/
def setTmp (e : Env) (j : Nat) (v : BitVec 64) : Env := { e with scr := { e.scr with tmp := e.scr.tmp.set j v } }

/-- The frame below the entry's `rsp - 40` (= `r`): the room of `G`, the root slot, the four saved registers and the
return address, the readers' cells. -/
def frm (G : Nat) (x : BlobArgs) (R : SepProp) (ra : Int64) (t : MachineData) (r B S : BitVec 64) (Rt : Nat)
    (w : WholeImg2) (e : Env) : SepProp :=
  memRegion (r - BitVec.ofNat 64 G) G ∗ (r ↦₆₄ BitVec.ofNat 64 Rt) ∗ ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ (dat x B S w e ∗ R)

def cuts2 (G : Nat) (x : BlobArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pn_blob" | .loop _ _ _ _ _ _ _ => "pn_blob__entry"
      | .pair _ _ => "pn_blob__pair" | .v1 K _ _ _ => v1Lab K | .v2 K _ _ _ _ _ _ => v2Lab K | .any _ => "pn_blob__any"
      | .made _ _ _ _ _ _ _ => "pn_blob__made" | .next _ _ _ _ _ _ _ => "pn_blob__next"
      | .close _ _ _ _ _ _ _ _ _ _ _ => "pn_blob__close"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ pnBlobC.args x s ∧ pnBlobC.acc x s ∧ StackOK (G + 40) s
    | .loop Rt c st w e tab pre => fun s => LoopPre G x t Rt c st w e tab pre s
    | .pair K g => fun s => InP G x t g s ∧ K ≠ .a ∧ Beg x g K ∧ s.regs.rdi.toBitVec = x.p + BitVec.ofNat 64 (g.c + K.len) ∧ R9 K s
    | .v1 K g k y => fun s => InP G x t g s ∧ Beg x g K ∧ Dig ((win x).drop (g.c + K.len)) k y ∧ s.regs.rdi.toBitVec = x.p + BitVec.ofNat 64 (g.c + K.len + k) ∧
        BitVec.setWidth 32 s.regs.rax.toBitVec = y ∧ R9 K s
    | .v2 K g k1 u1 h1 k y => fun s => InP G x t g s ∧ Beg x g K ∧ Fst x g K k1 u1 h1 s ∧ Dig ((win x).drop (g.c + K.len + k1 + 1)) k y ∧
        s.regs.rdi.toBitVec = x.p + BitVec.ofNat 64 (g.c + K.len + k1 + 1 + k) ∧ BitVec.setWidth 32 s.regs.rax.toBitVec = y ∧ R9 K s
    | .any g => fun s => InP G x t g s
    | .made g n en h st' w' e' => fun s => ClosePre G x t g.R g.c n g.st st' w' e' g.tab (.e h) en g.pre g.tab.size g.tab s ∧ TabDec st' (g.tab.push (.e h)) ∧ g.tab.size < 131072 ∧
        h < 2 ^ 32 ∧ BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.ofNat 32 h
    | .next g n en hv st' w' e' => fun s => ClosePre G x t g.R g.c n g.st st' w' e' g.tab hv en g.pre g.tab.size (g.tab.push hv) s ∧ TabDec st' (g.tab.push hv) ∧ g.tab.size < 131072
    | .close Rt c0 n st0 st w e tab0 hv en pre => fun s => ClosePre G x t Rt c0 n st0 st w e tab0 hv en pre (tab0.size + 1) (tab0.push hv) s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (G + 40)) (G + 40) ∗ (pnBlobC.pre x t.noMem ∗ R))
    | .loop Rt _ _ w e _ _ => fun s => Satisfies (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec Rt w e)
    | .pair _ g => fun s => Satisfies (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec g.R g.w g.e)
    | .v1 _ g _ _ => fun s => Satisfies (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec g.R g.w g.e)
    | .v2 _ g _ _ _ _ _ => fun s => Satisfies (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec g.R g.w g.e)
    | .any g => fun s => Satisfies (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec g.R g.w g.e)
    | .made g _ _ _ _ w' e' => fun s => Satisfies (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec g.R w' e')
    | .next g _ _ _ _ w' e' => fun s => Satisfies (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec g.R w' e')
    | .close Rt _ _ _ _ w e _ _ _ _ => fun s => Satisfies (frm G x R ra t s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec Rt w e)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop _ _ _ _ _ tab _ => fun _ => 16 * (131072 - tab.size) + 15
    | .pair _ g => fun _ => 16 * (131072 - g.tab.size) + 9
    | .v1 _ g _ _ => fun _ => 16 * (131072 - g.tab.size) + 7
    | .v2 _ g _ _ _ _ _ => fun _ => 16 * (131072 - g.tab.size) + 5
    | .any g => fun _ => 16 * (131072 - g.tab.size) + 4
    | .made g _ _ _ _ _ _ => fun _ => 16 * (131072 - g.tab.size) + 3
    | .next g _ _ _ _ _ _ => fun _ => 16 * (131072 - g.tab.size) + 2
    | .close _ _ _ _ _ _ _ _ _ _ _ => fun _ => 0

end ConLecheX86.F2.Prove.PinsC16.Blob
