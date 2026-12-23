import ConLecheX86.Prove.F1.PvRecs
import ConLecheX86.F2.Prove.F1.PvTele

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F1.PvRecs

open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PvRecs (D)

def b0 : Program := ⸨prog|
pv_recs:
  movq 16(%rdi), %rax
  movq 24(%rdi), %rcx⸩

def b1 : Program := ⸨prog|
pv_recs__nest:
  testq %rcx, %rcx
  jz pv_recs__flat
  cmpq $0, 96(%rax)
  jnz pv_recs__none
  addq $160, %rax
  subq $1, %rcx
  jmp pv_recs__nest⸩

def b2 : Program := ⸨prog|
pv_recs__none:
  ret⸩

def b3 : Program := ⸨prog|
pv_recs__flat:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %rdi, %rbp
  movq %rsi, %r12
  movq 48(%rbp), %rbx
  movq 56(%rbp), %rax
  movq %rax, (%rsp)⸩

def b4 : Program := ⸨prog|
pv_recs__rec:
  cmpq $0, (%rsp)
  jz pv_recs__ret
  cmpq 88(%rbx), %r12
  jnz cl_reject
  movq 24(%rbp), %rax
  cmpq 80(%rbx), %rax
  jnz cl_reject
  movq 40(%rbp), %rax
  cmpq 72(%rbx), %rax
  jnz cl_reject
  movq 56(%rbx), %rcx
  movzbl (%r15, %rcx, 4), %eax
  cmpl $25, %eax
  jnz pv_recs__next
  movl 12(%r15, %rcx, 4), %edx
  movzbl (%r15, %rdx, 4), %eax
  cmpl $28, %eax
  jnz pv_recs__next
  cmpq $3, 8(%r15, %rdx, 4)
  jnz pv_recs__next
  cmpq $6514034, 16(%r15, %rdx, 4)
  jnz pv_recs__next
  movl 8(%r15, %rcx, 4), %eax
  movq %rax, 16(%rsp)
  movq 16(%rbp), %r13
  movq 24(%rbp), %rax
  movq %rax, 8(%rsp)⸩

def b5 : Program := ⸨prog|
pv_recs__ty:
  cmpq $0, 8(%rsp)
  jz pv_recs__next
  movq 16(%rsp), %rax
  cmpq 80(%r13), %rax
  jnz pv_recs__tynext
  movq 112(%r13), %rdi
  call pv_tele
  testl %edx, %edx
  jz pv_recs__tynext
  subq %r12, %rax
  jb cl_reject
  cmpq 64(%rbx), %rax
  jnz cl_reject⸩

def b6 : Program := ⸨prog|
pv_recs__tynext:
  addq $160, %r13
  subq $1, 8(%rsp)
  jmp pv_recs__ty⸩

def b7 : Program := ⸨prog|
pv_recs__next:
  addq $120, %rbx
  subq $1, (%rsp)
  jmp pv_recs__rec⸩

def b8 : Program := ⸨prog|
pv_recs__ret:
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  ret⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.pv_recs := by rfl

def StrOK (st : Store) (us : List (BitVec 32)) : Prop :=
  ∀ h x, st.viewS? h = some x → u64At us (h + 2) = BitVec.ofNat 64 x.utf8ByteSize ∧
    (0 < x.utf8ByteSize → x.utf8ByteSize ≤ 8 → u64At us (h + 4) = BitVec.ofNat 64 (ConLecheX86.Prove.F1.PvRecs.bytesLE x.toUTF8.toList))

/-- The ghost values of a call: LREC (address, words), INDBUF (base, words) with the TYPE blocks at word offset
`o` (`n`) and the REC blocks at word offset `or` (`m`), the constructor count `c`, the arena (base, words) and its
store, and the declared parameter count `nPd`. -/
structure Args where
  lr : BitVec 64
  LR : List (BitVec 64)
  ib : BitVec 64
  IW : List (BitVec 64)
  o : Nat
  n : Nat
  c : Nat
  or : Nat
  m : Nat
  B : BitVec 64
  us : List (BitVec 32)
  st : Store
  nPd : Nat

/-- Some type of the block is nested (`numNested`, word 12, not 0). -/
def Nested (x : Args) : Prop := ∃ i, i < x.n ∧ wn x.IW (x.o + 20 * i + 12) ≠ 0

def RecOK (x : Args) (r : Nat) : Prop :=
  wn x.IW (x.or + 15 * r + 11) = x.nPd ∧ wn x.IW (x.or + 15 * r + 10) = x.n ∧
  wn x.IW (x.or + 15 * r + 9) = x.c ∧
  ∀ T sx, x.st.viewN? (wn x.IW (x.or + 15 * r + 7)) = some (.str T sx) → x.st.decodeS sx = some "rec" →
    ∀ i, i < x.n → wn x.IW (x.o + 20 * i + 10) = T →
      ∃ v, piSortTeleLenH x.st (wn x.IW (x.o + 20 * i + 14)) 0 = .ok v ∧
        ∀ len, v = some len → x.nPd + wn x.IW (x.or + 15 * r + 8) = len

/-- What the caller gives: `rdi` LREC (words 2, 3, 5, 6, 7: the TYPE blocks, `n`, `c`, the REC blocks, `m`),
`rsi` = `nPd`, `r15` the arena; each recursor's name word a handle of a name node and each type's type word a
handle of an expression node of a well-formed store whose arena words stand for it, its STR nodes included. -/
def ArgsOK (x : Args) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec = x.lr ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 x.nPd ∧ s.regs.r15.toBitVec = x.B ∧
  x.LR.length = 12 ∧ x.LR.getD 2 0#64 = x.ib + BitVec.ofNat 64 (8 * x.o) ∧
  x.LR.getD 3 0#64 = BitVec.ofNat 64 x.n ∧ x.LR.getD 5 0#64 = BitVec.ofNat 64 x.c ∧
  x.LR.getD 6 0#64 = x.ib + BitVec.ofNat 64 (8 * x.or) ∧ x.LR.getD 7 0#64 = BitVec.ofNat 64 x.m ∧
  x.o + 20 * x.n ≤ x.IW.length ∧ x.or + 15 * x.m ≤ x.IW.length ∧ 8 * x.IW.length < 2 ^ 64 ∧
  x.c < 2 ^ 64 ∧ x.nPd < 2 ^ 64 ∧
  x.st.WF2 ∧ ArenaOK2 x.st x.us ∧ StrOK x.st x.us ∧
  (∀ r, r < x.m → wn x.IW (x.or + 15 * r + 7) < 2 ^ 32 ∧ (x.st.viewN? (wn x.IW (x.or + 15 * r + 7))).isSome) ∧
  ∀ i, i < x.n → wn x.IW (x.o + 20 * i + 14) < 2 ^ 32 ∧ (x.st.viewE? (wn x.IW (x.o + 20 * i + 14))).isSome

/-- The memory of a call. -/
def Cells (x : Args) : SepProp := (x.lr ↦₆₄* x.LR) ∗ (x.ib ↦₆₄* x.IW) ∗ (X86WP.Heap.pointsToWords32 x.B x.us)

variable [XHost]

def pvRecsC : Contract Args where
  pre x _ := Cells x
  args x t := ArgsOK x t
  acc x _ := X86WP.RdOK x.lr (8 * x.LR.length) ∧ X86WP.RdOK x.ib (8 * x.IW.length) ∧
    X86WP.RdOK x.B (4 * x.us.length)
  post x _ _ := Cells x
  res x _ _ := Nested x ∨ ∀ r, r < x.m → RecOK x r
  ends _ t a s := GiveUpAt t a s

/-- The pure facts of a call: `ArgsOK` without the registers, and the access facts of `acc`. -/
structure Facts (x : Args) : Prop where
  lr_len : x.LR.length = 12
  lr2 : x.LR.getD 2 0#64 = x.ib + BitVec.ofNat 64 (8 * x.o)
  lr3 : x.LR.getD 3 0#64 = BitVec.ofNat 64 x.n
  lr5 : x.LR.getD 5 0#64 = BitVec.ofNat 64 x.c
  lr6 : x.LR.getD 6 0#64 = x.ib + BitVec.ofNat 64 (8 * x.or)
  lr7 : x.LR.getD 7 0#64 = BitVec.ofNat 64 x.m
  tyl : x.o + 20 * x.n ≤ x.IW.length
  recl : x.or + 15 * x.m ≤ x.IW.length
  iw64 : 8 * x.IW.length < 2 ^ 64
  c64 : x.c < 2 ^ 64
  npd64 : x.nPd < 2 ^ 64
  wf : x.st.WF2
  arena : ArenaOK2 x.st x.us
  str : StrOK x.st x.us
  recs : ∀ r, r < x.m → wn x.IW (x.or + 15 * r + 7) < 2 ^ 32 ∧ (x.st.viewN? (wn x.IW (x.or + 15 * r + 7))).isSome
  tys : ∀ i, i < x.n → wn x.IW (x.o + 20 * i + 14) < 2 ^ 32 ∧ (x.st.viewE? (wn x.IW (x.o + 20 * i + 14))).isSome
  aIW : X86WP.RdOK x.ib (8 * x.IW.length)
  aAW : X86WP.RdOK x.B (4 * x.us.length)

/-- The checks of type `i` for recursor `r` whose name's prefix is `T`. -/
def TyOK (x : Args) (r T i : Nat) : Prop :=
  wn x.IW (x.o + 20 * i + 10) = T →
    ∃ v, piSortTeleLenH x.st (wn x.IW (x.o + 20 * i + 14)) 0 = .ok v ∧
      ∀ len, v = some len → x.nPd + wn x.IW (x.or + 15 * r + 8) = len

/-- The three count words of recursor `r`. -/
def CountsOK (x : Args) (r : Nat) : Prop :=
  wn x.IW (x.or + 15 * r + 11) = x.nPd ∧ wn x.IW (x.or + 15 * r + 10) = x.n ∧ wn x.IW (x.or + 15 * r + 9) = x.c

/-- `T` is the prefix of recursor `r`'s name whenever that name is a `str` node. -/
def PrefixIs (x : Args) (r T : Nat) : Prop :=
  ∀ T' sx, x.st.viewN? (wn x.IW (x.or + 15 * r + 7)) = some (.str T' sx) → T' = T

theorem facts_of {x : Args} {s : MachineData} (h : ArgsOK x s) (ha : X86WP.RdOK x.ib (8 * x.IW.length))
    (hb : X86WP.RdOK x.B (4 * x.us.length)) : Facts x := by
  obtain ⟨-, -, -, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, ha, hb⟩
