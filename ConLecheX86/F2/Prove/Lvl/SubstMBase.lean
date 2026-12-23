import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.Lvl.Subst
import ConLecheX86.F2.Prove.Lvl.SubstMC
import ConLecheX86.F2.Prove.F5c.LPModel
import ConLecheX86.F2.Prove.F5c.ILPGoFacts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F5c
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)
open ConLecheX86.F2.Prove.F5c (SubstArgs lvlSubstC)

namespace ConLecheX86.F2.Prove.Lvl.SubstM

/-! ## The code -/

/-- `lvl_subst_m:` (7 instructions). -/
def w0 : Program := ⸨prog|
lvl_subst_m:
  movl %ecx, %eax
  cmpb $20, 0(%r15,%rax,4)
  jne lvl_subst_m__np
  movl 8(%r15,%rax,4), %r9d
  cmpl (%rdi), %r9d
  jne lvl_subst_m__ret0
  movl (%rsi), %eax⸩

/-- `lvl_subst_m__ret0:` (1 instruction). -/
def w1 : Program := ⸨prog|
lvl_subst_m__ret0:
  retq⸩

/-- `lvl_subst_m__np:` (13 instructions). -/
def w2 : Program := ⸨prog|
lvl_subst_m__np:
  testl $512, 0(%r15,%rax,4)
  je lvl_subst_m__ret0
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  subq $2048, %rsp
  movl (%rdi), %ebx
  movl (%rsi), %ebp
  movq %rsp, %r12
  xorl %edx, %edx
  xorl %r8d, %r8d⸩

/-- `lvl_subst_m__zero:` (11 instructions). -/
def w3 : Program := ⸨prog|
lvl_subst_m__zero:
  movq %rdx, (%r12,%r8,8)
  addq $1, %r8
  cmpq $256, %r8
  jne lvl_subst_m__zero
  movl %ecx, %edi
  callq lvl_subst_m_go
  addq $2048, %rsp
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `lvl_subst_m_go:` (15 instructions). -/
def g0 : Program := ⸨prog|
lvl_subst_m_go:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movzbl 0(%r15,%rdi,4), %ecx
  cmpl $20, %ecx
  je lvl_subst_m_go__param
  testl $512, 0(%r15,%rdi,4)
  je lvl_subst_m_go__self
  cmpl $17, %ecx
  je lvl_subst_m_go__succ
  movabsq $11400714819323198485, %rax
  imulq %rdi, %rax
  shrq $56, %rax
  movq (%r12,%rax,8), %rcx
  cmpl %edi, %ecx
  jne lvl_subst_m_go__walk⸩

/-- `lvl_subst_m_go__hit:` (3 instructions). -/
def g1 : Program := ⸨prog|
lvl_subst_m_go__hit:
  movq %rcx, %rax
  shrq $32, %rax
  retq⸩

/-- `lvl_subst_m_go__param:` (4 instructions). -/
def g2 : Program := ⸨prog|
lvl_subst_m_go__param:
  cmpl 8(%r15,%rdi,4), %ebx
  jne lvl_subst_m_go__self
  movl %ebp, %eax
  retq⸩

/-- `lvl_subst_m_go__self:` (2 instructions). -/
def g3 : Program := ⸨prog|
lvl_subst_m_go__self:
  movl %edi, %eax
  retq⸩

/-- `lvl_subst_m_go__succ:` (9 instructions). -/
def g4 : Program := ⸨prog|
lvl_subst_m_go__succ:
  pushq %r13
  movl %edi, %r13d
  movl 8(%r15,%rdi,4), %edi
  callq lvl_subst_m_go
  cmpl 8(%r15,%r13,4), %eax
  je lvl_subst_m_go__succ_same
  movl %eax, %edi
  popq %r13
  jmp st_mk_lsucc⸩

/-- `lvl_subst_m_go__succ_same:` (3 instructions). -/
def g5 : Program := ⸨prog|
lvl_subst_m_go__succ_same:
  movl %r13d, %eax
  popq %r13
  retq⸩

/-- `lvl_subst_m_go__walk:` (16 instructions). -/
def g6 : Program := ⸨prog|
lvl_subst_m_go__walk:
  pushq %r13
  subq $16, %rsp
  movl %edi, %r13d
  movl 8(%r15,%rdi,4), %edi
  callq lvl_subst_m_go
  movl %eax, (%rsp)
  movl 12(%r15,%r13,4), %edi
  callq lvl_subst_m_go
  movl %eax, %esi
  movl (%rsp), %edi
  cmpl 8(%r15,%r13,4), %edi
  jne lvl_subst_m_go__mk
  cmpl 12(%r15,%r13,4), %esi
  jne lvl_subst_m_go__mk
  movl %r13d, %eax
  jmp lvl_subst_m_go__put⸩

/-- `lvl_subst_m_go__mk:` (4 instructions). -/
def g7 : Program := ⸨prog|
lvl_subst_m_go__mk:
  cmpb $18, 0(%r15,%r13,4)
  jne lvl_subst_m_go__imax
  callq st_mk_lmax
  jmp lvl_subst_m_go__put⸩

/-- `lvl_subst_m_go__imax:` (1 instruction). -/
def g8 : Program := ⸨prog|
lvl_subst_m_go__imax:
  callq st_mk_limax⸩

/-- `lvl_subst_m_go__put:` (10 instructions). -/
def g9 : Program := ⸨prog|
lvl_subst_m_go__put:
  movabsq $11400714819323198485, %rcx
  imulq %r13, %rcx
  shrq $56, %rcx
  movl %eax, %edx
  shlq $32, %rdx
  orq %r13, %rdx
  movq %rdx, (%r12,%rcx,8)
  addq $16, %rsp
  popq %r13
  retq⸩

/-- `lvl_subst_m`. -/
def codeW : Program := w0 ++ w1 ++ w2 ++ w3

/-- `lvl_subst_m_go`. -/
def codeG : Program := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9

/-- The file: the two functions. -/
def code : Program := codeW ++ codeG

/-- The blocks above are the reader's reading of the text's file. -/
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.lvl_subst_m := by rfl

/-! ## The memo -/

/-- The lists' lookup is the lookup of the one name `p`, with the level `z`. -/
def One (ks us : List Handle) (p z : Nat) : Prop :=
  ∀ nm, lpLookupS ks us nm = if nm = p then some z else none

theorem one_pair (p z : Nat) : One [p] [z] p z := by
  intro nm
  by_cases h : nm = p
  · subst h; simp [lpLookupS]
  · have h' : (p == nm) = false := by simpa using fun e => h e.symm
    simp [lpLookupS, h, h']

/-- What a word of the memo says at the store `st`. -/
def SlotOK (ks us : List Handle) (st : Store) (w : BitVec 64) : Prop :=
  w.toNat % 2 ^ 32 ≠ 0 →
    (st.decodeL (w.toNat % 2 ^ 32)).isSome = true ∧
      substLWF2 st ks us (w.toNat % 2 ^ 32) = some (w.toNat / 2 ^ 32, st) ∧
      (st.decodeL (w.toNat / 2 ^ 32)).isSome = true

/-- **The memo's invariant** at the store `st`. -/
def MemoM (ks us : List Handle) (st : Store) (ws : List (BitVec 64)) : Prop :=
  ws.length = 256 ∧ ∀ i, i < 256 → SlotOK ks us st (ws.getD i 0#64)

/-- An empty memo. -/
theorem memoM_zero {ks us : List Handle} {st : Store} {ws : List (BitVec 64)} (hl : ws.length = 256)
    (h : ∀ i, i < 256 → ws.getD i 0#64 = 0#64) : MemoM ks us st ws :=
  ⟨hl, fun i hi hne => absurd (by rw [h i hi]; rfl) hne⟩

/-- A larger store keeps the memo. -/
theorem memoM_ext {ks us : List Handle} {st st' : Store} {ws : List (BitVec 64)} (hwf : st.WF2)
    (hl : LvOK ks us st = true) (hx : st.Ext st') (hwf' : st'.WF2) (h : MemoM ks us st ws) :
    MemoM ks us st' ws := by
  refine ⟨h.1, fun i hi hne => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.2 i hi hne
  exact ⟨Subst.decodeL_some_ext hx h1, ConLecheX86.F2.Prove.F5c.substLW_rewalk _ st _ st hwf hl h1 h2 st' hx hwf',
    Subst.decodeL_some_ext hx h3⟩

/-- The word of a finished visit: the node `h` in the low half, its result `r` in the high half. -/
theorem slot_word {r h : BitVec 64} (hh : h.toNat < 2 ^ 32) (hr : r.toNat < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r) <<< 32 ||| h).toNat = r.toNat * 2 ^ 32 + h.toNat := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have e : (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = r.toNat := by
    simp only [BitVec.toNat_setWidth]; omega
  rw [e, Nat.mod_eq_of_lt (by omega), show r.toNat * 2 ^ 32 = 2 ^ 32 * r.toNat by omega, Nat.two_pow_add_eq_or_of_lt hh]

theorem memoM_put {ks us : List Handle} {st0 st' : Store} {ws : List (BitVec 64)} {h r i : Nat} {w : BitVec 64}
    (hwf : st0.WF2) (hl : LvOK ks us st0 = true) (hx : st0.Ext st') (hwf' : st'.WF2) (hm : MemoM ks us st' ws)
    (hd : (st0.decodeL h).isSome = true) (hrun : substLWF2 st0 ks us h = some (r, st'))
    (hdr : (st'.decodeL r).isSome = true) (hh : h < 2 ^ 32) (hw : w.toNat = r * 2 ^ 32 + h) :
    MemoM ks us st' (ws.set i w) := by
  refine ⟨by rw [List.length_set]; exact hm.1, fun j hj => ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hij : i = j
  · subst hij
    have hlt : i < ws.length := by rw [hm.1]; exact hj
    simp only [if_true, if_pos hlt, Option.getD_some]
    intro _
    have e1 : w.toNat % 2 ^ 32 = h := by rw [hw]; omega
    have e2 : w.toNat / 2 ^ 32 = r := by rw [hw]; omega
    rw [e1, e2]
    exact ⟨Subst.decodeL_some_ext hx hd,
      ConLecheX86.F2.Prove.F5c.substLW_rewalk h st0 r st' hwf hl hd hrun st' (Subst.ext_refl _) hwf', hdr⟩
  · rw [if_neg hij, ← List.getD_eq_getElem?_getD]
    exact hm.2 j hj

/-! ## The contract of the walk -/

/-- The ghost values of a walk call: the store and its images, the model's lists, the name `p` and the level `z`, the
memo's address and words, the limit word, the stack area's bottom, the handle. -/
structure MArgs (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  ks : List Handle
  us : List Handle
  p : Nat
  z : Nat
  mb : BitVec 64
  ws : List (BitVec 64)
  lim : BitVec 64
  lo : BitVec 64
  h : Nat

/-- The memory of a call. -/
def MCells (V : Tables2) (mb lim lo B S r : BitVec 64) (img : StoreImg2) (vi : V.Img) (ws : List (BitVec 64)) :
    SepProp :=
  StoreCells2 B S img ∗ V.cells S vi ∗ (mb ↦₆₄* ws) ∗ LimitCell S lim ∗ StackCells lo r

/-- The pure part of the walk's post. -/
def MPhi (V : Tables2) (x : MArgs V) (S : BitVec 64) (r : Nat) (st' : Store) (img' : StoreImg2) (vi' : V.Img)
    (ws' : List (BitVec 64)) : Prop :=
  substLWF2 x.st x.ks x.us x.h = some (r, st') ∧ StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc S vi' ∧
    StoreStep2 x.st st' x.img img' ∧ x.st.Ext st' ∧ (st'.decodeL r).isSome = true ∧ MemoM x.ks x.us st' ws'

/-- The static facts of a walk call. -/
structure MStat (V : Tables2) (x : MArgs V) : Prop where
  ok : StoreImgOK2 x.st x.img
  tabs : V.ok x.st x.img x.vi
  lv : LvOK x.ks x.us x.st = true
  one : One x.ks x.us x.p x.z
  p32 : x.p < 2 ^ 32
  z32 : x.z < 2 ^ 32
  zdec : (x.st.decodeL x.z).isSome = true
  memo : MemoM x.ks x.us x.st x.ws
  hdec : (x.st.decodeL x.h).isSome = true
  room : x.lo.toNat + 32 ≤ x.lim.toNat

variable [XHost]

def goMC (V : Tables2) : Contract (MArgs V) where
  pre x t := MCells V x.mb x.lim x.lo t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.img x.vi x.ws
  args x t := MStat V x ∧ t.regs.rbx.toBitVec.toNat = x.p ∧ t.regs.rbp.toBitVec.toNat = x.z ∧
    t.regs.r12.toBitVec = x.mb ∧ t.regs.rdi.toBitVec.toNat = x.h
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ws' : List (BitVec 64),
    ⌜MPhi V x t.regs.r14.toBitVec s.regs.rax.toBitVec.toNat st' img' vi' ws'⌝ ∗
    MCells V x.mb x.lim x.lo t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi' ws'
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK x.mb 2048 ∧ StackArea x.lo t.regs.rsp.toBitVec

/-- The contract for handles below `n` (the induction: every call goes to a smaller handle). -/
def goBelowM (V : Tables2) (n : Nat) : Contract (MArgs V) :=
  { goMC V with args := fun x t => (goMC V).args x t ∧ x.h < n }

end ConLecheX86.F2.Prove.Lvl.SubstM
