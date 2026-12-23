import ConLecheX86.Prove.F11.GenView
import ConLecheX86.Prove.F11.G4.P2Spec
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86Text.F11Gen1
import ConLecheX86.M4b.GenRec
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P6.MinorTy

def b0 : Program := ⸨prog|
ib_class_minor_ty:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $104, %rsp
  movq %rdi, %rbx
  movq %rsi, 0(%rsp)
  movq %rdx, %r12
  movq %rcx, 8(%rsp)
  movq 16(%rbx), %rdi
  movl 4(%rbx), %esi
  movq 0(%rsp), %rdx
  callq ib_tmaj_at
  movq %rax, 16(%rsp)
  movl 4(%r12), %edi
  movl 8(%r12), %esi
  movq 8(%rsp), %rdx
  callq ib_open_pis
  testl %eax, %eax
  je ib_class_minor_ty__none
  movq %rax, 32(%rsp)
  movq %rdx, 24(%rsp)
  movq %rdx, %rdi
  movl 4(%r12), %esi
  movl 12(%r12), %edx
  callq ib_target_pi_doms_with
  testl %eax, %eax
  je ib_class_minor_ty__none
  movq %rdx, 40(%rsp)
  movl 4(%r12), %edi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 48(%rsp)
  xorl %r13d, %r13d
  xorl %ebp, %ebp⸩

def b1 : Program := ⸨prog|
ib_class_minor_ty__loop:
  movl 4(%r12), %eax
  cmpq %rax, %r13
  je ib_class_minor_ty__concl
  imulq $8, %r13, %rax
  addq 16(%r12), %rax
  movl 0(%rax), %esi
  testl %esi, %esi
  je ib_class_minor_ty__next
  subl $1, %esi
  movq %rsi, 88(%rsp)
  movl 4(%rax), %edx
  movq %rdx, 96(%rsp)
  movq 8(%rsp), %r8
  movl 4(%r12), %eax
  addq %rax, %r8
  addq %rbp, %r8
  movq %r8, 64(%rsp)
  movq 40(%rsp), %rcx
  movl 0(%rcx,%r13,4), %ecx
  movq %rbx, %rdi
  callq ib_gen_ih_parts
  testq %rax, %rax
  je ib_class_minor_ty__none
  movq %rax, 56(%rsp)
  movq 24(%rsp), %rcx
  movl 0(%rcx,%r13,4), %edi
  movq 0(%rax), %rsi
  xorl %edx, %edx
  movq 96(%rsp), %rcx
  callq mk_app_n
  movl %eax, 72(%rsp)
  movq %rbx, %rdi
  movq 88(%rsp), %rsi
  callq ib_gen_mot_var
  movl %eax, %edi
  movq 56(%rsp), %rax
  movq 8(%rax), %rsi
  xorl %edx, %edx
  movq 16(%rax), %rcx
  callq mk_app_n
  movl %eax, %edi
  movl 72(%rsp), %esi
  callq st_mk_app
  movl %eax, 80(%rsp)
  movq 56(%rsp), %rax
  movq 0(%rax), %rdi
  movq 96(%rsp), %rsi
  callq ib_gen_binders
  movq %rax, %rdi
  movq 96(%rsp), %rsi
  movq 64(%rsp), %rdx
  movl 80(%rsp), %ecx
  callq ib_close_tele
  movq 48(%rsp), %rcx
  movl %eax, 0(%rcx,%rbp,4)
  addq $1, %rbp⸩

def b2 : Program := ⸨prog|
ib_class_minor_ty__next:
  addq $1, %r13
  jmp ib_class_minor_ty__loop⸩

def b3 : Program := ⸨prog|
ib_class_minor_ty__concl:
  movl 32(%rsp), %edi
  callq spine_len
  movq %rax, 88(%rsp)
  leaq 0(,%rax,4), %rdi
  callq ib_alloc
  movq %rax, 96(%rsp)
  movl 32(%rsp), %edi
  movq %rax, %rsi
  movq 88(%rsp), %rdx
  callq spine_fill
  movq 16(%rsp), %rax
  movl 0(%r12), %edi
  movl 4(%rax), %esi
  callq st_mk_const
  movl %eax, %edi
  movq 16(%rsp), %rax
  movq 24(%rax), %rsi
  xorl %edx, %edx
  movl 8(%rax), %ecx
  callq mk_app_n
  movl %eax, %edi
  movq 24(%rsp), %rsi
  xorl %edx, %edx
  movl 4(%r12), %ecx
  callq mk_app_n
  movl %eax, 72(%rsp)
  movq %rbx, %rdi
  movq 0(%rsp), %rsi
  callq ib_gen_mot_var
  movl %eax, %edi
  movq 96(%rsp), %rsi
  movq 16(%rsp), %rax
  movl 8(%rax), %edx
  movq 88(%rsp), %rcx
  callq mk_app_n
  movl %eax, %edi
  movl 72(%rsp), %esi
  callq st_mk_app
  movl %eax, 80(%rsp)
  movl 4(%r12), %edi
  addq %rbp, %rdi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 56(%rsp)
  xorl %ecx, %ecx⸩

def b4 : Program := ⸨prog|
ib_class_minor_ty__cp1:
  movl 4(%r12), %edx
  cmpq %rdx, %rcx
  je ib_class_minor_ty__cp1d
  movq 24(%rsp), %rdx
  movl 0(%rdx,%rcx,4), %edx
  movzbl 0(%r15,%rdx,8), %esi
  cmpl $2, %esi
  jne ib_class_minor_ty__cp1k
  movl 12(%r15,%rdx,8), %edx⸩

def b5 : Program := ⸨prog|
ib_class_minor_ty__cp1k:
  movl %edx, 0(%rax,%rcx,4)
  addq $1, %rcx
  jmp ib_class_minor_ty__cp1⸩

def b6 : Program := ⸨prog|
ib_class_minor_ty__cp1d:
  leaq 0(%rax,%rcx,4), %r8
  xorl %ecx, %ecx⸩

def b7 : Program := ⸨prog|
ib_class_minor_ty__cp2:
  cmpq %rbp, %rcx
  je ib_class_minor_ty__cp2d
  movq 48(%rsp), %rdx
  movl 0(%rdx,%rcx,4), %edx
  movl %edx, 0(%r8,%rcx,4)
  addq $1, %rcx
  jmp ib_class_minor_ty__cp2⸩

def b8 : Program := ⸨prog|
ib_class_minor_ty__cp2d:
  movq %rax, %rdi
  movl 4(%r12), %esi
  addq %rbp, %rsi
  movq 8(%rsp), %rdx
  movl 80(%rsp), %ecx
  callq ib_close_tele
  movl %eax, %eax
  jmp ib_class_minor_ty__ret⸩

def b9 : Program := ⸨prog|
ib_class_minor_ty__none:
  xorl %eax, %eax⸩

def b10 : Program := ⸨prog|
ib_class_minor_ty__ret:
  addq $104, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10

theorem code_eq_text : code = ConLecheX86.Text.F11Gen1.fn.ib_class_minor_ty := by rfl

end ConLecheX86.Prove.F11.G4.P6.MinorTy

namespace ConLecheX86.Prove.F11.G4.P6.PrefixBinders

def b0 : Program := ⸨prog|
ib_class_prefix_binders:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbx
  movl 0(%rbx), %edi
  movq 32(%rbx), %rax
  movl 0(%rax), %eax
  addq %rax, %rdi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, %r12
  movq 8(%rbx), %r8
  xorl %ecx, %ecx⸩

def b1 : Program := ⸨prog|
ib_class_prefix_binders__par:
  movl 0(%rbx), %eax
  cmpq %rax, %rcx
  je ib_class_prefix_binders__pard
  movl 0(%r8,%rcx,4), %edx
  movzbl 0(%r15,%rdx,8), %esi
  cmpl $2, %esi
  jne ib_class_prefix_binders__park
  movl 12(%r15,%rdx,8), %edx⸩

def b2 : Program := ⸨prog|
ib_class_prefix_binders__park:
  movl %edx, 0(%r12,%rcx,4)
  addq $1, %rcx
  jmp ib_class_prefix_binders__par⸩

def b3 : Program := ⸨prog|
ib_class_prefix_binders__pard:
  xorl %ebp, %ebp
  xorl %r13d, %r13d⸩

def b4 : Program := ⸨prog|
ib_class_prefix_binders__loop:
  movq 32(%rbx), %rax
  movl 0(%rax), %ecx
  cmpq %rcx, %rbp
  je ib_class_prefix_binders__some
  imulq $24, %rbp, %r9
  addq 8(%rax), %r9
  movl 0(%rbx), %edx
  addq %rbp, %rdx
  cmpl $0, 0(%r9)
  jne ib_class_prefix_binders__minor
  movq %rbx, %rdi
  movq %r13, %rsi
  callq ib_gen_motive_ty
  addq $1, %r13
  jmp ib_class_prefix_binders__ty⸩

def b5 : Program := ⸨prog|
ib_class_prefix_binders__minor:
  movl 12(%r9), %esi
  movl 4(%rbx), %eax
  cmpq %rax, %rsi
  jae ib_class_prefix_binders__none
  movq 40(%rbx), %rax
  movq 0(%rax,%rsi,8), %rax
  movq 0(%rax), %r10
  leaq 8(%rax), %r8
  movl 8(%r9), %r11d
  xorl %ecx, %ecx⸩

def b6 : Program := ⸨prog|
ib_class_prefix_binders__find:
  cmpq %r10, %rcx
  je ib_class_prefix_binders__none
  cmpl %r11d, 0(%r8)
  je ib_class_prefix_binders__found
  addq $24, %r8
  addq $1, %rcx
  jmp ib_class_prefix_binders__find⸩

def b7 : Program := ⸨prog|
ib_class_prefix_binders__found:
  movq %rdx, %rcx
  movq %r8, %rdx
  movq %rbx, %rdi
  callq ib_class_minor_ty⸩

def b8 : Program := ⸨prog|
ib_class_prefix_binders__ty:
  testl %eax, %eax
  je ib_class_prefix_binders__none
  movl 0(%rbx), %ecx
  addq %rbp, %rcx
  movl %eax, 0(%r12,%rcx,4)
  addq $1, %rbp
  jmp ib_class_prefix_binders__loop⸩

def b9 : Program := ⸨prog|
ib_class_prefix_binders__some:
  movl $1, %eax
  movq %r12, %rdx
  jmp ib_class_prefix_binders__ret⸩

def b10 : Program := ⸨prog|
ib_class_prefix_binders__none:
  xorl %eax, %eax
  xorl %edx, %edx⸩

def b11 : Program := ⸨prog|
ib_class_prefix_binders__ret:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11

theorem code_eq_text : code = ConLecheX86.Text.F11Gen1.fn.ib_class_prefix_binders := by rfl

end ConLecheX86.Prove.F11.G4.P6.PrefixBinders

namespace ConLecheX86.Prove.F11.G4.P6

open ConLecheX86.Prove.F11

/-- The handles of a generated constructor are of the store: its name, its declared and walked types. -/
structure CctLive (st : Store) (x : ClassCtor) : Prop where
  name : (st.decodeN x.cv.name).isSome
  tyD : LiveE st x.tyD
  tyN : LiveE st x.tyN

/-- Every generated constructor of a G is `CctLive`. -/
def CtorsLive (st : Store) (g : ClassGen) : Prop := ∀ xs ∈ g.ctors, ∀ x ∈ xs, CctLive st x

theorem CctLive.ext {st st' : Store} {x : ClassCtor} (hx : st.Ext st') (h : CctLive st x) : CctLive st' x := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 h.1
  exact ⟨by rw [ConLecheX86.Link.decodeN_ext hx hn]; rfl, h.2.ext hx, h.3.ext hx⟩

theorem CtorsLive.ext {st st' : Store} {g : ClassGen} (hx : st.Ext st') (h : CtorsLive st g) : CtorsLive st' g :=
  fun xs hxs x hxm => (h xs hxs x hxm).ext hx

/-! ## `ib_class_minor_ty` -/

/-- The ghost arguments of `ib_class_minor_ty`: G (address, model, read-only ghost), the class `c`, the CCT
(address, model), the depth `d`. -/
structure MtA where
  G : BitVec 64
  g : ClassGen
  q : GGhost
  c : Nat
  X : BitVec 64
  x : ClassCtor
  d : Nat

variable [XHost]

def mtSig (nd : Nat) : ISig MtA (Option Handle) where
  regs σ a t := t.regs.rdi.toBitVec = a.G ∧ t.regs.rsi.toBitVec.toNat = a.c ∧ t.regs.rdx.toBitVec = a.X ∧
    t.regs.rcx.toBitVec.toNat = a.d ∧ a.d + 2 * a.x.nF < 2 ^ 32 ∧ P2.GLive σ.store a.g ∧ CctLive σ.store a.x
  res := resOH
  xcells a := GRO a.G a.g a.q ∗ CctRO a.X a.x
  need := 144 + nd

variable (T : TierI)

/-- **The contract of `ib_class_minor_ty`**: M4b's `ClassGen.minorTy g c x d` at the tier's context. -/
def mtC (nd : Nat) : Contract (IArgs T MtA) :=
  ibC T (mtSig nd) (fun a _ => @ClassGen.minorTy RState T.I a.g a.c a.x a.d)

/-! ## `ib_class_prefix_binders` -/

/-- The ghost arguments of `ib_class_prefix_binders`: G (address, model, read-only ghost). -/
structure PbA where
  G : BitVec 64
  g : ClassGen
  q : GGhost

/-- The answer `rax = 1 | 0` (some / none); on `some hs` every prefix handle is a live expression at the end store. -/
def pbRes (v : Option (List Handle)) (σ' : RState) (s : MachineData) : Prop :=
  match v with
  | none => s.regs.rax.toBitVec.toNat = 0 ∧ s.regs.rdx.toBitVec.toNat = 0
  | some hs => s.regs.rax.toBitVec.toNat = 1 ∧ ∀ h ∈ hs, LiveE σ'.store h

/-- The room it hands out: on `some hs`, `rdx` = the room's old top `rt`, the list `hs` (u32 cells) there, the
rest of the bytes up to `rt'` the callees' and the padding; on `none`, the bytes. -/
def pbOut (_ : PbA) (v : Option (List Handle)) (s : MachineData) (rt rt' : BitVec 64) : SepProp :=
  match v with
  | none => memRegion rt (rt'.toNat - rt.toNat)
  | some hs => ⌜s.regs.rdx.toBitVec = rt ∧ rt.toNat + 4 * hs.length ≤ rt'.toNat ∧ ∀ h ∈ hs, h < 2 ^ 32⌝ ∗
      X86WP.Heap.pointsToWords32 rt (hs.map (BitVec.ofNat 32)) ∗
      memRegion (rt + BitVec.ofNat 64 (4 * hs.length)) (rt'.toNat - (rt.toNat + 4 * hs.length))

def PbSz (g : ClassGen) : Prop :=
  ∀ c j, g.nP + g.slots.length + 2 * ((g.ctors.getD c []).getD j default).nF < 2 ^ 32

/-- `ib_class_prefix_binders(rdi G)`: G lent read-only, its handles of the store, and the size fact its
`ib_class_minor_ty` call needs (`PbSz`); `need`: its frame (4 pushes, 8), the calls' return slot (8) and the
callees' `nd`. -/
def pbSig (nd : Nat) : ISig PbA (Option (List Handle)) where
  regs σ a t := t.regs.rdi.toBitVec = a.G ∧ P2.GLive σ.store a.g ∧ CtorsLive σ.store a.g ∧ PbSz a.g
  res := pbRes
  xcells a := GRO a.G a.g a.q
  out := pbOut
  need := 48 + nd

/-- **The contract of `ib_class_prefix_binders`**: M4b's `ClassGen.prefixBinders g` at the tier's context. -/
def pbC (nd : Nat) : Contract (IArgs T PbA) :=
  ibC T (pbSig nd) (fun a _ => @ClassGen.prefixBinders RState T.I a.g)

end ConLecheX86.Prove.F11.G4.P6
