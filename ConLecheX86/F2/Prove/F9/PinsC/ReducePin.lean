import ConLecheX86.F2.Prove.F9.PinsC.ReducePinModel
import ConLecheX86.F2.Prove.F9.PinsC.ReducePinIface
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.Prove.F9.ArmsBase
import ConLecheX86.F2.Prove.F9.ArmsRead
import ConLecheX86.Prove.Store.MkApp
import ConLecheX86Text.F2
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import X86WP.Heap.Words
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F7.MajorIsProof
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc RecAt LpsAt CVAt)

namespace ConLecheX86.F2.Prove.F9.PinsC.ReducePin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.ReducePin

/-! ## The code -/

def b0 : Program := ⸨prog|
reduce_pin:
  pushq %rbx
  pushq %r12
  pushq %r13
  movl %edi, %ebx
  shlq $5, %rbx
  addq 1080(%r14), %rbx
  movl 20(%rbx), %r13d
  xorl %r12d, %r12d
  movl 8(%rbx), %edi
  cmpl 8420(%r14), %edi
  jne reduce_pin__op_bool
  movl $1, %r12d
  leaq 13824(%r14), %rcx
  jmp reduce_pin__stored⸩

def b1 : Program := ⸨prog|
reduce_pin__op_bool:
  leaq 13952(%r14), %rcx⸩

def b2 : Program := ⸨prog|
reduce_pin__stored:
  movl 12(%rbx), %esi
  shlq $3, %rsi
  addq 1112(%r14), %rsi
  movl 16(%rbx), %edx
  callq pin_matches
  testl %eax, %eax
  je cl_decline
  testl %r12d, %r12d
  je reduce_pin__elem_bool
  movl 8204(%r14), %edi
  jmp reduce_pin__elem_find⸩

def b3 : Program := ⸨prog|
reduce_pin__elem_bool:
  movl 8360(%r14), %edi⸩

def b4 : Program := ⸨prog|
reduce_pin__elem_find:
  callq env_find
  testq %rax, %rax
  je cl_decline
  movzbl 0(%rax), %ecx
  cmpl $4, %ecx
  jne cl_decline
  movl 12(%rax), %esi
  shlq $3, %rsi
  addq %rdx, %rsi
  movl 8(%rax), %edi
  movl 16(%rax), %edx
  testl %r12d, %r12d
  je reduce_pin__elem_pin_bool
  leaq 9088(%r14), %rcx
  jmp reduce_pin__elem_match⸩

def b5 : Program := ⸨prog|
reduce_pin__elem_pin_bool:
  leaq 13696(%r14), %rcx⸩

def b6 : Program := ⸨prog|
reduce_pin__elem_match:
  callq pin_matches
  testl %eax, %eax
  je cl_decline
  testl %r12d, %r12d
  je reduce_pin__guard_bool
  movl 8544(%r14), %edi
  jmp reduce_pin__guard⸩

def b7 : Program := ⸨prog|
reduce_pin__guard_bool:
  movl 8548(%r14), %edi⸩

def b8 : Program := ⸨prog|
reduce_pin__guard:
  callq pin_term_guard
  testl %eax, %eax
  je cl_decline
  movl %r13d, %edi
  testl %r12d, %r12d
  je reduce_pin__val_bool
  movl 8544(%r14), %esi
  jmp reduce_pin__val⸩

def b9 : Program := ⸨prog|
reduce_pin__val_bool:
  movl 8548(%r14), %esi⸩

def b10 : Program := ⸨prog|
reduce_pin__val:
  xorl %edx, %edx
  callq defeq
  testl %eax, %eax
  je cl_decline
  movl %r13d, %edi
  testl %r12d, %r12d
  je reduce_pin__app_bool
  movl 8560(%r14), %esi
  jmp reduce_pin__app⸩

def b11 : Program := ⸨prog|
reduce_pin__app_bool:
  movl 8564(%r14), %esi⸩

def b12 : Program := ⸨prog|
reduce_pin__app:
  callq st_mk_app
  movq %rax, %rdi
  testl %r12d, %r12d
  je reduce_pin__id_bool
  movl 8560(%r14), %esi
  jmp reduce_pin__id⸩

def b13 : Program := ⸨prog|
reduce_pin__id_bool:
  movl 8564(%r14), %esi⸩

def b14 : Program := ⸨prog|
reduce_pin__id:
  movl $1, %edx
  callq defeq
  testl %eax, %eax
  je cl_exhausted
  popq %r13
  popq %r12
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14

/-- The blocks above are the reader's reading of the pinned text. -/
theorem code_eq_text2 : code = ConLecheX86.Text.F2.fn.reduce_pin := by rfl

/-! ## Lemmas of the proof -/

/-! ## The u32 views of the lists `pin_matches` reads -/

local infix:70 " ↦w32 " => X86WP.Heap.pointsToWords32

/-! ## Picking two factors out of `DataP` (no `ac_rfl`: the kernel checks it cheaply) -/

end ConLecheX86.F2.Prove.F9.PinsC.ReducePin
