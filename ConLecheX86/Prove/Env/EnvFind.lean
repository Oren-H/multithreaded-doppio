import ConLecheX86.Prove.Env.FindLemmas
import ConLecheX86.Prove.Env.Contracts
import AsmRead
import X86WP.Heap.Store
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.Env.EnvFind

open ConLecheX86.Prove.Env

def b1 : Program := ⸨prog|
env_find__word0:
  xorl %edx, %edx
  cmpq $0, 536(%r14)
  jne env_find__ovl
  retq⸩

def b2 : Program := ⸨prog|
env_find__ovl:
  movq 1448(%r14), %rsi
  movl %edi, %ecx
  andl $2097151, %ecx⸩

def b3 : Program := ⸨prog|
env_find__probe:
  movq (%rsi,%rcx,8), %r8
  testq %r8, %r8
  je env_find__none
  cmpl %edi, %r8d
  je env_find__hit
  addl $1, %ecx
  andl $2097151, %ecx
  subq $1, 64(%r14)
  jb cl_exhausted
  jmp env_find__probe⸩

def b4 : Program := ⸨prog|
env_find__hit:
  shrq $32, %r8
  movq 1392(%r14), %rdx
  leaq (%rdx,%r8,8), %rax
  retq⸩

def b5 : Program := ⸨prog|
env_find__none:
  retq⸩

inductive Cut | entry | probe (d f : Nat)

variable [XHost]

omit [XHost] in
theorem any_frame {Q R : SepProp} : (Q ∗ R) ⊢ anyHeap ∗ R :=
  SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

end ConLecheX86.Prove.Env.EnvFind
