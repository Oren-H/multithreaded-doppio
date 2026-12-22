import ConLecheX86.Prove.F1.PsLinesBytes
import ConLecheX86.Prove.F1.PaApp
import ConLecheX86.Prove.F1.PaLam
import ConLecheX86.Prove.F1.PaPi
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import AsmRead

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.Prove.F1.PsLines

variable {V : Tables} {W : RestView}

/-! ## The code -/

def b1 : Program := ⸨prog|
ps_lines__gen:
  movq %rbx, %rdi
  xorl %esi, %esi
  callq pg_line
  movq %rdx, %rbx⸩

def b2 : Program := ⸨prog|
ps_lines__next:
  cmpq %rbp, %rbx
  je ps_lines__done
  movq (%rbx), %rax
  movabsq $8879447481631449723, %rcx
  cmpq %rcx, %rax
  je ps_lines__app
  cmpl $1701388923, %eax
  je ps_lines__ie
  movabsq $7812726597704098427, %rcx
  cmpq %rcx, %rax
  je ps_lines__pi
  jmp ps_lines__gen⸩

def b3 : Program := ⸨prog|
ps_lines__done:
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-! ## The cursor view -/

/-- The first bytes of the three fast forms that the loop head tests. -/
def appHead : List UInt8 := kApp0.take 8
def ieHead : List UInt8 := kLam0.take 4
def piHead : List UInt8 := kPi0.take 8

/-- What the `lam` path has read when it reaches `lbody`: `{"ie":I,"lam":{"binderInfo":"BI"`. -/
def lamPre (sI : List UInt8) (bi : BinderInfoRec) : List UInt8 := kLam0 ++ sI ++ kLam1 ++ biText bi ++ [0x22]

/-- What the `forallE` path has read when it reaches `pbody`: `{"forallE":{"binderInfo":"BI"`. -/
def piPre (bi : BinderInfoRec) : List UInt8 := kPi0 ++ biText bi ++ [0x22]

/-! ## The cut table -/

variable [XHost]

end ConLecheX86.Prove.F1.PsLines
