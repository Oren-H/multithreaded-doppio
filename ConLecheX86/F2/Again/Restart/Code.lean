import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Again.Restart

def r0 : Program := ⸨prog|
cap_restart:
  subq $8, %rsp
  xorl %ecx, %ecx⸩

def r1 : Program := ⸨prog|
cap_restart__w:
  movq 57737216(%r14,%rcx), %rax
  movq %rax, (%r14,%rcx)
  addq $8, %rcx
  cmpq $4096, %rcx
  jne cap_restart__w⸩

def z1 : Program := ⸨prog|
  leaq 2490368(%r14), %rdi
  movl $147456, %esi
  callq cap_zero_seen⸩

def z2 : Program := ⸨prog|
  leaq 2785280(%r14), %rdi
  movl $65536, %esi
  callq cap_zero_seen⸩

def z3 : Program := ⸨prog|
  leaq 2850816(%r14), %rdi
  movl $262144, %esi
  callq cap_zero_seen⸩

def z4 : Program := ⸨prog|
  leaq 3145728(%r14), %rdi
  movl $262144, %esi
  callq cap_zero_seen⸩

def z5 : Program := ⸨prog|
  leaq 4194304(%r14), %rdi
  movl $16777216, %esi
  callq cap_zero_seen⸩

def z6 : Program := ⸨prog|
  leaq 20971520(%r14), %rdi
  movl $16777216, %esi
  callq cap_zero_seen⸩

def z7 : Program := ⸨prog|
  leaq 37748736(%r14), %rdi
  movl $16777216, %esi
  callq cap_zero_seen⸩

def z8 : Program := ⸨prog|
  leaq 54525952(%r14), %rdi
  movl $1572864, %esi
  callq cap_zero_seen⸩

def z9 : Program := ⸨prog|
  leaq 56623104(%r14), %rdi
  movl $1081344, %esi
  callq cap_zero_again⸩

def z10 : Program := ⸨prog|
  leaq 67108864(%r14), %rdi
  movl $201326592, %esi
  callq cap_zero_seen⸩

def z11 : Program := ⸨prog|
  leaq 268435456(%r14), %rdi
  movl $8388608, %esi
  callq cap_zero_seen⸩

def z12 : Program := ⸨prog|
  leaq 276824064(%r14), %rdi
  movl $58720256, %esi
  callq cap_zero_seen⸩

def z13 : Program := ⸨prog|
  leaq 520093696(%r14), %rdi
  movl $16777216, %esi
  callq cap_zero_seen⸩

def z14 : Program := ⸨prog|
  leaq 536870912(%r14), %rdi
  movl $16777216, %esi
  callq cap_zero_seen⸩

def z15 : Program := ⸨prog|
  leaq 553648128(%r14), %rdi
  movl $16777216, %esi
  callq cap_zero_seen⸩

def z16 : Program := ⸨prog|
  movq 920(%r14), %rdi
  movq 640(%r14), %rsi
  shrq $4, %rsi
  addq $1, %rsi
  shlq $4, %rsi
  callq cap_zero_seen⸩

def z17 : Program := ⸨prog|
  leaq 587202560(%r14), %rdi
  movl $16777216, %esi
  callq cap_zero_seen⸩

def z18 : Program := ⸨prog|
  leaq 922746880(%r14), %rdi
  movl $134217728, %esi
  callq cap_zero_seen⸩

def z19 : Program := ⸨prog|
  leaq 1056964608(%r14), %rdi
  movl $16777216, %esi
  callq cap_zero_seen⸩

def z20 : Program := ⸨prog|
  movabsq $2751463424, %rdi
  addq %r14, %rdi
  movl $134217728, %esi
  callq cap_zero_seen⸩

def z21 : Program := ⸨prog|
  movabsq $2885681152, %rdi
  addq %r14, %rdi
  movl $268435456, %esi
  callq cap_zero_seen⸩

def z22 : Program := ⸨prog|
  movabsq $3154116608, %rdi
  addq %r14, %rdi
  movl $67108864, %esi
  callq cap_zero_seen⸩

def z23 : Program := ⸨prog|
  movabsq $7516192768, %rdi
  addq %r14, %rdi
  movl $33554432, %esi
  callq cap_zero_seen⸩

def z24 : Program := ⸨prog|
  movabsq $7549747200, %rdi
  addq %r14, %rdi
  movl $16777216, %esi
  callq cap_zero_seen⸩

def z25 : Program := ⸨prog|
  movabsq $7583301632, %rdi
  addq %r14, %rdi
  movl $268435456, %esi
  callq cap_zero_seen⸩

def z26 : Program := ⸨prog|
  leaq 58265664(%r14), %rdi
  movl $64, %esi
  callq cap_zero_seen⸩

def z27 : Program := ⸨prog|
  movabsq $8589934592, %rdi
  addq %r14, %rdi
  movl $536870912, %esi
  callq cap_zero_seen⸩

def z28 : Program := ⸨prog|
  movabsq $9126805504, %rdi
  addq %r14, %rdi
  movl $67108864, %esi
  callq cap_zero_seen⸩

def z29 : Program := ⸨prog|
  movabsq $9193914368, %rdi
  addq %r14, %rdi
  movl $536870912, %esi
  callq cap_zero_seen⸩

def z30 : Program := ⸨prog|
  movabsq $9730785280, %rdi
  addq %r14, %rdi
  movl $268435456, %esi
  callq cap_zero_seen⸩

def z31 : Program := ⸨prog|
  movabsq $9999220736, %rdi
  addq %r14, %rdi
  movl $268435456, %esi
  callq cap_zero_seen⸩

def r2 : Program := ⸨prog|
  movq 2144(%r14), %r15
  movq 72(%r14), %rax
  movq %rax, 2104(%r14)
  movq %rax, 2048(%r14)
  callq cap_unresolve
  callq cap_rehash
  movq 57739320(%r14), %rax
  movq %rax, 2104(%r14)
  movq 57739264(%r14), %rax
  movq %rax, 2048(%r14)
  addq $8, %rsp
  retq⸩

def zA : Program := z1 ++ z2 ++ z3 ++ z4 ++ z5 ++ z6 ++ z7 ++ z8

def zB : Program := z9 ++ z10 ++ z11 ++ z12 ++ z13 ++ z14 ++ z15

def zC : Program := z16

def zD : Program := z17 ++ z18 ++ z19 ++ z20 ++ z21 ++ z22 ++ z23

def zE : Program := z24 ++ z25 ++ z26 ++ z27 ++ z28 ++ z29 ++ z30 ++ z31

def zF : Program := r2

/-- The routine. -/
def codeRestart : Program := r0 ++ r1 ++ zA ++ zB ++ zC ++ zD ++ zE ++ zF

end ConLecheX86.F2.Again.Restart
