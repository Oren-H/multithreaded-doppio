# @function ib_strip_pis ib_strip_lams ib_strip_pis_body ib_strip_lams_body ib_strip_go ib_pi_result

.text
.globl ib_strip_pis
.type ib_strip_pis, @function
ib_strip_pis:
    movl $7, %edx
    movl $1, %ecx
    jmp ib_strip_go
.size ib_strip_pis, .-ib_strip_pis
.globl ib_strip_lams
.type ib_strip_lams, @function
ib_strip_lams:
    movl $6, %edx
    movl $1, %ecx
    jmp ib_strip_go
.size ib_strip_lams, .-ib_strip_lams
.globl ib_strip_pis_body
.type ib_strip_pis_body, @function
ib_strip_pis_body:
    movl $7, %edx
    xorl %ecx, %ecx
    jmp ib_strip_go
.size ib_strip_pis_body, .-ib_strip_pis_body
.globl ib_strip_lams_body
.type ib_strip_lams_body, @function
ib_strip_lams_body:
    movl $6, %edx
    xorl %ecx, %ecx
    jmp ib_strip_go
.size ib_strip_lams_body, .-ib_strip_lams_body
.globl ib_strip_go
.type ib_strip_go, @function
ib_strip_go:
    movq 944(%r14), %r8
    movq %r8, %r9
ib_strip_go__loop:
    testq %rdi, %rdi
    je ib_strip_go__done
    movzbl 0(%r15,%rsi,4), %eax
    cmpl %edx, %eax
    jne ib_strip_go__none
    testl %ecx, %ecx
    je ib_strip_go__next
    movq 952(%r14), %rax
    subq %r9, %rax
    cmpq $4, %rax
    jb cl_exhausted
    movl 4(%r15,%rsi,4), %eax
    movl %eax, (%r9)
    addq $4, %r9
ib_strip_go__next:
    movl 8(%r15,%rsi,4), %esi
    subq $1, %rdi
    jmp ib_strip_go__loop
ib_strip_go__done:
    testl %ecx, %ecx
    je ib_strip_go__ret
    movq %r9, %rax
    andq $4, %rax
    addq %rax, %r9
    movq %r9, 944(%r14)
ib_strip_go__ret:
    movl %esi, %eax
    movq %r8, %rdx
    retq
ib_strip_go__none:
    xorl %eax, %eax
    retq
.size ib_strip_go, .-ib_strip_go
.globl ib_pi_result
.type ib_pi_result, @function
ib_pi_result:
    movl %edi, %eax
ib_pi_result__loop:
    cmpb $7, 0(%r15,%rax,4)
    jne ib_pi_result__done
    movl 8(%r15,%rax,4), %eax
    jmp ib_pi_result__loop
ib_pi_result__done:
    retq
.size ib_pi_result, .-ib_pi_result
