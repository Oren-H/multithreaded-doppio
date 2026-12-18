# @function struct_unit_cert

.text
.globl struct_unit_cert
.type struct_unit_cert, @function
struct_unit_cert:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    movl %edi, %ebx
    movl %esi, %ebp
    movq %rdx, %r12
    movl %ebx, %edi
    movl $1, %esi
    movq %r12, %rdx
    callq infer
    movl %eax, %edi
    movq %r12, %rsi
    callq whnf
    movzbl 0(%r15,%rax,4), %ecx
    cmpl $7, %ecx
    jne struct_unit_cert__ul
    movl %ebx, %edx
struct_unit_cert__hda:
    movzbl 0(%r15,%rdx,4), %ecx
    cmpl $5, %ecx
    jne struct_unit_cert__hda_end
    movl 4(%r15,%rdx,4), %edx
    jmp struct_unit_cert__hda
struct_unit_cert__hda_end:
    cmpl $6, %ecx
    je struct_unit_cert__false
    cmpl $8, %ecx
    je struct_unit_cert__false
    cmpl $1, %ecx
    je struct_unit_cert__false
struct_unit_cert__ul:
    movl %eax, %ebx
    movl %eax, %edi
    movq %r12, %rsi
    callq unit_like_loop
    testl %eax, %eax
    je struct_unit_cert__false
    movl %ebp, %edi
    movl $1, %esi
    movq %r12, %rdx
    callq infer
    movl %eax, %edi
    movq %r12, %rsi
    callq whnf
    movzbl 0(%r15,%rax,4), %ecx
    cmpl $7, %ecx
    jne struct_unit_cert__eq
    movl %ebp, %edx
struct_unit_cert__hdb:
    movzbl 0(%r15,%rdx,4), %ecx
    cmpl $5, %ecx
    jne struct_unit_cert__hdb_end
    movl 4(%r15,%rdx,4), %edx
    jmp struct_unit_cert__hdb
struct_unit_cert__hdb_end:
    cmpl $6, %ecx
    je struct_unit_cert__false
    cmpl $8, %ecx
    je struct_unit_cert__false
    cmpl $1, %ecx
    je struct_unit_cert__false
struct_unit_cert__eq:
    movl %ebx, %edi
    movl %eax, %esi
    movq %r12, %rdx
    callq defeq
    jmp struct_unit_cert__out
struct_unit_cert__false:
    xorl %eax, %eax
struct_unit_cert__out:
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size struct_unit_cert, .-struct_unit_cert
