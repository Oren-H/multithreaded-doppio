# @function ib_struct_proj_bodies

.text
.globl ib_struct_proj_bodies
.type ib_struct_proj_bodies, @function
ib_struct_proj_bodies:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $24, %rsp
    movl %edi, %ebx
    movq %rsi, 0(%rsp)
    movq %rdx, 8(%rsp)
    movq %r8, %r12
    movq %rsi, %rdi
    movl %ecx, %esi
    callq ib_strip_pis_body
    testq %rax, %rax
    je ib_struct_proj_bodies__none
    movl %eax, %r13d
    movq 0(%rsp), %rdi
    addq 8(%rsp), %rdi
    shlq $2, %rdi
    callq ib_alloc
    movq %rax, %rbp
    movq $0, 16(%rsp)
ib_struct_proj_bodies__ps:
    movq 16(%rsp), %rax
    cmpq 0(%rsp), %rax
    je ib_struct_proj_bodies__psdone
    movq 0(%rsp), %rdi
    subq %rax, %rdi
    callq st_mk_bvar
    movq 16(%rsp), %rcx
    movl %eax, (%rbp,%rcx,4)
    incq %rcx
    movq %rcx, 16(%rsp)
    jmp ib_struct_proj_bodies__ps
ib_struct_proj_bodies__psdone:
    movq $0, 16(%rsp)
ib_struct_proj_bodies__f:
    movq 16(%rsp), %rax
    cmpq 8(%rsp), %rax
    je ib_struct_proj_bodies__yes
    cmpb $7, 0(%r15,%r13,4)
    jne ib_struct_proj_bodies__none
    movl 4(%r15,%r13,4), %edi
    movq 0(%rsp), %rdx
    addq %rax, %rdx
    leaq (%rbp,%rdx,4), %rsi
    xorl %ecx, %ecx
    callq inst_lift
    movq 16(%rsp), %rcx
    movl %eax, (%r12,%rcx,4)
    xorl %edi, %edi
    callq st_mk_bvar
    movl %ebx, %edi
    movq 16(%rsp), %rsi
    movl %eax, %edx
    callq st_mk_proj
    movq 16(%rsp), %rcx
    movq 0(%rsp), %rdx
    addq %rcx, %rdx
    movl %eax, (%rbp,%rdx,4)
    movl 8(%r15,%r13,4), %r13d
    incq %rcx
    movq %rcx, 16(%rsp)
    jmp ib_struct_proj_bodies__f
ib_struct_proj_bodies__yes:
    movl $1, %eax
    jmp ib_struct_proj_bodies__out
ib_struct_proj_bodies__none:
    xorl %eax, %eax
ib_struct_proj_bodies__out:
    addq $24, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_struct_proj_bodies, .-ib_struct_proj_bodies
