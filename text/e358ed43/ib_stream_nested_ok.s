# @function ib_stream_nested_ok

.text
.globl ib_stream_nested_ok
.type ib_stream_nested_ok, @function
ib_stream_nested_ok:
    cmpl $4294967295, 16(%rsi)
    jne ib_stream_nested_ok__plain
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq %rdi, %rbx
    movq %rsi, %rdi
    movl 12(%rbx), %esi
    callq ib_aux_rule_fire
    movq %rax, %r12
    movl 8(%rbx), %edi
    movl 4(%rbx), %esi
    callq ib_strip_pis_body
    testl %eax, %eax
    je ib_stream_nested_ok__false
    cmpb $7, (%r15,%rax,4)
    jne ib_stream_nested_ok__false
    movl 4(%r15,%rax,4), %r13d
    movq %r13, %rdi
    callq spine_len
    movq %rax, %rbp
    cmpb $4, (%r15,%rdx,4)
    jne ib_stream_nested_ok__false
    movl 12(%r15,%rdx,4), %eax
    leaq (%r15,%rax,4), %rsi
    movq 8(%rsi), %rcx
    movl 4(%r12), %eax
    cmpq %rax, %rcx
    jne ib_stream_nested_ok__false
    leaq 8(%r12), %rdi
    addq $16, %rsi
    testq %rcx, %rcx
    je ib_stream_nested_ok__levok
ib_stream_nested_ok__lev:
    movl (%rsi), %eax
    cmpl (%rdi), %eax
    jne ib_stream_nested_ok__false
    addq $4, %rsi
    addq $4, %rdi
    decq %rcx
    jne ib_stream_nested_ok__lev
ib_stream_nested_ok__levok:
    movl 4(%r12), %eax
    incq %rax
    andq $-2, %rax
    leaq 8(%r12,%rax,4), %r12
    movl 8(%rbx), %eax
    movl 12(%rbx), %ecx
    subq %rcx, %rax
    jae ib_stream_nested_ok__nset
    xorl %eax, %eax
ib_stream_nested_ok__nset:
    movq %rax, %rbx
    movl (%r12), %edx
    addq $4, %r12
    leaq (%rdx,%rbx), %rcx
    leaq 47(,%rcx,4), %rcx
    andq $-16, %rcx
ib_stream_nested_ok__room:
    movq %rsp, %rax
    subq 56(%r14), %rax
    jb cl_exhausted
    cmpq %rcx, %rax
    jb cl_exhausted
    subq %rcx, %rsp
    movq %rcx, 0(%rsp)
    movq %r13, 8(%rsp)
    movq %rdx, 16(%rsp)
    leaq 32(%rsp), %r13
    testq %rdx, %rdx
    je ib_stream_nested_ok__pinsdone
ib_stream_nested_ok__pin:
    movl (%r12), %edi
    movq %rbx, %rsi
    xorl %edx, %edx
    callq lift_loose
    movl %eax, (%r13)
    addq $4, %r13
    addq $4, %r12
    decq 16(%rsp)
    jne ib_stream_nested_ok__pin
ib_stream_nested_ok__pinsdone:
    movq %rbx, %r12
    testq %r12, %r12
    je ib_stream_nested_ok__bvdone
ib_stream_nested_ok__bv:
    decq %r12
    movq %r12, %rdi
    callq st_mk_bvar
    movl %eax, (%r13)
    addq $4, %r13
    testq %r12, %r12
    jne ib_stream_nested_ok__bv
ib_stream_nested_ok__bvdone:
    xorl %eax, %eax
    leaq 32(%rsp), %rdx
    movq %r13, %rcx
    subq %rdx, %rcx
    shrq $2, %rcx
    cmpq %rbp, %rcx
    jne ib_stream_nested_ok__release
    movq 8(%rsp), %rsi
    testq %rcx, %rcx
    je ib_stream_nested_ok__cmpok
ib_stream_nested_ok__cmp:
    subq $4, %r13
    movl (%r13), %edx
    cmpl 8(%r15,%rsi,4), %edx
    jne ib_stream_nested_ok__release
    movl 4(%r15,%rsi,4), %esi
    decq %rcx
    jne ib_stream_nested_ok__cmp
ib_stream_nested_ok__cmpok:
    movl $1, %eax
ib_stream_nested_ok__release:
    addq 0(%rsp), %rsp
    jmp ib_stream_nested_ok__ret
ib_stream_nested_ok__false:
    xorl %eax, %eax
ib_stream_nested_ok__ret:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
ib_stream_nested_ok__plain:
    movl $1, %eax
    retq
.size ib_stream_nested_ok, .-ib_stream_nested_ok
