# @function lazy_delta_step
.text
.globl lazy_delta_step
.type lazy_delta_step, @function
lazy_delta_step:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $72, %rsp
    movq %rdi, %rbx
    movq %rsi, %rbp
    movq %rdx, %r12
    movq %rdi, %rax
    cmpb $5, 0(%r15,%rax,4)
    jne lazy_delta_step__ha_done
lazy_delta_step__ha:
    movl 4(%r15,%rax,4), %eax
    cmpb $5, 0(%r15,%rax,4)
    je lazy_delta_step__ha
lazy_delta_step__ha_done:
    movq %rax, 0(%rsp)
    movq $0, 16(%rsp)
    cmpb $4, 0(%r15,%rax,4)
    jne lazy_delta_step__hb_start
    movl 8(%r15,%rax,4), %edi
    movl 16(%r15,%rdi,4), %ecx
    testl %ecx, %ecx
    je lazy_delta_step__ef_a0
    movq 1248(%r14), %rdx
    movzwl (%rdx,%rcx,8), %esi
    cmpb $2, %sil
    jne lazy_delta_step__hb_start
    movl %esi, 24(%rsp)
    movq %rcx, 32(%rsp)
    movl 12(%rdx,%rcx,8), %ecx
    movl (%rdx,%rcx,8), %ecx
    movl 12(%r15,%rax,4), %esi
    cmpq 8(%r15,%rsi,4), %rcx
    jne lazy_delta_step__hb_start
    movq $1, 16(%rsp)
lazy_delta_step__hb_start:
    movq %rbp, %rax
    cmpb $5, 0(%r15,%rax,4)
    jne lazy_delta_step__hb_done
lazy_delta_step__hb:
    movl 4(%r15,%rax,4), %eax
    cmpb $5, 0(%r15,%rax,4)
    je lazy_delta_step__hb
lazy_delta_step__hb_done:
    movq %rax, 8(%rsp)
    movq $0, 40(%rsp)
    cmpb $4, 0(%r15,%rax,4)
    jne lazy_delta_step__dispatch
    movl 8(%r15,%rax,4), %edi
    movl 16(%r15,%rdi,4), %ecx
    testl %ecx, %ecx
    je lazy_delta_step__ef_b0
    movq 1248(%r14), %rdx
    movzwl (%rdx,%rcx,8), %esi
    cmpb $2, %sil
    jne lazy_delta_step__dispatch
    movl %esi, 48(%rsp)
    movq %rcx, 56(%rsp)
    movl 12(%rdx,%rcx,8), %ecx
    movl (%rdx,%rcx,8), %ecx
    movl 12(%r15,%rax,4), %esi
    cmpq 8(%r15,%rsi,4), %rcx
    jne lazy_delta_step__dispatch
    movq $1, 40(%rsp)
lazy_delta_step__dispatch:
    cmpq $0, 16(%rsp)
    jne lazy_delta_step__a_unf
    cmpq $0, 40(%rsp)
    je lazy_delta_step__unknown
    movq %rbx, %rdi
    movq %rbp, %rsi
    callq str_of_list_expand
    testl %eax, %eax
    je lazy_delta_step__dproj
    movq %rax, %rbx
    jmp lazy_delta_step__quick
lazy_delta_step__dproj:
    movq 0(%rsp), %rax
    cmpb $11, 0(%r15,%rax,4)
    jne lazy_delta_step__unfold_b
    movq %rbx, %rdi
    xorl %esi, %esi
    movq %r12, %rdx
    callq whnf_core
    cmpl %eax, %ebx
    je lazy_delta_step__unfold_b
    movq %rax, %rbx
    jmp lazy_delta_step__quick
lazy_delta_step__a_unf:
    cmpq $0, 40(%rsp)
    jne lazy_delta_step__both
    movq %rbp, %rdi
    movq %rbx, %rsi
    callq str_of_list_expand
    testl %eax, %eax
    je lazy_delta_step__aproj
    movq %rax, %rbp
    jmp lazy_delta_step__quick
lazy_delta_step__aproj:
    movq 8(%rsp), %rax
    cmpb $11, 0(%r15,%rax,4)
    jne lazy_delta_step__unfold_a
    movq %rbp, %rdi
    xorl %esi, %esi
    movq %r12, %rdx
    callq whnf_core
    cmpl %eax, %ebp
    je lazy_delta_step__unfold_a
    movq %rax, %rbp
    jmp lazy_delta_step__quick
lazy_delta_step__both:
    movl 48(%rsp), %eax
    movl 24(%rsp), %ecx
    cmpl %ecx, %eax
    jne lazy_delta_step__hdiff
    cmpb $2, 49(%rsp)
    jne lazy_delta_step__same
    movq 1248(%r14), %rdx
    movq 56(%rsp), %rax
    movq 24(%rdx,%rax,8), %rax
    movq 32(%rsp), %rcx
    movq 24(%rdx,%rcx,8), %rcx
    cmpq %rcx, %rax
    jb lazy_delta_step__unfold_a
    ja lazy_delta_step__unfold_b
    cmpb $5, 0(%r15,%rbx,4)
    jne lazy_delta_step__same
    cmpb $5, 0(%r15,%rbp,4)
    jne lazy_delta_step__same
    movq 0(%rsp), %rax
    movl 8(%r15,%rax,4), %eax
    movq 8(%rsp), %rcx
    cmpl 8(%r15,%rcx,4), %eax
    jne lazy_delta_step__same
    movq %rbx, %rdi
    movq %rbp, %rsi
    movq %r12, %rdx
    callq defeq_spine
    testl %eax, %eax
    jne lazy_delta_step__eq
lazy_delta_step__same:
    movq %rbx, %rdi
    movq %r12, %rdx
    movq $-1, %r10
    callq unfold_whnf_c
    testq %rax, %rax
    je lazy_delta_step__unknown
    movq %rax, %rbx
    movq %rbp, %rdi
    movq %r12, %rdx
    movq $-1, %r10
    callq unfold_whnf_c
    testq %rax, %rax
    je lazy_delta_step__unknown
    movq %rax, %rbp
    jmp lazy_delta_step__quick
lazy_delta_step__unfold_a:
    movq %rbx, %rdi
    movq %r12, %rdx
    movq $-1, %r10
    callq unfold_whnf_c
    testq %rax, %rax
    je lazy_delta_step__unknown
    movq %rax, %rbx
    jmp lazy_delta_step__quick
lazy_delta_step__unfold_b:
    movq %rbp, %rdi
    movq %r12, %rdx
    movq $-1, %r10
    callq unfold_whnf_c
    testq %rax, %rax
    je lazy_delta_step__unknown
    movq %rax, %rbp
lazy_delta_step__quick:
    cmpb $5, 0(%r15,%rbx,4)
    jne lazy_delta_step__qc
    cmpb $5, 0(%r15,%rbp,4)
    jne lazy_delta_step__qc
    cmpl %ebp, %ebx
    jne lazy_delta_step__qn
lazy_delta_step__qc:
    movq %rbx, %rdi
    movq %rbp, %rsi
    movq %r12, %rdx
    callq quick_defeq
    cmpl $1, %eax
    je lazy_delta_step__eq
    testl %eax, %eax
    je lazy_delta_step__diff
lazy_delta_step__qn:
    movq %rbp, %rdx
    shlq $32, %rdx
    orq %rbx, %rdx
    xorl %eax, %eax
    jmp lazy_delta_step__out
lazy_delta_step__eq:
    movl $1, %eax
    jmp lazy_delta_step__out
lazy_delta_step__diff:
    movl $2, %eax
    jmp lazy_delta_step__out
lazy_delta_step__unknown:
    movl $3, %eax
lazy_delta_step__out:
    addq $72, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
lazy_delta_step__ef_a0:
    callq env_find
    testq %rax, %rax
    je lazy_delta_step__hb_start
    movzwl (%rax), %esi
    cmpb $2, %sil
    jne lazy_delta_step__hb_start
    movl %esi, 24(%rsp)
    movq %rax, %rcx
    subq 1248(%r14), %rcx
    sarq $3, %rcx
    movq %rcx, 32(%rsp)
    movl 12(%rax), %ecx
    movl (%rdx,%rcx,8), %ecx
    movq (%rsp), %rsi
    movl 12(%r15,%rsi,4), %esi
    cmpq 8(%r15,%rsi,4), %rcx
    jne lazy_delta_step__hb_start
    movq $1, 16(%rsp)
    jmp lazy_delta_step__hb_start
lazy_delta_step__ef_b0:
    callq env_find
    testq %rax, %rax
    je lazy_delta_step__dispatch
    movzwl (%rax), %esi
    cmpb $2, %sil
    jne lazy_delta_step__dispatch
    movl %esi, 48(%rsp)
    movq %rax, %rcx
    subq 1248(%r14), %rcx
    sarq $3, %rcx
    movq %rcx, 56(%rsp)
    movl 12(%rax), %ecx
    movl (%rdx,%rcx,8), %ecx
    movq 8(%rsp), %rsi
    movl 12(%r15,%rsi,4), %esi
    cmpq 8(%r15,%rsi,4), %rcx
    jne lazy_delta_step__dispatch
    movq $1, 40(%rsp)
    jmp lazy_delta_step__dispatch
lazy_delta_step__hdiff:
    cmpb $1, 49(%rsp)
    je lazy_delta_step__unfold_b
    cmpb $1, 25(%rsp)
    je lazy_delta_step__unfold_a
    cmpb $2, 49(%rsp)
    je lazy_delta_step__unfold_b
    cmpb $2, 25(%rsp)
    je lazy_delta_step__unfold_a
    jmp lazy_delta_step__same
.size lazy_delta_step, .-lazy_delta_step
