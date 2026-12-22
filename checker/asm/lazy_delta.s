# @function lazy_delta
.text
.globl lazy_delta
.type lazy_delta, @function
lazy_delta:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    subq $80, %rsp
    movq %rdi, %rbx
    movq %rsi, %rbp
    movq %rdx, %r12
    movq %rcx, 0(%rsp)
    movq %r8, 8(%rsp)
lazy_delta__iter:
    subq $1, 64(%r14)
    jb cl_exhausted
    movzbl 0(%r15,%rbx,4), %eax
    cmpl $5, %eax
    jne lazy_delta__pa
    movl 4(%r15,%rbx,4), %eax
    cmpl 8476(%r14), %eax
    je lazy_delta__off
lazy_delta__pb:
    movzbl 0(%r15,%rbp,4), %eax
    cmpl $5, %eax
    jne lazy_delta__pb2
    movl 4(%r15,%rbp,4), %eax
    cmpl 8476(%r14), %eax
    jne lazy_delta__none
lazy_delta__off:
    movq %rbx, %rdi
    movq %rbp, %rsi
    movq %r12, %rdx
    callq defeq_offset
    cmpl $2, %eax
    jne lazy_delta__out
lazy_delta__none:
    cmpb $0, 1240(%r14)
    jne lazy_delta__fold_a
    movl 0(%r15,%rbx,4), %eax
    orl 0(%r15,%rbp,4), %eax
    testl $256, %eax
    jne lazy_delta__step
lazy_delta__fold_a:
    movq %rbx, %rdi
    movq %r12, %rsi
    callq reduce_nat
    testq %rax, %rax
    je lazy_delta__fold_b
    movq %rax, %rdi
    movq %rbp, %rsi
    movq %r12, %rdx
    callq defeq
    jmp lazy_delta__out
lazy_delta__fold_b:
    movq %rbp, %rdi
    movq %r12, %rsi
    callq reduce_nat
    testq %rax, %rax
    je lazy_delta__step
    movq %rbx, %rdi
    movq %rax, %rsi
    movq %r12, %rdx
    callq defeq
    jmp lazy_delta__out
lazy_delta__step:
    movq 0(%rsp), %rax
    testq %rax, %rax
    jne lazy_delta__s_ha_done
    movq %rbx, %rax
    cmpb $5, 0(%r15,%rax,4)
    jne lazy_delta__s_ha_done
lazy_delta__s_ha:
    movl 4(%r15,%rax,4), %eax
    cmpb $5, 0(%r15,%rax,4)
    je lazy_delta__s_ha
lazy_delta__s_ha_done:
    movq %rax, 0(%rsp)
    cmpb $4, 0(%r15,%rax,4)
    jne lazy_delta__s_hb_start
    movl 8(%r15,%rax,4), %edi
    movl 16(%r15,%rdi,4), %eax
    testl %eax, %eax
    je lazy_delta__ef_a0
    movq 1248(%r14), %rdx
    leaq (%rdx,%rax,8), %rax
lazy_delta__ef_a_k:
    cmpb $2, 0(%rax)
    jne lazy_delta__s_hb_start
    movq 0(%rax), %rcx
    shrq $8, %rcx
    movzbl %cl, %ecx
    cmpl $1, %ecx
    jne lazy_delta__s_ha_reg
    movq $2, 24(%rsp)
    jmp lazy_delta__s_ha_unf
lazy_delta__s_ha_reg:
    movq $0, 24(%rsp)
    cmpl $2, %ecx
    jne lazy_delta__s_ha_unf
    movq $1, 24(%rsp)
    movq 24(%rax), %rcx
    movq %rcx, 32(%rsp)
lazy_delta__s_ha_unf:
    movl 12(%rax), %ecx
    movl (%rdx,%rcx,8), %ecx
    movq 0(%rsp), %rsi
    movl 12(%r15,%rsi,4), %esi
    cmpq 8(%r15,%rsi,4), %rcx
    jne lazy_delta__s_hb_start
lazy_delta__s_hby_start:
    movq 8(%rsp), %rax
    testq %rax, %rax
    jne lazy_delta__s_hby_done
    movq %rbp, %rax
    cmpb $5, 0(%r15,%rax,4)
    jne lazy_delta__s_hby_done
lazy_delta__s_hby:
    movl 4(%r15,%rax,4), %eax
    cmpb $5, 0(%r15,%rax,4)
    je lazy_delta__s_hby
lazy_delta__s_hby_done:
    movq %rax, 8(%rsp)
    cmpb $4, 0(%r15,%rax,4)
    jne lazy_delta__s_a_unf
    movl 8(%r15,%rax,4), %edi
    movl 16(%r15,%rdi,4), %eax
    testl %eax, %eax
    je lazy_delta__ef_b0
    movq 1248(%r14), %rdx
    leaq (%rdx,%rax,8), %rax
lazy_delta__ef_b_k:
    cmpb $2, 0(%rax)
    jne lazy_delta__s_a_unf
    movq 0(%rax), %rcx
    shrq $8, %rcx
    movzbl %cl, %ecx
    cmpl $1, %ecx
    jne lazy_delta__s_hby_reg
    movq $2, 48(%rsp)
    jmp lazy_delta__s_hby_unf
lazy_delta__s_hby_reg:
    movq $0, 48(%rsp)
    cmpl $2, %ecx
    jne lazy_delta__s_hby_unf
    movq $1, 48(%rsp)
    movq 24(%rax), %rcx
    movq %rcx, 56(%rsp)
lazy_delta__s_hby_unf:
    movl 12(%rax), %ecx
    movl (%rdx,%rcx,8), %ecx
    movq 8(%rsp), %rsi
    movl 12(%r15,%rsi,4), %esi
    cmpq 8(%r15,%rsi,4), %rcx
    jne lazy_delta__s_a_unf
lazy_delta__s_both:
    movq 48(%rsp), %rax
    movq 24(%rsp), %rcx
    cmpq %rcx, %rax
    jb lazy_delta__s_unfold_a
    ja lazy_delta__s_unfold_b
    cmpq $1, %rax
    jne lazy_delta__s_same
    movq 56(%rsp), %rax
    movq 32(%rsp), %rcx
    cmpq %rcx, %rax
    jb lazy_delta__s_unfold_a
    ja lazy_delta__s_unfold_b
    cmpb $5, 0(%r15,%rbx,4)
    jne lazy_delta__s_same
    cmpb $5, 0(%r15,%rbp,4)
    jne lazy_delta__s_same
    movq 0(%rsp), %rax
    movl 8(%r15,%rax,4), %eax
    movq 8(%rsp), %rcx
    cmpl 8(%r15,%rcx,4), %eax
    jne lazy_delta__s_same
    movq %rbx, %rdi
    movq %rbp, %rsi
    movq %r12, %rdx
    callq defeq_spine
    testl %eax, %eax
    jne lazy_delta__s_eq
lazy_delta__s_same:
    movq %rbx, %rdi
    movq %r12, %rdx
    callq unfold_whnf_c
    testq %rax, %rax
    je lazy_delta__stop
    movq %rax, 64(%rsp)
    movq %rbp, %rdi
    movq %r12, %rdx
    callq unfold_whnf_c
    testq %rax, %rax
    je lazy_delta__stop
    movq %rax, %rbp
    movq 64(%rsp), %rbx
    movq $0, 0(%rsp)
    movq $0, 8(%rsp)
    jmp lazy_delta__s_quick
lazy_delta__s_unfold_a:
    movq %rbx, %rdi
    movq %r12, %rdx
    callq unfold_whnf_c
    testq %rax, %rax
    je lazy_delta__stop
    movq %rax, %rbx
    movq $0, 0(%rsp)
    jmp lazy_delta__s_quick
lazy_delta__s_unfold_b:
    movq %rbp, %rdi
    movq %r12, %rdx
    callq unfold_whnf_c
    testq %rax, %rax
    je lazy_delta__stop
    movq %rax, %rbp
    movq $0, 8(%rsp)
lazy_delta__s_quick:
    cmpb $5, 0(%r15,%rbx,4)
    jne lazy_delta__s_qc
    cmpb $5, 0(%r15,%rbp,4)
    jne lazy_delta__s_qc
    cmpl %ebp, %ebx
    jne lazy_delta__iter
lazy_delta__s_qc:
    movq %rbx, %rdi
    movq %rbp, %rsi
    movq %r12, %rdx
    callq quick_defeq
    cmpl $1, %eax
    je lazy_delta__s_eq
    testl %eax, %eax
    je lazy_delta__false
    jmp lazy_delta__iter
lazy_delta__s_eq:
    movl $1, %eax
    jmp lazy_delta__out
lazy_delta__s_hb_start:
    movq 8(%rsp), %rax
    testq %rax, %rax
    jne lazy_delta__s_hb_done
    movq %rbp, %rax
    cmpb $5, 0(%r15,%rax,4)
    jne lazy_delta__s_hb_done
lazy_delta__s_hb:
    movl 4(%r15,%rax,4), %eax
    cmpb $5, 0(%r15,%rax,4)
    je lazy_delta__s_hb
lazy_delta__s_hb_done:
    movq %rax, 8(%rsp)
    cmpb $4, 0(%r15,%rax,4)
    jne lazy_delta__stop
    movl 8(%r15,%rax,4), %edi
    movl 16(%r15,%rdi,4), %eax
    testl %eax, %eax
    je lazy_delta__ef_c0
    movq 1248(%r14), %rdx
    leaq (%rdx,%rax,8), %rax
lazy_delta__ef_c_k:
    cmpb $2, 0(%rax)
    jne lazy_delta__stop
    movq 0(%rax), %rcx
    shrq $8, %rcx
    movzbl %cl, %ecx
    cmpl $1, %ecx
    jne lazy_delta__s_hb_reg
    movq $2, 48(%rsp)
    jmp lazy_delta__s_hb_unf
lazy_delta__s_hb_reg:
    movq $0, 48(%rsp)
    cmpl $2, %ecx
    jne lazy_delta__s_hb_unf
    movq $1, 48(%rsp)
    movq 24(%rax), %rcx
    movq %rcx, 56(%rsp)
lazy_delta__s_hb_unf:
    movl 12(%rax), %ecx
    movl (%rdx,%rcx,8), %ecx
    movq 8(%rsp), %rsi
    movl 12(%r15,%rsi,4), %esi
    cmpq 8(%r15,%rsi,4), %rcx
    jne lazy_delta__stop
lazy_delta__s_dispatch:
    movq %rbx, %rdi
    movq %rbp, %rsi
    callq str_of_list_expand
    testl %eax, %eax
    je lazy_delta__s_dproj
    movq %rax, %rbx
    movq $0, 0(%rsp)
    jmp lazy_delta__s_quick
lazy_delta__s_dproj:
    movq 0(%rsp), %rax
    cmpb $11, 0(%r15,%rax,4)
    jne lazy_delta__s_unfold_b
    movq %rbx, %rdi
    xorl %esi, %esi
    movq %r12, %rdx
    callq whnf_core
    cmpl %eax, %ebx
    je lazy_delta__s_unfold_b
    movq %rax, %rbx
    movq $0, 0(%rsp)
    jmp lazy_delta__s_quick
lazy_delta__s_a_unf:
    movq %rbp, %rdi
    movq %rbx, %rsi
    callq str_of_list_expand
    testl %eax, %eax
    je lazy_delta__s_aproj
    movq %rax, %rbp
    movq $0, 8(%rsp)
    jmp lazy_delta__s_quick
lazy_delta__s_aproj:
    movq 8(%rsp), %rax
    cmpb $11, 0(%r15,%rax,4)
    jne lazy_delta__s_unfold_a
    movq %rbp, %rdi
    xorl %esi, %esi
    movq %r12, %rdx
    callq whnf_core
    cmpl %eax, %ebp
    je lazy_delta__s_unfold_a
    movq %rax, %rbp
    movq $0, 8(%rsp)
    jmp lazy_delta__s_quick
lazy_delta__stop:
    movq 0(%rsp), %r8
    movq 8(%rsp), %r9
    movq %rbp, %rdx
    shlq $32, %rdx
    orq %rbx, %rdx
    movl $2, %eax
    jmp lazy_delta__out
lazy_delta__false:
    xorl %eax, %eax
lazy_delta__out:
    addq $80, %rsp
    popq %r12
    popq %rbp
    popq %rbx
    retq
lazy_delta__pa:
    cmpl $9, %eax
    je lazy_delta__off
    cmpl 8472(%r14), %ebx
    jne lazy_delta__pb
    jmp lazy_delta__off
lazy_delta__pb2:
    cmpl $9, %eax
    je lazy_delta__off
    cmpl 8472(%r14), %ebp
    jne lazy_delta__none
    jmp lazy_delta__off
lazy_delta__ef_a0:
    callq env_find
    testq %rax, %rax
    je lazy_delta__s_hb_start
    jmp lazy_delta__ef_a_k
lazy_delta__ef_b0:
    callq env_find
    testq %rax, %rax
    je lazy_delta__s_a_unf
    jmp lazy_delta__ef_b_k
lazy_delta__ef_c0:
    callq env_find
    testq %rax, %rax
    je lazy_delta__stop
    jmp lazy_delta__ef_c_k
.size lazy_delta, .-lazy_delta
