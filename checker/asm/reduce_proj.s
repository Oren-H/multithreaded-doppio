# @function reduce_proj proj_lazy
.text
.globl reduce_proj
.type reduce_proj, @function
reduce_proj:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    cmpb $10, 0(%r15,%rdx,4)
    je reduce_proj__lit
reduce_proj__nolit:
    movl %edx, %r9d
    xorl %r10d, %r10d
    cmpb $5, 0(%r15,%r9,4)
    jne reduce_proj__head
reduce_proj__walk:
    movl 4(%r15,%r9,4), %r9d
    addq $1, %r10
    cmpb $5, 0(%r15,%r9,4)
    je reduce_proj__walk
reduce_proj__head:
    cmpb $4, 0(%r15,%r9,4)
    jne reduce_proj__none
    movl 16(%r15,%rdi,4), %eax
    testl %eax, %eax
    je reduce_proj__fp0
    movq 1248(%r14), %rcx
    leaq (%rcx,%rax,8), %r11
    cmpb $4, 0(%r11)
    jne reduce_proj__fp0
    movl 40(%r11), %eax
    testl %eax, %eax
    je reduce_proj__fp0
    leaq (%rcx,%rax,8), %rax
    movl 4(%rax), %r8d
    cmpq %r8, %rsi
    jae reduce_proj__fp0
    movq %rax, %rdi
    movl 12(%r11), %eax
    movl (%rcx,%rax,8), %r8d
reduce_proj__hit:
    movl 8(%r15,%r9,4), %ecx
    cmpl 0(%rdi), %ecx
    jne reduce_proj__none
    movl 4(%rdi), %eax
    movl 8(%rdi), %r11d
    addq %r11, %rax
    cmpq %rax, %r10
    jne reduce_proj__none
    movl 12(%r15,%r9,4), %eax
    movq 8(%r15,%rax,4), %rax
    cmpq %r8, %rax
    jne reduce_proj__none
    movl 4(%rdi), %eax
    subq %rsi, %rax
    subq $1, %rax
    testq %rax, %rax
    je reduce_proj__take
reduce_proj__step:
    movl 4(%r15,%rdx,4), %edx
    subq $1, %rax
    jne reduce_proj__step
reduce_proj__take:
    movl 8(%r15,%rdx,4), %esi
    movl %ecx, %edi
    movl 16(%r15,%rdi,4), %eax
    testl %eax, %eax
    je reduce_proj__ef_a0
    movq 1248(%r14), %rdx
    leaq (%rdx,%rax,8), %rax
reduce_proj__ef_a_k:
    cmpb $5, 0(%rax)
    jne reduce_proj__none
    movl 16(%rax), %edx
    testq %r10, %r10
    je reduce_proj__ok
reduce_proj__peel:
    cmpb $7, 0(%r15,%rdx,4)
    jne reduce_proj__none
    movl 8(%r15,%rdx,4), %edx
    subq $1, %r10
    jne reduce_proj__peel
reduce_proj__ok:
    movl %esi, %eax
    retq
reduce_proj__none:
    xorl %eax, %eax
    retq
reduce_proj__fp0:
    xorl %eax, %eax
    xorl %edx, %edx
    xorl %ecx, %ecx
    jmp reduce_proj__none
reduce_proj__lit:
    jmp lit_proj
reduce_proj__ef_a0:
    pushq %rsi
    pushq %r10
    subq $8, %rsp
    callq env_find
    addq $8, %rsp
    popq %r10
    popq %rsi
    testq %rax, %rax
    je reduce_proj__none
    jmp reduce_proj__ef_a_k
.size reduce_proj, .-reduce_proj
# @function proj_lazy
.globl proj_lazy
.type proj_lazy, @function
proj_lazy:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $40, %rsp
    movq %rcx, 0(%rsp)
    movq %rsi, 8(%rsp)
    movq %rdx, 16(%rsp)
    movl %edi, %ebx
    movzbl (%r15,%rbx,4), %eax
    cmpl $5, %eax
    je proj_lazy__probe
    cmpl $4, %eax
    jne proj_lazy__none
proj_lazy__probe:
    movl %ebx, %edi
    movl $0, %esi
    callq kr_x_get
    testl %eax, %eax
    jne proj_lazy__none
    cmpb $5, (%r15,%rbx,4)
    je proj_lazy__app
    xorl %r12d, %r12d
    movl %ebx, %ebp
    jmp proj_lazy__def
proj_lazy__app_sl_one:
    addq $1, %r12
    jmp proj_lazy__app_k
proj_lazy__app:
    movl %ebx, %edx
    xorl %r12d, %r12d
proj_lazy__app_sl:
    movl 4(%r15,%rdx,4), %edx
    cmpb $5, 0(%r15,%rdx,4)
    jne proj_lazy__app_sl_one
    movl 4(%r15,%rdx,4), %edx
    addq $2, %r12
    cmpb $5, 0(%r15,%rdx,4)
    je proj_lazy__app_sl
proj_lazy__app_k:
    movl %edx, %ebp
    cmpb $4, (%r15,%rbp,4)
    jne proj_lazy__none
    cmpq $1, %r12
    je proj_lazy__k1
    cmpq $2, %r12
    jne proj_lazy__def
    movl 12(%r15,%rbp,4), %edx
    cmpq $0, 8(%r15,%rdx,4)
    jne proj_lazy__def
    movl 8(%r15,%rbp,4), %edx
    movzbl 20(%r15,%rdx,4), %eax
    andl $31, %eax
    subl $8, %eax
    jbe proj_lazy__def
    cmpl $16, %eax
    jbe proj_lazy__none
    jmp proj_lazy__def
proj_lazy__k1:
    movl 12(%r15,%rbp,4), %edx
    cmpq $0, 8(%r15,%rdx,4)
    jne proj_lazy__def
    movl 8(%r15,%rbp,4), %edx
    cmpl 8212(%r14), %edx
    je proj_lazy__none
    cmpl 8596(%r14), %edx
    je proj_lazy__none
proj_lazy__def:
    movl 8(%r15,%rbp,4), %edi
    movl 16(%r15,%rdi,4), %eax
    testl %eax, %eax
    je proj_lazy__ef_b0
    movq 1248(%r14), %rdx
    leaq (%rdx,%rax,8), %rax
proj_lazy__ef_b_k:
    cmpb $2, 0(%rax)
    jne proj_lazy__none
    movl 12(%r15,%rbp,4), %ecx
    movl 12(%rax), %esi
    movl (%rdx,%rsi,8), %esi
    cmpq %rsi, 8(%r15,%rcx,4)
    jne proj_lazy__none
    movl 28(%r15,%rbp,4), %edi
    testl %edi, %edi
    jne proj_lazy__cv_k
    movl 20(%rax), %edi
proj_lazy__cv_k:
    movq %r12, %rsi
proj_lazy__peel:
    testq %rsi, %rsi
    je proj_lazy__body
proj_lazy__peel_l:
    cmpb $6, (%r15,%rdi,4)
    jne proj_lazy__none
    movl 8(%r15,%rdi,4), %edi
    subq $1, %rsi
    jne proj_lazy__peel_l
proj_lazy__body:
    cmpb $10, (%r15,%rdi,4)
    je proj_lazy__none
    movl %edi, %edx
    movq %rdi, 24(%rsp)
    movq 8(%rsp), %rdi
    movq 16(%rsp), %rsi
    movq 0(%rsp), %rcx
    callq reduce_proj
    testq %rax, %rax
    je proj_lazy__none
    movl %eax, %r13d
    movq 24(%rsp), %rdi
    cmpb $5, (%r15,%rdi,4)
    jne proj_lazy__khead
proj_lazy__kh_l:
    movl 4(%r15,%rdi,4), %edi
    cmpb $5, 0(%r15,%rdi,4)
    je proj_lazy__kh_l
proj_lazy__khead:
    movl 8(%r15,%rdi,4), %edx
    cmpl 8212(%r14), %edx
    je proj_lazy__none
    movzbl 20(%r15,%rdx,4), %eax
    andl $31, %eax
    subl $8, %eax
    jbe proj_lazy__kok
    cmpl $16, %eax
    jbe proj_lazy__none
proj_lazy__kok:
    testq %r12, %r12
    je proj_lazy__closed
    movl %ebx, %edi
    callq asks_seen
    cmpl $1, %eax
    ja proj_lazy__none
    movl %eax, 32(%rsp)
    movl $0, 36(%rsp)
    cmpl $0, 28(%r15,%rbp,4)
    jne proj_lazy__lv_k
    testl %eax, %eax
    jne proj_lazy__whole
proj_lazy__lv_f:
    movl 8(%r15,%rbp,4), %edx
    cmpl $0, 16(%r15,%rdx,4)
    je proj_lazy__lv_two
    cmpw $-1, 2(%r15,%r13,4)
    je proj_lazy__lv_two
    movl %ebp, 36(%rsp)
    jmp proj_lazy__lv_k
proj_lazy__lv_two:
    movl %ebp, %edi
    movl %r13d, %esi
    callq asks_const_inst
    movl %eax, %r13d
proj_lazy__lv_k:
    leaq 15(,%r12,4), %rcx
    andq $-16, %rcx
    movq %rsp, %r8
    subq 56(%r14), %r8
    jb cl_exhausted
    cmpq %r8, %rcx
    ja cl_exhausted
proj_lazy__buf:
    subq %rcx, %rsp
    movq %rcx, %rbp
    movl %ebx, %edi
    movq %rsp, %rsi
    movq %r12, %rdx
    callq spine_fill
    movl %r13d, %edi
    cmpl $0, 32(%rsp,%rbp)
    je proj_lazy__walk
    movl 24(%rsp,%rbp), %edi
proj_lazy__walk:
    leaq (%rsp,%r12,4), %rsi
    movq %r12, %rdx
    movl 36(%rsp,%rbp), %ecx
    testl %ecx, %ecx
    jne proj_lazy__one
    callq asks_range_mc
proj_lazy__walked:
    addq %rbp, %rsp
    subq $9, 64(%r14)
    jb cl_exhausted
    cmpl $0, 32(%rsp)
    je proj_lazy__ret
    movl %eax, %r13d
    movl %ebx, %edi
    movl $0, %esi
    movl %eax, %edx
    callq kr_x_put
    movl %r13d, %edx
    movq 8(%rsp), %rdi
    movq 16(%rsp), %rsi
    movq 0(%rsp), %rcx
    callq reduce_proj
    jmp proj_lazy__ret
proj_lazy__one:
    callq asks_inst_lr
    jmp proj_lazy__walked
proj_lazy__closed:
    cmpl $0, 28(%r15,%rbp,4)
    jne proj_lazy__closed_k
    movl %ebp, %edi
    movl %r13d, %esi
    callq asks_const_inst
    movl %eax, %r13d
proj_lazy__closed_k:
    movl %r13d, %eax
    subq $7, 64(%r14)
    jb cl_exhausted
    jmp proj_lazy__ret
proj_lazy__none:
    xorl %eax, %eax
proj_lazy__ret:
    addq $40, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
proj_lazy__ef_b0:
    callq env_find
    testq %rax, %rax
    je proj_lazy__none
    jmp proj_lazy__ef_b_k
proj_lazy__whole:
    movl %ebp, %edi
    callq asks_const_val
    movl %eax, %edi
    movq %r12, %rsi
proj_lazy__peel2:
    cmpb $6, (%r15,%rdi,4)
    jne proj_lazy__none
    movl 8(%r15,%rdi,4), %edi
    subq $1, %rsi
    jne proj_lazy__peel2
    movq %rdi, 24(%rsp)
    jmp proj_lazy__lv_k
.size proj_lazy, .-proj_lazy
