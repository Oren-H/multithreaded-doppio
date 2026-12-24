# @function abs_gn abs_gnh bw_clear
.text
.globl abs_gn
.type abs_gn, @function
abs_gn:
    movl 0(%r15,%rdi,4), %eax
    cmpb $2, %al
    je abs_gn__fvar
    movl 3640(%r14), %edx
    subq %rsi, %rdx
    shlq $32, %rdx
    addq %rdi, %rdx
    imulq $-1640531535, %rdx, %rcx
    shrq $29, %rcx
    andl $262142, %ecx
    cmpq %rdx, 278921216(%r14,%rcx,8)
    jb abs_gn__miss
    ja abs_gn__over
    movl 278921224(%r14,%rcx,8), %eax
    retq
abs_gn__miss:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rdx
    pushq %rcx
    cmpb $5, %al
    jne abs_gn__notapp
    pushq %r12
    movl 4(%r15,%rdi,4), %edi
    testl $256, 0(%r15,%rdi,4)
    je abs_gn__app_f
    callq abs_gn
    movl %eax, %edi
abs_gn__app_f:
    movl %edi, %r12d
    movl 16(%rsp), %eax
    movl 8(%r15,%rax,4), %edi
    testl $256, 0(%r15,%rdi,4)
    je abs_gn__app_a
    movl 3640(%r14), %esi
    subl 20(%rsp), %esi
    callq abs_gn
    movl %eax, %edi
    movl 16(%rsp), %eax
abs_gn__app_a:
    cmpl %r12d, 4(%r15,%rax,4)
    jne abs_gn__app_mk
    cmpl %edi, 8(%r15,%rax,4)
    je abs_gn__out
abs_gn__app_mk:
    movl %edi, %esi
    movl %r12d, %edi
    callq st_mk_app
abs_gn__out:
    popq %r12
abs_gn__out2:
    popq %rcx
    popq %rdx
    movq %rdx, 278921216(%r14,%rcx,8)
    movl %eax, 278921224(%r14,%rcx,8)
    retq
abs_gn__same:
    movl %ebx, %eax
abs_gn__out5:
    popq %r12
    popq %rbp
    popq %rbx
    jmp abs_gn__out2
abs_gn__notapp:
    cmpb $6, %al
    je abs_gn__bin
    cmpb $7, %al
    je abs_gn__bin
    cmpb $8, %al
    je abs_gn__let
    cmpb $11, %al
    je abs_gn__proj
    addq $16, %rsp
    movl %edi, %eax
    retq
abs_gn__fvar:
    movl 8(%r15,%rdi,4), %ecx
    movl %r13d, %edx
    subq %rdx, %rcx
    movq %r13, %rdx
    shrq $32, %rdx
    cmpq %rdx, %rcx
    jae abs_gn__keep
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    subq %rcx, %rdx
    leaq -1(%rsi,%rdx), %rdi
    jmp st_mk_bvar
abs_gn__keep:
    movl %edi, %eax
    retq
abs_gn__bin:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movq %rsi, %rbp
    movl 4(%r15,%rbx,4), %edi
    testl $256, 0(%r15,%rdi,4)
    je abs_gn__bin_t
    movq %rbp, %rsi
    callq abs_gn
    movl %eax, %edi
abs_gn__bin_t:
    movl %edi, %r12d
    leaq 1(%rbp), %rsi
    cmpq $65534, %rsi
    jae abs_gn__bin_e
    movl 8(%r15,%rbx,4), %edi
    testl $256, 0(%r15,%rdi,4)
    je abs_gn__bin_b
    callq abs_gn
    movl %eax, %edi
abs_gn__bin_b:
    cmpl %r12d, 4(%r15,%rbx,4)
    jne abs_gn__bin_mk
    cmpl %edi, 8(%r15,%rbx,4)
    je abs_gn__same
abs_gn__bin_mk:
    movl %edi, %esi
    movl %r12d, %edi
    cmpb $6, 0(%r15,%rbx,4)
    jne abs_gn__bin_pi
    callq st_mk_lam
    jmp abs_gn__out5
abs_gn__bin_pi:
    callq st_mk_pi
    jmp abs_gn__out5
abs_gn__let:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movq %rsi, %rbp
    movl 8(%r15,%rbx,4), %edi
    testl $256, 0(%r15,%rdi,4)
    je abs_gn__let_t
    movq %rbp, %rsi
    callq abs_gn
    movl %eax, %edi
abs_gn__let_t:
    movl %edi, %r12d
    movl 12(%r15,%rbx,4), %edi
    testl $256, 0(%r15,%rdi,4)
    je abs_gn__let_v
    movq %rbp, %rsi
    callq abs_gn
    movl %eax, %edi
abs_gn__let_v:
    shlq $32, %rdi
    orq %rdi, %r12
    leaq 1(%rbp), %rsi
    cmpq $65534, %rsi
    jae abs_gn__let_e
    movl 24(%r15,%rbx,4), %edi
    testl $256, 0(%r15,%rdi,4)
    je abs_gn__let_b
    callq abs_gn
    movl %eax, %edi
abs_gn__let_b:
    cmpq %r12, 8(%r15,%rbx,4)
    jne abs_gn__let_mk
    cmpl %edi, 24(%r15,%rbx,4)
    je abs_gn__same
abs_gn__let_mk:
    movl %edi, %edx
    movl %r12d, %edi
    movq %r12, %rsi
    shrq $32, %rsi
    callq st_mk_let
    jmp abs_gn__out5
abs_gn__proj:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 12(%r15,%rbx,4), %edi
    callq abs_gn
    cmpl %eax, 12(%r15,%rbx,4)
    je abs_gn__same
    movl %eax, %edx
    movl 8(%r15,%rbx,4), %edi
    movq 24(%r15,%rbx,4), %rsi
    callq st_mk_proj
    jmp abs_gn__out5
abs_gn__over:
    pushq %rsi
    callq wk_look
    popq %rsi
    testl %eax, %eax
    je abs_gn__again
    retq
abs_gn__again:
    cmpl $-1, 3908(%r14)
    jae wk_own_full
    movl 0(%r15,%rdi,4), %eax
    jmp abs_gn__miss
abs_gn__bin_e:
    movl 8(%r15,%rbx,4), %edi
    testl $256, 0(%r15,%rdi,4)
    je abs_gn__bin_b
    callq abs_go
    movl %eax, %edi
    jmp abs_gn__bin_b
abs_gn__let_e:
    movl 24(%r15,%rbx,4), %edi
    testl $256, 0(%r15,%rdi,4)
    je abs_gn__let_b
    callq abs_go
    movl %eax, %edi
    jmp abs_gn__let_b
.size abs_gn, .-abs_gn
.globl abs_gnh
.type abs_gnh, @function
abs_gnh:
    movl 0(%r15,%rdi,4), %eax
    testl $256, %eax
    je abs_gnh__keep
    cmpb $2, %al
    je abs_gnh__fvar
    movl 3640(%r14), %edx
    subq %rsi, %rdx
    shlq $32, %rdx
    addq %rdi, %rdx
    imulq $-1640531535, %rdx, %rcx
    shrq $29, %rcx
    andl $262142, %ecx
    cmpq %rdx, 278921216(%r14,%rcx,8)
    jb abs_gnh__miss
    ja abs_gnh__over
    movl 278921224(%r14,%rcx,8), %eax
    retq
abs_gnh__miss:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rdx
    pushq %rcx
    cmpb $5, %al
    jne abs_gnh__notapp
    pushq %r12
    movl 4(%r15,%rdi,4), %edi
    testl $2048, 0(%r15,%rdi,4)
    je abs_gnh__app_f
    callq abs_gnh
    movl %eax, %edi
abs_gnh__app_f:
    movl %edi, %r12d
    movl 16(%rsp), %eax
    movl 8(%r15,%rax,4), %edi
    testl $2048, 0(%r15,%rdi,4)
    je abs_gnh__app_a
    movl 3640(%r14), %esi
    subl 20(%rsp), %esi
    callq abs_gnh
    movl %eax, %edi
    movl 16(%rsp), %eax
abs_gnh__app_a:
    cmpl %r12d, 4(%r15,%rax,4)
    jne abs_gnh__app_mk
    cmpl %edi, 8(%r15,%rax,4)
    je abs_gnh__out
abs_gnh__app_mk:
    movl %edi, %esi
    movl %r12d, %edi
    callq st_mk_app
abs_gnh__out:
    popq %r12
abs_gnh__out2:
    popq %rcx
    popq %rdx
    movq %rdx, 278921216(%r14,%rcx,8)
    movl %eax, 278921224(%r14,%rcx,8)
    retq
abs_gnh__same:
    movl %ebx, %eax
abs_gnh__out5:
    popq %r12
    popq %rbp
    popq %rbx
    jmp abs_gnh__out2
abs_gnh__notapp:
    cmpb $6, %al
    je abs_gnh__bin
    cmpb $7, %al
    je abs_gnh__bin
    cmpb $8, %al
    je abs_gnh__let
    cmpb $11, %al
    je abs_gnh__proj
    addq $16, %rsp
    movl %edi, %eax
    retq
abs_gnh__fvar:
    movl 8(%r15,%rdi,4), %ecx
    movl %r13d, %edx
    subq %rdx, %rcx
    movq %r13, %rdx
    shrq $32, %rdx
    cmpq %rdx, %rcx
    jae abs_gnh__keep
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    subq %rcx, %rdx
    leaq -1(%rsi,%rdx), %rdi
    jmp st_mk_bvar
abs_gnh__keep:
    movl %edi, %eax
    retq
abs_gnh__bin:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movq %rsi, %rbp
    movl 4(%r15,%rbx,4), %edi
    testl $2048, 0(%r15,%rdi,4)
    je abs_gnh__bin_t
    movq %rbp, %rsi
    callq abs_gnh
    movl %eax, %edi
abs_gnh__bin_t:
    movl %edi, %r12d
    leaq 1(%rbp), %rsi
    cmpq $65534, %rsi
    jae abs_gnh__bin_e
    movl 8(%r15,%rbx,4), %edi
    testl $2048, 0(%r15,%rdi,4)
    je abs_gnh__bin_b
    callq abs_gnh
    movl %eax, %edi
abs_gnh__bin_b:
    cmpl %r12d, 4(%r15,%rbx,4)
    jne abs_gnh__bin_mk
    cmpl %edi, 8(%r15,%rbx,4)
    je abs_gnh__same
abs_gnh__bin_mk:
    movl %edi, %esi
    movl %r12d, %edi
    cmpb $6, 0(%r15,%rbx,4)
    jne abs_gnh__bin_pi
    callq st_mk_lam
    jmp abs_gnh__out5
abs_gnh__bin_pi:
    callq st_mk_pi
    jmp abs_gnh__out5
abs_gnh__let:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movq %rsi, %rbp
    movl 8(%r15,%rbx,4), %edi
    testl $2048, 0(%r15,%rdi,4)
    je abs_gnh__let_t
    movq %rbp, %rsi
    callq abs_gnh
    movl %eax, %edi
abs_gnh__let_t:
    movl %edi, %r12d
    movl 12(%r15,%rbx,4), %edi
    testl $2048, 0(%r15,%rdi,4)
    je abs_gnh__let_v
    movq %rbp, %rsi
    callq abs_gnh
    movl %eax, %edi
abs_gnh__let_v:
    shlq $32, %rdi
    orq %rdi, %r12
    leaq 1(%rbp), %rsi
    cmpq $65534, %rsi
    jae abs_gnh__let_e
    movl 24(%r15,%rbx,4), %edi
    testl $2048, 0(%r15,%rdi,4)
    je abs_gnh__let_b
    callq abs_gnh
    movl %eax, %edi
abs_gnh__let_b:
    cmpq %r12, 8(%r15,%rbx,4)
    jne abs_gnh__let_mk
    cmpl %edi, 24(%r15,%rbx,4)
    je abs_gnh__same
abs_gnh__let_mk:
    movl %edi, %edx
    movl %r12d, %edi
    movq %r12, %rsi
    shrq $32, %rsi
    callq st_mk_let
    jmp abs_gnh__out5
abs_gnh__proj:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 12(%r15,%rbx,4), %edi
    callq abs_gnh
    cmpl %eax, 12(%r15,%rbx,4)
    je abs_gnh__same
    movl %eax, %edx
    movl 8(%r15,%rbx,4), %edi
    movq 24(%r15,%rbx,4), %rsi
    callq st_mk_proj
    jmp abs_gnh__out5
abs_gnh__over:
    pushq %rsi
    callq wk_look
    popq %rsi
    testl %eax, %eax
    je abs_gnh__again
    retq
abs_gnh__again:
    cmpl $-1, 3908(%r14)
    jae wk_own_full
    movl 0(%r15,%rdi,4), %eax
    jmp abs_gnh__miss
abs_gnh__bin_e:
    movl 8(%r15,%rbx,4), %edi
    testl $2048, 0(%r15,%rdi,4)
    je abs_gnh__bin_b
    callq abs_goh
    movl %eax, %edi
    jmp abs_gnh__bin_b
abs_gnh__let_e:
    movl 24(%r15,%rbx,4), %edi
    testl $2048, 0(%r15,%rdi,4)
    je abs_gnh__let_b
    callq abs_goh
    movl %eax, %edi
    jmp abs_gnh__let_b
.size abs_gnh, .-abs_gnh
.globl bw_clear
.type bw_clear, @function
bw_clear:
    pushq %rax
    pushq %rcx
    pushq %rdx
    pushq %r8
    subq $8, %rsp
    callq wk_clear
    addq $8, %rsp
    popq %r8
    popq %rdx
    popq %rcx
    popq %rax
    retq
.size bw_clear, .-bw_clear
