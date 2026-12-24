# @function ctx_gn ctx_gn_old ctx_place_number ctx_place_proj ctx_place_num ctx_place_over ctx_place_keep
.text
.globl ctx_gn
.type ctx_gn, @function
ctx_gn:
    movl 0(%r15,%rdi,4), %eax
    cmpb $2, %al
    je ctx_gn__fvar
    movl 3640(%r14), %edx
    subq %rsi, %rdx
    shlq $32, %rdx
    addq %rdi, %rdx
    imulq $-1640531535, %rdx, %rcx
    shrq $29, %rcx
    andl $262142, %ecx
    cmpq %rdx, 278921216(%r14,%rcx,8)
    jb ctx_gn__miss
    ja ctx_gn__over
    movl 278921224(%r14,%rcx,8), %eax
    retq
ctx_gn__miss:
    subl $1, 3684(%r14)
    jb ctx_gn__ask
ctx_gn__walk:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rdx
    pushq %rcx
    cmpb $5, %al
    jne ctx_gn__notapp
    pushq %r12
    movl 4(%r15,%rdi,4), %edi
    cmpl 3680(%r14), %edi
    jb ctx_gn__app_f
    testl $256, 0(%r15,%rdi,4)
    je ctx_gn__app_f
    callq ctx_gn
    movl %eax, %edi
ctx_gn__app_f:
    movl %edi, %r12d
    movl 16(%rsp), %eax
    movl 8(%r15,%rax,4), %edi
    cmpl 3680(%r14), %edi
    jb ctx_gn__app_a
    testl $256, 0(%r15,%rdi,4)
    je ctx_gn__app_a
    movl 3640(%r14), %esi
    subl 20(%rsp), %esi
    callq ctx_gn
    movl %eax, %edi
    movl 16(%rsp), %eax
ctx_gn__app_a:
    cmpl %r12d, 4(%r15,%rax,4)
    jne ctx_gn__app_mk
    cmpl %edi, 8(%r15,%rax,4)
    je ctx_gn__out
ctx_gn__app_mk:
    movl %edi, %esi
    movl %r12d, %edi
    callq st_mk_app
ctx_gn__out:
    popq %r12
ctx_gn__out2:
    popq %rcx
    popq %rdx
    movq %rdx, 278921216(%r14,%rcx,8)
    movl %eax, 278921224(%r14,%rcx,8)
    retq
ctx_gn__same:
    movl %ebx, %eax
ctx_gn__out5:
    popq %r12
    popq %rbp
    popq %rbx
    jmp ctx_gn__out2
ctx_gn__notapp:
    cmpb $6, %al
    je ctx_gn__bin
    cmpb $7, %al
    je ctx_gn__bin
    cmpb $8, %al
    je ctx_gn__let
    cmpb $11, %al
    je ctx_gn__proj
    addq $16, %rsp
    movl %edi, %eax
    retq
ctx_gn__fvar:
    movl 20(%r15,%rdi,4), %ecx
    cmpl $65536, %ecx
    jae ctx_gn__num
    movq %rcx, %rdx
    shlq $4, %rdx
    cmpl %edi, 277872640(%r14,%rdx)
    jne ctx_gn__num
    movl %r13d, %edx
    subq %rdx, %rcx
    movq %r13, %rdx
    shrq $32, %rdx
    cmpq %rdx, %rcx
    jae ctx_gn__num
ctx_gn__fvb:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    subq %rcx, %rdx
    leaq -1(%rsi,%rdx), %rdi
    jmp st_mk_bvar
ctx_gn__num:
    movl 8(%r15,%rdi,4), %ecx
    cmpl $536870912, %ecx
    jae ctx_gn__keep
    cmpl $65536, %ecx
    jb ctx_gn__keep
    movl %r13d, %edx
    subq %rdx, %rcx
    movq %r13, %rdx
    shrq $32, %rdx
    cmpq %rdx, %rcx
    jb ctx_gn__fvb
ctx_gn__keep:
    movl %edi, %eax
    retq
ctx_gn__bin:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movq %rsi, %rbp
    movl 4(%r15,%rbx,4), %edi
    cmpl 3680(%r14), %edi
    jb ctx_gn__bin_t
    testl $256, 0(%r15,%rdi,4)
    je ctx_gn__bin_t
    movq %rbp, %rsi
    callq ctx_gn
    movl %eax, %edi
ctx_gn__bin_t:
    movl %edi, %r12d
    leaq 1(%rbp), %rsi
    cmpq $65534, %rsi
    jae ctx_gn__bin_e
    movl 8(%r15,%rbx,4), %edi
    cmpl 3680(%r14), %edi
    jb ctx_gn__bin_b
    testl $256, 0(%r15,%rdi,4)
    je ctx_gn__bin_b
    callq ctx_gn
    movl %eax, %edi
ctx_gn__bin_b:
    cmpl %r12d, 4(%r15,%rbx,4)
    jne ctx_gn__bin_mk
    cmpl %edi, 8(%r15,%rbx,4)
    je ctx_gn__same
ctx_gn__bin_mk:
    movl %edi, %esi
    movl %r12d, %edi
    cmpb $6, 0(%r15,%rbx,4)
    jne ctx_gn__bin_pi
    callq st_mk_lam
    jmp ctx_gn__out5
ctx_gn__bin_pi:
    callq st_mk_pi
    jmp ctx_gn__out5
ctx_gn__let:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movq %rsi, %rbp
    movl 8(%r15,%rbx,4), %edi
    cmpl 3680(%r14), %edi
    jb ctx_gn__let_t
    testl $256, 0(%r15,%rdi,4)
    je ctx_gn__let_t
    movq %rbp, %rsi
    callq ctx_gn
    movl %eax, %edi
ctx_gn__let_t:
    movl %edi, %r12d
    movl 12(%r15,%rbx,4), %edi
    cmpl 3680(%r14), %edi
    jb ctx_gn__let_v
    testl $256, 0(%r15,%rdi,4)
    je ctx_gn__let_v
    movq %rbp, %rsi
    callq ctx_gn
    movl %eax, %edi
ctx_gn__let_v:
    shlq $32, %rdi
    orq %rdi, %r12
    leaq 1(%rbp), %rsi
    cmpq $65534, %rsi
    jae ctx_gn__let_e
    movl 24(%r15,%rbx,4), %edi
    cmpl 3680(%r14), %edi
    jb ctx_gn__let_b
    testl $256, 0(%r15,%rdi,4)
    je ctx_gn__let_b
    callq ctx_gn
    movl %eax, %edi
ctx_gn__let_b:
    cmpq %r12, 8(%r15,%rbx,4)
    jne ctx_gn__let_mk
    cmpl %edi, 24(%r15,%rbx,4)
    je ctx_gn__same
ctx_gn__let_mk:
    movl %edi, %edx
    movl %r12d, %edi
    movq %r12, %rsi
    shrq $32, %rsi
    callq st_mk_let
    jmp ctx_gn__out5
ctx_gn__proj:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 12(%r15,%rbx,4), %edi
    cmpl 3680(%r14), %edi
    jb ctx_gn__same
    callq ctx_gn
    cmpl %eax, 12(%r15,%rbx,4)
    je ctx_gn__same
    movl %eax, %edx
    movl 8(%r15,%rbx,4), %edi
    movq 24(%r15,%rbx,4), %rsi
    callq st_mk_proj
    jmp ctx_gn__out5
ctx_gn__ask:
    leal -1(%r13), %r8d
    cmpl $65535, %r8d
    jae ctx_gn__walk
    movl $0, 3684(%r14)
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rdi
    pushq %rsi
    pushq %rdx
    pushq %rcx
    callq ctx_place
    popq %rcx
    popq %rdx
    popq %rsi
    popq %rdi
    cmpl %r13d, %eax
    jb ctx_gn__none
    movl $48, 3660(%r14)
    testl %eax, %eax
    jns ctx_gn__asked
    movq 72(%r14), %rax
    shrq $4, %rax
    addq $4194303, %rax
    cmpl %eax, 3908(%r14)
    jae ctx_back
    movl $-1, 3684(%r14)
ctx_gn__asked:
    movl 0(%r15,%rdi,4), %eax
    jmp ctx_gn__walk
ctx_gn__none:
    movl $8, 3660(%r14)
    movl %edi, %eax
    retq
ctx_gn__over:
    pushq %rsi
    callq wk_look
    popq %rsi
    testl %eax, %eax
    je ctx_gn__make
    retq
ctx_gn__make:
    movq 72(%r14), %rax
    shrq $4, %rax
    addq $4194303, %rax
    cmpl %eax, 3908(%r14)
    jae ctx_back
    movl 0(%r15,%rdi,4), %eax
    jmp ctx_gn__miss
ctx_gn__bin_e:
    movl 8(%r15,%rbx,4), %edi
    cmpl 3680(%r14), %edi
    jb ctx_gn__bin_b
    testl $256, 0(%r15,%rdi,4)
    je ctx_gn__bin_b
    callq ctx_gn_old
    movl %eax, %edi
    jmp ctx_gn__bin_b
ctx_gn__let_e:
    movl 24(%r15,%rbx,4), %edi
    cmpl 3680(%r14), %edi
    jb ctx_gn__let_b
    testl $256, 0(%r15,%rdi,4)
    je ctx_gn__let_b
    callq ctx_gn_old
    movl %eax, %edi
    jmp ctx_gn__let_b
.size ctx_gn, .-ctx_gn
.globl ctx_gn_old
.type ctx_gn_old, @function
ctx_gn_old:
    pushq %r13
    xorl %ecx, %ecx
    callq inst_rev_n_old
    popq %r13
    jmp ctx_go
.size ctx_gn_old, .-ctx_gn_old
.globl ctx_place_number
.type ctx_place_number, @function
ctx_place_number:
    movq 3664(%r14), %rdx
    addq $1, %rdx
    jb ctx_place__none
    movq %rdx, 3664(%r14)
    movq %rdx, 54525952(%r14,%rax,8)
    jmp ctx_place__write
.size ctx_place_number, .-ctx_place_number
.globl ctx_place_proj
.type ctx_place_proj, @function
ctx_place_proj:
    movl 12(%r15,%rdi,4), %edi
    xorl %eax, %eax
    jmp ctx_place__last
.size ctx_place_proj, .-ctx_place_proj
.globl ctx_place_num
.type ctx_place_num, @function
ctx_place_num:
    movl 8(%r15,%rdi,4), %eax
    cmpl $65536, %eax
    jae ctx_place__none
    xorl %eax, %eax
    retq
.size ctx_place_num, .-ctx_place_num
.globl ctx_place_over
.type ctx_place_over, @function
ctx_place_over:
    cmpq $1, 96(%r14)
    je ctx_place__miss
    movl 56098820(%r14,%rcx), %r8d
    movl 3640(%r14), %edx
    xorl %edx, %r8d
    shrl $16, %r8d
    jne ctx_place__miss
    subq $65534, %rdx
    shlq $32, %rdx
    addq %rdi, %rdx
    movl 3908(%r14), %eax
    movl %eax, 3912(%r14)
    addq $2, 3976(%r14)
    callq wk_look
    testl %eax, %eax
    je ctx_place_over__make
    subl $1, %eax
    retq
ctx_place_over__make:
    cmpl $-1, 3908(%r14)
    jne ctx_place_over__miss
    movl 3912(%r14), %eax
    movl %eax, 3908(%r14)
ctx_place_over__miss:
    movl 0(%r15,%rdi,4), %eax
    jmp ctx_place__miss
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    retq
    retq
    retq
    retq
    retq
.size ctx_place_over, .-ctx_place_over
.globl ctx_place_keep
.type ctx_place_keep, @function
ctx_place_keep:
    movl 3640(%r14), %edx
    subq $65534, %rdx
    shlq $32, %rdx
    addq %rdi, %rdx
    movq %rdx, 278921216(%r14,%rcx,8)
    leal 1(%rax), %edx
    movl %edx, 278921224(%r14,%rcx,8)
    retq
.size ctx_place_keep, .-ctx_place_keep
