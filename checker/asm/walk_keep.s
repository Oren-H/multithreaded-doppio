# @function wk_over_n wk_over_b wk_over_l wk_over_m wk_look wk_clear
# @function wk_own_full
.text
.globl wk_over_n
.type wk_over_n, @function
wk_over_n:
    movl 3640(%r14), %esi
    cmpq 3944(%r14), %rsi
    je wk_over_n__look
    movq 3936(%r14), %rsi
    testq %rsi, %rsi
    jne wk_over_n__on
    movq 72(%r14), %rsi
wk_over_n__on:
    cmpq 72(%r14), %rsi
    ja wk_over_n__look
    cmpq 96(%r14), %rsp
    jb wk_over_n__look
    addq $48, %rsi
    movq %rsi, 3936(%r14)
    jmp inst_rev_go_n__miss
wk_over_n__look:
    callq wk_look
    testl %eax, %eax
    je wk_over_n__none
    retq
wk_over_n__none:
    movq 72(%r14), %rax
    shrq $4, %rax
    addq $4194303, %rax
    cmpl %eax, 3908(%r14)
    jae wk_back
    jmp inst_rev_go_n__miss
.size wk_over_n, .-wk_over_n
.globl wk_over_b
.type wk_over_b, @function
wk_over_b:
    movl 3640(%r14), %esi
    cmpq 3944(%r14), %rsi
    je wk_over_b__look
    movq 3936(%r14), %rsi
    testq %rsi, %rsi
    jne wk_over_b__on
    movq 72(%r14), %rsi
wk_over_b__on:
    cmpq 72(%r14), %rsi
    ja wk_over_b__look
    cmpq 96(%r14), %rsp
    jb wk_over_b__look
    addq $48, %rsi
    movq %rsi, 3936(%r14)
    jmp inst_rev_go_b__miss
wk_over_b__look:
    callq wk_look
    testl %eax, %eax
    je wk_over_b__none
    retq
wk_over_b__none:
    movq 72(%r14), %rax
    shrq $4, %rax
    addq $4194303, %rax
    cmpl %eax, 3908(%r14)
    jae wk_back
    jmp inst_rev_go_b__miss
.size wk_over_b, .-wk_over_b
.globl wk_over_l
.type wk_over_l, @function
wk_over_l:
    movl 3640(%r14), %esi
    cmpq 3944(%r14), %rsi
    je wk_over_l__look
    movq 3936(%r14), %rsi
    testq %rsi, %rsi
    jne wk_over_l__on
    movq 72(%r14), %rsi
wk_over_l__on:
    cmpq 72(%r14), %rsi
    ja wk_over_l__look
    cmpq 96(%r14), %rsp
    jb wk_over_l__look
    addq $48, %rsi
    movq %rsi, 3936(%r14)
    jmp inst_lr_go__miss
wk_over_l__look:
    callq wk_look
    testl %eax, %eax
    je wk_over_l__none
    retq
wk_over_l__none:
    movq 72(%r14), %rax
    shrq $4, %rax
    addq $4194303, %rax
    cmpl %eax, 3908(%r14)
    jae wk_back
    jmp inst_lr_go__miss
.size wk_over_l, .-wk_over_l
.globl wk_over_m
.type wk_over_m, @function
wk_over_m:
    movl 3640(%r14), %esi
    cmpq 3944(%r14), %rsi
    je wk_over_m__look
    movq 3936(%r14), %rsi
    testq %rsi, %rsi
    jne wk_over_m__on
    movq 72(%r14), %rsi
wk_over_m__on:
    cmpq 72(%r14), %rsi
    ja wk_over_m__look
    cmpq 96(%r14), %rsp
    jb wk_over_m__look
    addq $48, %rsi
    movq %rsi, 3936(%r14)
    jmp inst_lr_go_b__miss
wk_over_m__look:
    callq wk_look
    testl %eax, %eax
    je wk_over_m__none
    retq
wk_over_m__none:
    movq 72(%r14), %rax
    shrq $4, %rax
    addq $4194303, %rax
    cmpl %eax, 3908(%r14)
    jae wk_back
    jmp inst_lr_go_b__miss
.size wk_over_m, .-wk_over_m
.globl wk_look
.type wk_look, @function
wk_look:
    movabsq $-2960836687050146413, %r8
    imulq %rdx, %r8
    movl 3900(%r14), %r10d
    movl 3640(%r14), %esi
    movq %rsi, 3944(%r14)
    cmpl 3896(%r14), %esi
    je wk_look__tree
    movq %r8, %r9
    shrq $46, %r9
    andl $262128, %r9d
    movl $64, %eax
wk_look__first:
    cmpl %r10d, 58265740(%r14,%r9)
    jne wk_look__first_take
    cmpq %rdx, 58265728(%r14,%r9)
    je wk_look__first_found
    movl 58265732(%r14,%r9), %r11d
    addl $65535, %r11d
    subl %esi, %r11d
    shrl $16, %r11d
    jne wk_look__first_take
    addl $16, %r9d
    andl $262128, %r9d
    subl $1, %eax
    jne wk_look__first
    movl %esi, 3896(%r14)
    addl $1, 3904(%r14)
wk_look__tree:
    pushq %rcx
    pushq %rdi
    movabsq $7248805888, %r11
    addq %r14, %r11
    movq %r8, %rdi
    shrq $48, %rdi
    leaq -134744064(%r11,%rdi,8), %rdi
    movl $46, %ecx
    movl 3904(%r14), %esi
    cmpl %esi, 4(%rdi)
    je wk_look__at
    movl $0, (%rdi)
    movl %esi, 4(%rdi)
wk_look__at:
    movl (%rdi), %eax
    andl $8388607, %eax
    je wk_look__new
    shlq $4, %rax
    cmpq %rdx, (%r11,%rax)
    jne wk_look__down
    cmpl %r10d, 12(%r11,%rax)
    je wk_look__found
wk_look__down:
    testl %ecx, %ecx
    js wk_look__none
    movq %r8, %r9
    shrq %cl, %r9
    andl $3, %r9d
    leaq (%rax,%r9,4), %r9
    leaq -134219776(%r11,%r9), %rdi
    subl $2, %ecx
    jmp wk_look__at
wk_look__new:
    movl 3908(%r14), %eax
    cmpl %esi, -134219772(%r11)
    je wk_look__index
    movl %eax, -134219776(%r11)
    movl %esi, -134219772(%r11)
wk_look__index:
    addl $1, %eax
    je wk_look__none
    movl %eax, 3908(%r14)
    subl -134219776(%r11), %eax
    cmpl $524287, %eax
    ja wk_look__none
    movl %eax, (%rdi)
    andl $8388607, %eax
    shlq $4, %rax
    movq $0, -134219776(%r11,%rax)
    movq $0, -134219768(%r11,%rax)
    shrq $3, %rax
    leaq 871235584(%rax), %rcx
    popq %rdi
    popq %rax
    jmp wk_look__take
wk_look__found:
    movl 8(%r11,%rax), %eax
    popq %rdi
    popq %rcx
    retq
wk_look__take:
    shlq $32, %r10
    movq %rdx, 278921216(%r14,%rcx,8)
    movq %r10, 278921224(%r14,%rcx,8)
    xorl %eax, %eax
    retq
wk_look__first_take:
    movl $64, %r11d
    subl %eax, %r11d
    shrl $4, %r11d
    addl %r11d, 3908(%r14)
    jae wk_look__first_free
    movl $-1, 3908(%r14)
wk_look__first_free:
    shrq $3, %r9
    leaq -27581936(%r9), %rcx
    jmp wk_look__take
wk_look__first_found:
    movl $64, %r11d
    subl %eax, %r11d
    shrl $4, %r11d
    je wk_look__first_short
    addl %r11d, 3908(%r14)
    jb wk_look__first_spent
    cmpl $8388607, 3908(%r14)
    ja wk_look__first_spent
wk_look__first_short:
    movl 58265736(%r14,%r9), %eax
    retq
wk_look__first_spent:
    movl $-1, 3908(%r14)
    xorl %eax, %eax
    retq
wk_look__none:
    movl $-1, 3908(%r14)
    popq %rdi
    popq %rcx
    xorl %eax, %eax
    retq
.size wk_look, .-wk_look
.globl wk_clear
.type wk_clear, @function
wk_clear:
    cmpq $0, 3944(%r14)
    je wk_clear__aside
    movq $1, 3944(%r14)
wk_clear__aside:
    movl $0, 3896(%r14)
    addl $1, 3900(%r14)
    jae inst_rev_n_clear
    jmp cl_exhausted
.size wk_clear, .-wk_clear
.globl wk_own_full
.type wk_own_full, @function
wk_own_full:
    movq 3920(%r14), %rsp
    movq $0, 3920(%r14)
    retq
    movabsq $0, %rax
    movabsq $0, %rax
    retq
    retq
    retq
    retq
.size wk_own_full, .-wk_own_full
