# @function asks_inst_lr asks_const_val asks_const_inst asks_unfold asks_wm_lv asks_inst1_m asks_infer asks_case_at asks_range_m asks_range_big asks_range_c asks_range_mc asks_get asks_seen asks_seen_by
.text
.globl asks_inst_lr
.type asks_inst_lr, @function
asks_inst_lr:
    addq $1, 3768(%r14)
    jmp inst_lr
.size asks_inst_lr, .-asks_inst_lr
.globl asks_const_val
.type asks_const_val, @function
asks_const_val:
    addq $1, 3768(%r14)
    jmp const_val_at
.size asks_const_val, .-asks_const_val
.globl asks_const_inst
.type asks_const_inst, @function
asks_const_inst:
    addq $1, 3768(%r14)
    jmp const_inst_at
.size asks_const_inst, .-asks_const_inst
.globl asks_unfold
.type asks_unfold, @function
asks_unfold:
    addq $1, 3768(%r14)
    jmp unfold_def
.size asks_unfold, .-asks_unfold
.globl asks_inst1_m
.type asks_inst1_m, @function
asks_inst1_m:
    addq $1, 3768(%r14)
    jmp inst1_m
.size asks_inst1_m, .-asks_inst1_m
.globl asks_infer
.type asks_infer, @function
asks_infer:
    addq $1, 3768(%r14)
    jmp infer
.size asks_infer, .-asks_infer
.globl asks_case_at
.type asks_case_at, @function
asks_case_at:
    addq $1, 3768(%r14)
    jmp iota_case_at
.size asks_case_at, .-asks_case_at
.globl asks_range_m
.type asks_range_m, @function
asks_range_m:
    addq $1, 3768(%r14)
    jmp inst_rev_range_m
.size asks_range_m, .-asks_range_m
.globl asks_range_big
.type asks_range_big, @function
asks_range_big:
    addq $1, 3768(%r14)
    jmp inst_rev_range_c
.size asks_range_big, .-asks_range_big
.globl asks_range_c
.type asks_range_c, @function
asks_range_c:
    cmpb $240, 1(%r15,%rdi,4)
    jb inst_rev_range_c
    addq $1, 3768(%r14)
    jmp inst_rev_range_c
.size asks_range_c, .-asks_range_c
.globl asks_range_mc
.type asks_range_mc, @function
asks_range_mc:
    cmpb $240, 1(%r15,%rdi,4)
    jb inst_rev_range_m
    addq $1, 3768(%r14)
    jmp inst_rev_range_m
.size asks_range_mc, .-asks_range_mc
.globl asks_get
.type asks_get, @function
asks_get:
    subq $8, %rsp
    callq kr_x_get
    addq $8, %rsp
    testl %eax, %eax
    je asks_get__none
    addq $1, 3768(%r14)
asks_get__none:
    retq
.size asks_get, .-asks_get
.globl asks_wm_lv
.type asks_wm_lv, @function
asks_wm_lv:
    addq $1, 3768(%r14)
    movl 8(%r15,%rsi,4), %r11d
    movl 16(%r15,%r11,4), %eax
    movq 1248(%r14), %r8
    leaq (%r8,%rax,8), %r9
    movl 12(%r9), %eax
    movl %edi, %ecx
    movl 12(%r15,%rsi,4), %edx
    leaq 16(%r15,%rdx,4), %rsi
    leaq 4(%r8,%rax,8), %rdi
    movl (%r8,%rax,8), %edx
    jmp inst_lparams_x
.size asks_wm_lv, .-asks_wm_lv
.globl asks_seen
.type asks_seen, @function
asks_seen:
    testl $1024, 0(%r15,%rdi,4)
    jne asks_seen__two
    leaq 15360(,%rdi,4), %rax
    andq 560(%r14), %rax
    movq 880(%r14), %r8
asks_seen__probe:
    movq (%r8,%rax), %rcx
    testq %rcx, %rcx
    je asks_seen__new
    cmpl %edi, %ecx
    je asks_seen__hit
    addq $8, %rax
    testb $127, %al
    jne asks_seen__probe
    subq $8, %rsp
    callq kr_far_x
    addq $8, %rsp
    jmp asks_seen__probe
asks_seen__hit:
    shrq $32, %rcx
    shlq $5, %rcx
    addq 888(%r14), %rcx
    movl 28(%rcx), %eax
    movl $1, 28(%rcx)
    cmpl $1, %eax
    jne asks_seen__moved
    retq
asks_seen__moved:
    addq $1, 3768(%r14)
    retq
asks_seen__new:
    movq 576(%r14), %rcx
    cmpq 584(%r14), %rcx
    jae asks_seen__two
    movq 552(%r14), %r10
    cmpq 2152(%r14), %r10
    jae asks_seen__two
    addq $1, 576(%r14)
    addq $1, 552(%r14)
    addq $1, 3768(%r14)
    movq %r10, %rsi
    shlq $32, %rsi
    orq %rdi, %rsi
    movq %rsi, (%r8,%rax)
    shlq $5, %r10
    addq 888(%r14), %r10
    movq $0, (%r10)
    movq $0, 8(%r10)
    movq $0, 16(%r10)
    movq $0, 24(%r10)
    movl $1, 28(%r10)
    xorl %eax, %eax
    retq
asks_seen__two:
    movl $2, %eax
    retq
.size asks_seen, .-asks_seen
.globl asks_seen_by
.type asks_seen_by, @function
asks_seen_by:
    leal 3(%rsi), %r11d
    testl $1024, 0(%r15,%rdi,4)
    jne asks_seen_by__two
    leaq 15360(,%rdi,4), %rax
    andq 560(%r14), %rax
    movq 880(%r14), %r8
asks_seen_by__probe:
    movq (%r8,%rax), %rcx
    testq %rcx, %rcx
    je asks_seen_by__new
    cmpl %edi, %ecx
    je asks_seen_by__hit
    addq $8, %rax
    testb $127, %al
    jne asks_seen_by__probe
    subq $8, %rsp
    callq kr_far_x
    addq $8, %rsp
    jmp asks_seen_by__probe
asks_seen_by__hit:
    shrq $32, %rcx
    shlq $5, %rcx
    addq 888(%r14), %rcx
    cmpl $0, (%rcx)
    jne asks_seen_by__two
    movl 28(%rcx), %eax
    testl %eax, %eax
    je asks_seen_by__first
    cmpl %r11d, %eax
    jne asks_seen_by__two
    movl $1, %eax
    retq
asks_seen_by__first:
    movl %r11d, 28(%rcx)
    addq $1, 3768(%r14)
    retq
asks_seen_by__new:
    movq 576(%r14), %rcx
    cmpq 584(%r14), %rcx
    jae asks_seen_by__two
    movq 552(%r14), %r10
    cmpq 2152(%r14), %r10
    jae asks_seen_by__two
    addq $1, 576(%r14)
    addq $1, 552(%r14)
    addq $1, 3768(%r14)
    movq %r10, %rsi
    shlq $32, %rsi
    orq %rdi, %rsi
    movq %rsi, (%r8,%rax)
    shlq $5, %r10
    addq 888(%r14), %r10
    movq $0, (%r10)
    movq $0, 8(%r10)
    movq $0, 16(%r10)
    movq $0, 24(%r10)
    movl %r11d, 28(%r10)
    xorl %eax, %eax
    retq
asks_seen_by__two:
    movl $2, %eax
    retq
.size asks_seen_by, .-asks_seen_by
