# @function inst_rev_go_q inst_rev_go_r inst_lr_go_t inst_lr_go_s
.text
.globl inst_rev_go_q
.type inst_rev_go_q, @function
inst_rev_go_q:
    cmpb $5, 0(%r15,%rdi,4)
    jne inst_rev_go_n
    cmpb $240, 1(%r15,%rdi,4)
    jb inst_rev_go_r
    cmpq 96(%r14), %rsp
    jb inst_rev_go_n
    pushq %rbx
    movq %rdi, %rbx
    movl 4(%r15,%rdi,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_q__app_fc
    callq inst_rev_go_n
inst_rev_go_q__app_fw:
    movl 8(%r15,%rbx,4), %edi
    movl %eax, %ebx
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_q__app_ac
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_go_q__app_av
    callq inst_rev_go_n
inst_rev_go_q__app_a:
    imulq $1073741824, %rax, %rcx
    cmpl %ebx, %eax
    cmovbl %ebx, %eax
    leaq (%rbx,%rcx,4), %r9
    leaq 3(%rax), %rax
    cmpq 72(%r14), %rax
    je inst_rev_go_q__nnew
    cmpq %r9, 4(%r15,%rax,4)
    je inst_rev_go_q__nbeh
inst_rev_go_q__ntab:
    movabsq $21474836484, %rax
    imulq %r9, %rax
    mulq 2320(%r14)
    movq 128(%r14), %r8
    movl (%r8,%rdx,4), %eax
    cmpq %r9, 4(%r15,%rax,4)
    je inst_rev_go_q__out
    callq st_mk_app_swk
inst_rev_go_q__out:
    popq %rbx
    retq
inst_rev_go_q__nbeh:
    cmpb $5, -12(%r15,%rax,4)
    jne inst_rev_go_q__nbeho
inst_rev_go_q__nbehk:
    cmpb $5, 0(%r15,%rax,4)
    jne inst_rev_go_q__ntab
    popq %rbx
    retq
    retq
inst_rev_go_q__nbeho:
    movzbl -12(%r15,%rax,4), %ecx
    subl $6, %ecx
    cmpl $1, %ecx
    ja inst_rev_go_q__ntab
    jmp inst_rev_go_q__nbehk
inst_rev_go_q__nnew:
    movl 0(%r15,%rbx,4), %esi
    shrq $30, %rcx
    movl 0(%r15,%rcx,4), %r10d
    movl %esi, %edx
    orl %r10d, %edx
    andl $3840, %edx
    movl %esi, %r11d
    cmpl %r10d, %esi
    cmovbl %r10d, %r11d
    cmpw %r10w, %si
    cmovbl %r10d, %esi
    andl $61440, %esi
    addw $4096, %si
    cmovbl 2360(%r14), %esi
    leal 5(%rdx,%rsi), %edx
    movw %dx, %r11w
    cmpq 88(%r14), %rax
    ja cl_exhausted
    addq $3, 72(%r14)
    movl %r11d, 0(%r15,%rax,4)
    movq %r9, 4(%r15,%rax,4)
    popq %rbx
    retq
    retq
    retq
inst_rev_go_q__app_fc:
    xchgq %rbx, %rdi
    movl 8(%r15,%rdi,4), %edi
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_go_q__app_av
    callq inst_rev_go_n
    jmp inst_rev_go_q__app_a
inst_rev_go_q__app_ac:
    movl %edi, %eax
    jmp inst_rev_go_q__app_a
inst_rev_go_q__app_av:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_rev_go_q__app_a
.size inst_rev_go_q, .-inst_rev_go_q
.globl inst_rev_go_r
.type inst_rev_go_r, @function
inst_rev_go_r:
    cmpb $5, 0(%r15,%rdi,4)
    jne inst_rev_go_b
    pushq %rbx
    movq %rdi, %rbx
    movl 4(%r15,%rdi,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_r__app_fc
    callq inst_rev_go_b
inst_rev_go_r__app_fw:
    movl 8(%r15,%rbx,4), %edi
    movl %eax, %ebx
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_r__app_ac
    cmpb $1, 0(%r15,%rdi,4)
    jne inst_rev_go_r__app_call
inst_rev_go_r__app_av:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
inst_rev_go_r__app_a:
    imulq $1073741824, %rax, %rcx
    cmpl %ebx, %eax
    cmovbl %ebx, %eax
    leaq (%rbx,%rcx,4), %r9
    leaq 3(%rax), %rax
    cmpq 72(%r14), %rax
    je inst_rev_go_r__nnew
    cmpq %r9, 4(%r15,%rax,4)
    je inst_rev_go_r__nbeh
inst_rev_go_r__ntab:
    movabsq $21474836484, %rax
    imulq %r9, %rax
    mulq 2320(%r14)
    movq 128(%r14), %r8
    movl (%r8,%rdx,4), %eax
    cmpq %r9, 4(%r15,%rax,4)
    je inst_rev_go_r__out
    callq st_mk_app_swk
inst_rev_go_r__out:
    popq %rbx
    retq
inst_rev_go_r__nbeh:
    cmpb $5, -12(%r15,%rax,4)
    jne inst_rev_go_r__nbeho
inst_rev_go_r__nbehk:
    cmpb $5, 0(%r15,%rax,4)
    jne inst_rev_go_r__ntab
    popq %rbx
    retq
    retq
inst_rev_go_r__nbeho:
    movzbl -12(%r15,%rax,4), %ecx
    subl $6, %ecx
    cmpl $1, %ecx
    ja inst_rev_go_r__ntab
    jmp inst_rev_go_r__nbehk
inst_rev_go_r__nnew:
    movl 0(%r15,%rbx,4), %esi
    shrq $30, %rcx
    movl 0(%r15,%rcx,4), %r10d
    movl %esi, %edx
    orl %r10d, %edx
    andl $3840, %edx
    movl %esi, %r11d
    cmpl %r10d, %esi
    cmovbl %r10d, %r11d
    cmpw %r10w, %si
    cmovbl %r10d, %esi
    andl $61440, %esi
    addw $4096, %si
    cmovbl 2360(%r14), %esi
    leal 5(%rdx,%rsi), %edx
    movw %dx, %r11w
    cmpq 88(%r14), %rax
    ja cl_exhausted
    addq $3, 72(%r14)
    movl %r11d, 0(%r15,%rax,4)
    movq %r9, 4(%r15,%rax,4)
    popq %rbx
    retq
    retq
    retq
inst_rev_go_r__app_fc:
    xchgq %rbx, %rdi
    movl 8(%r15,%rdi,4), %edi
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_go_r__app_av
inst_rev_go_r__app_call:
    callq inst_rev_go_b
    jmp inst_rev_go_r__app_a
inst_rev_go_r__app_ac:
    movl %edi, %eax
    jmp inst_rev_go_r__app_a
.size inst_rev_go_r, .-inst_rev_go_r
.globl inst_lr_go_t
.type inst_lr_go_t, @function
inst_lr_go_t:
    cmpb $5, 0(%r15,%rdi,4)
    jne inst_lr_go
    cmpb $240, 1(%r15,%rdi,4)
    jb inst_lr_go_s
    cmpq 96(%r14), %rsp
    jb inst_lr_go
    pushq %rbx
    movq %rdi, %rbx
    movl 4(%r15,%rdi,4), %edi
    testl $512, (%r15,%rdi,4)
    je inst_lr_go_t__fn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_t__fl
    callq inst_lr_go
inst_lr_go_t__fw:
    movl 8(%r15,%rbx,4), %edi
    movl %eax, %ebx
    testl $512, (%r15,%rdi,4)
    je inst_lr_go_t__an
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_t__al
    callq inst_lr_go
inst_lr_go_t__app:
    imulq $1073741824, %rax, %rcx
    cmpl %ebx, %eax
    cmovbl %ebx, %eax
    leaq (%rbx,%rcx,4), %r9
    leaq 3(%rax), %rax
    cmpq 72(%r14), %rax
    je inst_lr_go_t__nnew
    cmpq %r9, 4(%r15,%rax,4)
    je inst_lr_go_t__nbeh
inst_lr_go_t__ntab:
    movabsq $21474836484, %rax
    imulq %r9, %rax
    mulq 2320(%r14)
    movq 128(%r14), %r8
    movl (%r8,%rdx,4), %eax
    cmpq %r9, 4(%r15,%rax,4)
    je inst_lr_go_t__out
    callq st_mk_app_swk
inst_lr_go_t__out:
    popq %rbx
    retq
inst_lr_go_t__fn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_t__fs
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go_t__fr
inst_lr_go_t__fv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_go_t__fw
inst_lr_go_t__fr:
    callq inst_rev_go_n
    jmp inst_lr_go_t__fw
inst_lr_go_t__fs:
    movl %edi, %eax
    jmp inst_lr_go_t__fw
inst_lr_go_t__fl:
    callq inst_lr_lc
    jmp inst_lr_go_t__fw
inst_lr_go_t__an:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_t__as
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go_t__ar
inst_lr_go_t__av:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_go_t__app
inst_lr_go_t__ar:
    callq inst_rev_go_n
    jmp inst_lr_go_t__app
inst_lr_go_t__as:
    movl %edi, %eax
    jmp inst_lr_go_t__app
inst_lr_go_t__al:
    callq inst_lr_lc
    jmp inst_lr_go_t__app
inst_lr_go_t__nbeh:
    cmpb $5, -12(%r15,%rax,4)
    jne inst_lr_go_t__nbeho
inst_lr_go_t__nbehk:
    cmpb $5, 0(%r15,%rax,4)
    jne inst_lr_go_t__ntab
    popq %rbx
    retq
    retq
inst_lr_go_t__nbeho:
    movzbl -12(%r15,%rax,4), %ecx
    subl $6, %ecx
    cmpl $1, %ecx
    ja inst_lr_go_t__ntab
    jmp inst_lr_go_t__nbehk
inst_lr_go_t__nnew:
    movl 0(%r15,%rbx,4), %esi
    shrq $30, %rcx
    movl 0(%r15,%rcx,4), %r10d
    movl %esi, %edx
    orl %r10d, %edx
    andl $3840, %edx
    movl %esi, %r11d
    cmpl %r10d, %esi
    cmovbl %r10d, %r11d
    cmpw %r10w, %si
    cmovbl %r10d, %esi
    andl $61440, %esi
    addw $4096, %si
    cmovbl 2360(%r14), %esi
    leal 5(%rdx,%rsi), %edx
    movw %dx, %r11w
    cmpq 88(%r14), %rax
    ja cl_exhausted
    addq $3, 72(%r14)
    movl %r11d, 0(%r15,%rax,4)
    movq %r9, 4(%r15,%rax,4)
    popq %rbx
    retq
    retq
.size inst_lr_go_t, .-inst_lr_go_t
.globl inst_lr_go_s
.type inst_lr_go_s, @function
inst_lr_go_s:
    cmpb $5, 0(%r15,%rdi,4)
    jne inst_lr_go_b
    pushq %rbx
    movq %rdi, %rbx
    movl 4(%r15,%rdi,4), %edi
    testl $512, (%r15,%rdi,4)
    je inst_lr_go_s__fn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_s__fl
    callq inst_lr_go_b
inst_lr_go_s__fw:
    movl 8(%r15,%rbx,4), %edi
    movl %eax, %ebx
    testl $512, (%r15,%rdi,4)
    jne inst_lr_go_s__ap
inst_lr_go_s__an:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_s__as
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go_s__ar
inst_lr_go_s__av:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
inst_lr_go_s__app:
    imulq $1073741824, %rax, %rcx
    cmpl %ebx, %eax
    cmovbl %ebx, %eax
    leaq (%rbx,%rcx,4), %r9
    leaq 3(%rax), %rax
    cmpq 72(%r14), %rax
    je inst_lr_go_s__nnew
    cmpq %r9, 4(%r15,%rax,4)
    je inst_lr_go_s__nbeh
inst_lr_go_s__ntab:
    movabsq $21474836484, %rax
    imulq %r9, %rax
    mulq 2320(%r14)
    movq 128(%r14), %r8
    movl (%r8,%rdx,4), %eax
    cmpq %r9, 4(%r15,%rax,4)
    je inst_lr_go_s__out
    callq st_mk_app_swk
inst_lr_go_s__out:
    popq %rbx
    retq
inst_lr_go_s__ar:
    callq inst_rev_go_b
    jmp inst_lr_go_s__app
inst_lr_go_s__fn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_s__fs
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go_s__fr
inst_lr_go_s__fv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_go_s__fw
inst_lr_go_s__fr:
    callq inst_rev_go_b
    jmp inst_lr_go_s__fw
inst_lr_go_s__fs:
    movl %edi, %eax
    jmp inst_lr_go_s__fw
inst_lr_go_s__fl:
    callq inst_lr_lc
    jmp inst_lr_go_s__fw
inst_lr_go_s__ap:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_s__al
    callq inst_lr_go_b
    jmp inst_lr_go_s__app
inst_lr_go_s__as:
    movl %edi, %eax
    jmp inst_lr_go_s__app
inst_lr_go_s__al:
    callq inst_lr_lc
    jmp inst_lr_go_s__app
inst_lr_go_s__nbeh:
    cmpb $5, -12(%r15,%rax,4)
    jne inst_lr_go_s__nbeho
inst_lr_go_s__nbehk:
    cmpb $5, 0(%r15,%rax,4)
    jne inst_lr_go_s__ntab
    popq %rbx
    retq
    retq
inst_lr_go_s__nbeho:
    movzbl -12(%r15,%rax,4), %ecx
    subl $6, %ecx
    cmpl $1, %ecx
    ja inst_lr_go_s__ntab
    jmp inst_lr_go_s__nbehk
inst_lr_go_s__nnew:
    movl 0(%r15,%rbx,4), %esi
    shrq $30, %rcx
    movl 0(%r15,%rcx,4), %r10d
    movl %esi, %edx
    orl %r10d, %edx
    andl $3840, %edx
    movl %esi, %r11d
    cmpl %r10d, %esi
    cmovbl %r10d, %r11d
    cmpw %r10w, %si
    cmovbl %r10d, %esi
    andl $61440, %esi
    addw $4096, %si
    cmovbl 2360(%r14), %esi
    leal 5(%rdx,%rsi), %edx
    movw %dx, %r11w
    cmpq 88(%r14), %rax
    ja cl_exhausted
    addq $3, 72(%r14)
    movl %r11d, 0(%r15,%rax,4)
    movq %r9, 4(%r15,%rax,4)
    popq %rbx
    retq
    retq
.size inst_lr_go_s, .-inst_lr_go_s
