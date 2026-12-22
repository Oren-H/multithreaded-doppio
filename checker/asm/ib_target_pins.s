# @function ib_target_pins

    .text
    .globl ib_target_pins
    .type ib_target_pins, @function
ib_target_pins:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $40, %rsp
    movq %rdi, %rbx
    movq 944(%r14), %rax
    movq %rax, 16(%rsp)
    movq 64(%rbx), %r12
    movl 8(%rbx), %ebp
ib_target_pins__lps:
    testl %ebp, %ebp
    je ib_target_pins__lpsend
    movq 24(%r12), %rdi
    movl 0(%rdi), %esi
    addq $4, %rdi
    testl $1, 24(%rbx)
    je ib_target_pins__lpscmp
    testl %esi, %esi
    je cl_reject
    movl 0(%rdi), %eax
    cmpl 16(%rbx), %eax
    jne cl_reject
    addq $4, %rdi
    subl $1, %esi
ib_target_pins__lpscmp:
    movq 32(%rbx), %rdx
    movl 0(%rdx), %ecx
    addq $4, %rdx
    callq lps_eq
    testl %eax, %eax
    je cl_reject
    addq $48, %r12
    subl $1, %ebp
    jmp ib_target_pins__lps
ib_target_pins__lpsend:
    movq 64(%rbx), %r12
    movl 8(%rbx), %ebp
ib_target_pins__res:
    testl %ebp, %ebp
    je ib_target_pins__resend
    movl 0(%r12), %eax
    cmpl 8204(%r14), %eax
    je cl_reject
    cmpl 8208(%r14), %eax
    je cl_reject
    cmpl 8212(%r14), %eax
    je cl_reject
    cmpl 8256(%r14), %eax
    je cl_reject
    cmpl 8260(%r14), %eax
    je cl_reject
    cmpl 8264(%r14), %eax
    je cl_reject
    cmpl 8268(%r14), %eax
    je cl_reject
    cmpl 8272(%r14), %eax
    je cl_reject
    cmpl 8592(%r14), %eax
    je cl_reject
    cmpl 8568(%r14), %eax
    je cl_reject
    cmpl 8572(%r14), %eax
    je cl_reject
    cmpl 8576(%r14), %eax
    je cl_reject
    cmpl 8580(%r14), %eax
    je cl_reject
    cmpl 8584(%r14), %eax
    je cl_reject
    cmpl 8588(%r14), %eax
    je cl_reject
    cmpl 8596(%r14), %eax
    je cl_reject
    cmpl 8600(%r14), %eax
    je cl_reject
    cmpl 8280(%r14), %eax
    je cl_reject
    cmpl 8300(%r14), %eax
    je cl_reject
    cmpl 8304(%r14), %eax
    je cl_reject
    cmpl 8308(%r14), %eax
    je cl_reject
    cmpl 8312(%r14), %eax
    je cl_reject
    cmpl 8316(%r14), %eax
    je cl_reject
    cmpl 8320(%r14), %eax
    je cl_reject
    cmpl 8324(%r14), %eax
    je cl_reject
    cmpl 8328(%r14), %eax
    je cl_reject
    cmpl 8332(%r14), %eax
    je cl_reject
    cmpl 8336(%r14), %eax
    je cl_reject
    cmpl 8340(%r14), %eax
    je cl_reject
    cmpl 8344(%r14), %eax
    je cl_reject
    cmpl 8348(%r14), %eax
    je cl_reject
    cmpl 8352(%r14), %eax
    je cl_reject
    cmpl 8356(%r14), %eax
    je cl_reject
    cmpl 8360(%r14), %eax
    je cl_reject
    cmpl 8364(%r14), %eax
    je cl_reject
    cmpl 8368(%r14), %eax
    je cl_reject
    addq $48, %r12
    subl $1, %ebp
    jmp ib_target_pins__res
ib_target_pins__resend:
    movl 0(%rbx), %edi
    shlq $2, %rdi
    callq ib_alloc
    movq %rax, 24(%rsp)
    movq 48(%rbx), %r12
    xorl %ebp, %ebp
ib_target_pins__want:
    cmpl 0(%rbx), %ebp
    jae ib_target_pins__wantend
    movl $0x00636572, 0(%rsp)
    movq %rsp, %rdi
    movl $3, %esi
    callq st_intern_str
    movl 0(%r12), %edi
    movq %rax, %rsi
    callq st_mk_nstr
    movq 24(%rsp), %rcx
    movl %eax, 0(%rcx,%rbp,4)
    addq $40, %r12
    addl $1, %ebp
    jmp ib_target_pins__want
ib_target_pins__wantend:
    movq 64(%rbx), %rsi
    movl 8(%rbx), %ecx
    movl 0(%rbx), %edx
    xorl %eax, %eax
ib_target_pins__ownn:
    testl %ecx, %ecx
    je ib_target_pins__ownnend
    cmpl %edx, 16(%rsi)
    jae ib_target_pins__ownnext
    addl $1, %eax
ib_target_pins__ownnext:
    addq $48, %rsi
    subl $1, %ecx
    jmp ib_target_pins__ownn
ib_target_pins__ownnend:
    cmpl %edx, %eax
    jne cl_reject
    movq 24(%rsp), %rdi
    xorl %r8d, %r8d
ib_target_pins__wantall:
    cmpl %edx, %r8d
    jae ib_target_pins__wantallend
    movl 0(%rdi,%r8,4), %eax
    movq 64(%rbx), %rsi
    movl 8(%rbx), %ecx
ib_target_pins__wantscan:
    testl %ecx, %ecx
    je cl_reject
    cmpl %edx, 16(%rsi)
    jae ib_target_pins__wantscannext
    cmpl 0(%rsi), %eax
    je ib_target_pins__wantfound
ib_target_pins__wantscannext:
    addq $48, %rsi
    subl $1, %ecx
    jmp ib_target_pins__wantscan
ib_target_pins__wantfound:
    addl $1, %r8d
    jmp ib_target_pins__wantall
ib_target_pins__wantallend:
    movq 64(%rbx), %rsi
    movl 8(%rbx), %ecx
ib_target_pins__gotall:
    testl %ecx, %ecx
    je ib_target_pins__gotallend
    cmpl %edx, 16(%rsi)
    jae ib_target_pins__gotnext
    movl 0(%rsi), %eax
    xorl %r8d, %r8d
ib_target_pins__gotscan:
    cmpl %edx, %r8d
    jae cl_reject
    cmpl 0(%rdi,%r8,4), %eax
    je ib_target_pins__gotnext
    addl $1, %r8d
    jmp ib_target_pins__gotscan
ib_target_pins__gotnext:
    addq $48, %rsi
    subl $1, %ecx
    jmp ib_target_pins__gotall
ib_target_pins__gotallend:
    movl 0(%rbx), %eax
    testl %eax, %eax
    jne ib_target_pins__n0mem
    callq st_mk_nanon
    jmp ib_target_pins__n0done
ib_target_pins__n0mem:
    movq 48(%rbx), %rax
    movl 0(%rax), %eax
ib_target_pins__n0done:
    movl %eax, 32(%rsp)
    movl 8(%rbx), %r13d
    subl 0(%rbx), %r13d
    movl %r13d, %edi
    shlq $2, %rdi
    callq ib_alloc
    movq %rax, 24(%rsp)
    xorl %ebp, %ebp
ib_target_pins__mk:
    cmpl %r13d, %ebp
    jae ib_target_pins__mkend
    leal 1(%rbp), %eax
    leaq 16(%rsp), %rdi
    movl $10, %ecx
ib_target_pins__dig:
    xorl %edx, %edx
    divl %ecx
    addl $48, %edx
    subq $1, %rdi
    movb %dl, 0(%rdi)
    testl %eax, %eax
    jne ib_target_pins__dig
    subq $4, %rdi
    movl $0x5f636572, 0(%rdi)
    leaq 16(%rsp), %rsi
    subq %rdi, %rsi
    callq st_intern_str
    movl 32(%rsp), %edi
    movq %rax, %rsi
    callq st_mk_nstr
    movq 24(%rsp), %rcx
    movl %eax, 0(%rcx,%rbp,4)
    addl $1, %ebp
    jmp ib_target_pins__mk
ib_target_pins__mkend:
    movq 24(%rsp), %rdi
    movl 0(%rbx), %edx
    xorl %r8d, %r8d
ib_target_pins__auxall:
    cmpl %r13d, %r8d
    jae ib_target_pins__auxallend
    movl 0(%rdi,%r8,4), %eax
    movq 64(%rbx), %rsi
    movl 8(%rbx), %ecx
ib_target_pins__auxscan:
    testl %ecx, %ecx
    je cl_reject
    cmpl %edx, 16(%rsi)
    jb ib_target_pins__auxscannext
    cmpl 0(%rsi), %eax
    je ib_target_pins__auxfound
ib_target_pins__auxscannext:
    addq $48, %rsi
    subl $1, %ecx
    jmp ib_target_pins__auxscan
ib_target_pins__auxfound:
    addl $1, %r8d
    jmp ib_target_pins__auxall
ib_target_pins__auxallend:
    movq 64(%rbx), %rsi
    movl 8(%rbx), %ecx
ib_target_pins__gaall:
    testl %ecx, %ecx
    je ib_target_pins__gaallend
    cmpl %edx, 16(%rsi)
    jb ib_target_pins__ganext
    movl 0(%rsi), %eax
    xorl %r8d, %r8d
ib_target_pins__gascan:
    cmpl %r13d, %r8d
    jae cl_reject
    cmpl 0(%rdi,%r8,4), %eax
    je ib_target_pins__ganext
    addl $1, %r8d
    jmp ib_target_pins__gascan
ib_target_pins__ganext:
    addq $48, %rsi
    subl $1, %ecx
    jmp ib_target_pins__gaall
ib_target_pins__gaallend:
    movl 8(%rbx), %edi
    shlq $2, %rdi
    callq ib_alloc
    movq 64(%rbx), %rsi
    movl 8(%rbx), %ecx
    xorl %r8d, %r8d
ib_target_pins__nd:
    cmpl %ecx, %r8d
    jae ib_target_pins__ndend
    movl 0(%rsi), %edx
    movl %edx, 0(%rax,%r8,4)
    addq $48, %rsi
    addl $1, %r8d
    jmp ib_target_pins__nd
ib_target_pins__ndend:
    movq %rax, %rdi
    movl %ecx, %esi
    callq ib_name_nodup
    testl %eax, %eax
    je cl_reject
    movq 40(%rbx), %rsi
    movq 0(%rsi), %rax
    movzwl %ax, %r8d
    cmpl 0(%rbx), %r8d
    jne cl_reject
    movq %rax, %rdx
    shrq $32, %rdx
    movzwl %dx, %edx
    cmpl 8(%rbx), %edx
    jne cl_reject
    shrq $16, %rax
    movzwl %ax, %r9d
    cmpl 4(%rbx), %r9d
    jne cl_reject
    imulq $4, %r8, %r8
    leaq 8(%rsi,%r8,8), %rsi
    movq 56(%rbx), %rdi
    movl $4, %r10d
    shlq $3, %r10
    xorl %ecx, %ecx
ib_target_pins__ctor:
    cmpl %r9d, %ecx
    jae ib_target_pins__ctorend
    movl 0(%rdi), %eax
    cmpl 8(%rsi), %eax
    jne cl_reject
    addq $24, %rdi
    addq %r10, %rsi
    addl $1, %ecx
    jmp ib_target_pins__ctor
ib_target_pins__ctorend:
    movq 16(%rsp), %rax
    movq %rax, 944(%r14)
    addq $40, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
    .size ib_target_pins, .-ib_target_pins
