# @function ps_id

        .text
        .globl  ps_id
        .type   ps_id, @function
ps_id:
        movq    (%rdi), %rax
        movabsq $3472328296227680304, %rcx
        xorq    %rcx, %rax
        movabsq $8536140394893047414, %rdx
        addq    %rax, %rdx
        orq     %rax, %rdx
        movabsq $-9187201950435737472, %rcx
        andq    %rcx, %rdx
        je      ps_id__rd_long
        bswapq  %rdx
        bsrq    %rdx, %rcx
        xorl    $63, %ecx
        je      ps_id__rd_nodigit
        testb   %al, %al
        je      ps_id__rd_zero
        movl    %ecx, %edx
        shrl    $3, %edx
        addq    %rdi, %rdx
        negl    %ecx
        shlq    %cl, %rax
        imulq   $2561, %rax, %rax
        shrq    $8, %rax
        movabsq $71777214294589695, %rcx
        andq    %rcx, %rax
        imulq   $6553601, %rax, %rax
        shrq    $16, %rax
        movabsq $281470681808895, %rcx
        andq    %rcx, %rax
        movabsq $42949672960001, %rcx
        imulq   %rcx, %rax
        shrq    $32, %rax
ps_id__val:
        cmpl    $0, 3696(%r14)
        jne     ps_id__gap
        movzbl  %sil, %ecx
        cmpq    1040(%r14,%rcx,8), %rax
        ja      ps_id__above
        retq
ps_id__rd_zero:
        cmpl    $8, %ecx
        jne     cl_reject
        xorl    %eax, %eax
        leaq    1(%rdi), %rdx
        jmp     ps_id__val
ps_id__rd_nodigit:
        cmpw    $29, %ax
        jne     cl_reject
        movzbl  2(%rdi), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     cl_reject
        xorl    %eax, %eax
        leaq    2(%rdi), %rdx
        jmp     ps_id__val
ps_id__rd_long:
        testb   %al, %al
        je      cl_reject
        imulq   $2561, %rax, %rax
        shrq    $8, %rax
        movabsq $71777214294589695, %rcx
        andq    %rcx, %rax
        imulq   $6553601, %rax, %rax
        shrq    $16, %rax
        movabsq $281470681808895, %rcx
        andq    %rcx, %rax
        movabsq $42949672960001, %rcx
        imulq   %rcx, %rax
        shrq    $32, %rax
        leaq    8(%rdi), %rdx
        jmp     ps_id__rd_test
ps_id__rd_body:
        leaq    (%rax,%rax,4), %rax
        leaq    (%rcx,%rax,2), %rax
        addq    $1, %rdx
ps_id__rd_test:
        movzbl  (%rdx), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     ps_id__rd_body
        movq    %rdx, %rcx
        subq    %rdi, %rcx
        cmpq    $19, %rcx
        ja      ps_id__long
        jmp     ps_id__val
ps_id__gap:
        movzbl  %sil, %ecx
        cmpq    3768(%r14,%rcx,8), %rax
        jae     ps_id__far
        retq
ps_id__above:
        testl   $256, %esi
        jne     ps_id__far
ps_id__free0:
        movq    1040(%r14,%rcx,8), %rax
        retq
ps_id__long:
        movl    %esi, %ecx
        orl     $8, %ecx
        cmpl    $0, 3696(%r14)
        jne     ps_id__far8
        testl   $256, %esi
        jne     ps_id__far8
        andl    $3, %ecx
        jmp     ps_id__free0
ps_id__far:
        movl    %esi, %ecx
ps_id__far8:
        pushq   %r8
        pushq   %r9
        pushq   %r10
        pushq   %r11
        cmpl    $0, 3696(%r14)
        jne     ps_id__in
        movl    $1, 3696(%r14)
        cmpq    $0, 3720(%r14)
        jne     ps_id__list
        pushq   %rcx
        callq   msk_off
        popq    %rcx
        jmp     ps_id__setf
ps_id__list:
        movq    1048(%r14), %r8
        movq    1056(%r14), %r9
        movq    1064(%r14), %r10
ps_id__setf:
        movq    %r8, 3776(%r14)
        movq    %r9, 3784(%r14)
        movq    %r10, 3792(%r14)
ps_id__in:
        movl    %ecx, %r8d
        andl    $3, %ecx
        testl   $8, %r8d
        jne     ps_id__lkey
        cmpq    3768(%r14,%rcx,8), %rax
        jb      ps_id__out
        movl    %ecx, %r9d
        leaq    (%rax,%r9), %r10
        movq    %r10, %r11
        shrq    $32, %r11
        xorq    %r11, %r10
        movabsq $11400714819323198485, %r11
        imulq   %r11, %r10
        shrq    $32, %r10
ps_id__look:
        andq    3720(%r14), %r10
        movq    %r10, %r11
        shlq    $4, %r11
        addq    3736(%r14), %r11
        movq    8(%r11), %rcx
        testq   %rcx, %rcx
        je      ps_id__none
        cmpl    %r9d, %ecx
        jne     ps_id__next
        cmpq    %rax, (%r11)
        je      ps_id__hit
ps_id__next:
        addq    $1, %r10
        jmp     ps_id__look
ps_id__hit:
        shrq    $32, %rcx
        movq    %rcx, %rax
ps_id__out:
        popq    %r11
        popq    %r10
        popq    %r9
        popq    %r8
        retq
ps_id__none:
        movl    %r8d, %ecx
        andl    $3, %ecx
        movq    3768(%r14,%rcx,8), %r10
        addq    3792(%r14,%rcx,8), %r10
        testl   $256, %r8d
        je      ps_id__free
        cmpq    1072(%r14), %r10
        jae     ps_id__free
        subq    $1, 3728(%r14)
        jb      cl_decline
        addq    $1, 3792(%r14,%rcx,8)
        movq    %rax, (%r11)
        movq    %r10, %rcx
        shlq    $32, %rcx
        orq     %r9, %rcx
        movq    %rcx, 8(%r11)
ps_id__free:
        movq    %r10, %rax
        jmp     ps_id__out
ps_id__lkey:
        movq    %rdx, %r9
        subq    %rdi, %r9
        cmpq    $536870911, %r9
        ja      cl_decline
        leaq    4(%rcx,%r9,8), %r9
        movq    %r9, %r10
        movq    %rdi, %r11
ps_id__lh:
        imulq   $1821285621, %r10, %r10
        movzbl  (%r11), %ecx
        addq    %rcx, %r10
        addq    $1, %r11
        cmpq    %rdx, %r11
        jne     ps_id__lh
        movabsq $11400714819323198485, %r11
        imulq   %r11, %r10
        shrq    $32, %r10
ps_id__llook:
        movq    %rdi, %rax
        andq    3720(%r14), %r10
        movq    %r10, %r11
        shlq    $4, %r11
        addq    3736(%r14), %r11
        movq    8(%r11), %rcx
        testq   %rcx, %rcx
        je      ps_id__none
        cmpl    %r9d, %ecx
        jne     ps_id__lnext
        movq    (%r11), %rcx
        pushq   %r8
ps_id__lc:
        movzbl  (%rax), %r8d
        cmpb    %r8b, (%rcx)
        jne     ps_id__ldiff
        addq    $1, %rax
        addq    $1, %rcx
        cmpq    %rdx, %rax
        jne     ps_id__lc
        popq    %r8
        movq    8(%r11), %rcx
        jmp     ps_id__hit
ps_id__ldiff:
        popq    %r8
ps_id__lnext:
        addq    $1, %r10
        jmp     ps_id__llook
    xorl %eax, %eax
    xorl %eax, %eax
        .size   ps_id, .-ps_id
