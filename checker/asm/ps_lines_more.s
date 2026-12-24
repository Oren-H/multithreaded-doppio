# @function ps_lines_more
.text
.globl ps_lines_more
.type ps_lines_more, @function
ps_lines_more:
        movabsq $0, %rax
        movabsq $0, %rax
        movabsq $0, %rax
        movabsq $0, %rax
        retq
ps_lines_more__x_prev:
        orl     -536868804(%r8,%r9,4), %ecx
        movl    %ecx, -536868800(%r8,%r9,4)
        cmpq    %rbp, 14(%rdx,%r10)
        jne     ps_lines_more__x_out
        cmpq    %r13, 21(%rdx,%r10,2)
        jne     ps_lines_more__x_out
        movq    29(%rdx,%r10,2), %rax
        cmpq    2425168(%r14), %rax
        jne     ps_lines_more__x_end
        movq    37(%rdx,%r10,2), %rax
        cmpq    2425176(%r14), %rax
        jne     ps_lines_more__x_end_old
        leaq    31(%rdx,%r10,2), %rbx
        movl    %r11d, 16(%r15,%r11,4)
        movl    %esi, 20(%r15,%r11,4)
        movl    0(%r15,%r11,4), %edi
        movl    %edi, %ecx
        movl    0(%r15,%rsi,4), %esi
        orl     %esi, %ecx
        andl    $3840, %ecx
        movl    %edi, %eax
        cmpl    %esi, %edi
        cmovbl  %esi, %eax
        cmpw    %si, %di
        cmovbl  %esi, %edi
        andl    $61440, %edi
        addw    $4096, %di
        cmovbl  2360(%r14), %edi
        leal    5(%rcx,%rdi), %ecx
        movw    %cx, %ax
        movl    %eax, 12(%r15,%r11,4)
        addq    $3, %r11
        movl    %r11d, (%r8,%r9,4)
        addq    $1, %r9
        movq    %r13, %r12
        addq    2425096(%r14), %r13
        cmpq    2425104(%r14), %r13
        jb      ps_lines__x_on
        jmp     ps_lines__x_wrap
        retq
ps_lines_more__x_look:
        movq    %rsi, %r12
        shlq    $32, %r12
        orq     %rdi, %r12
        cmpq    %r12, 16(%r15,%rax,4)
        je      ps_lines_more__x_behind
        movabsq $21474836484, %rax
        imulq   %r12, %rax
        mulq    2320(%r14)
        movq    128(%r14), %rcx
        movl    (%rcx,%rdx,4), %eax
        testl   %eax, %eax
        jne     ps_lines_more__x_other
        addq    $3, %r11
        movl    %r11d, (%rcx,%rdx,4)
        movq    %r12, 4(%r15,%r11,4)
        subq    $1, 152(%r14)
        movl    0(%r15,%rdi,4), %edi
        movl    %edi, %ecx
        movl    0(%r15,%rsi,4), %esi
        orl     %esi, %ecx
        andl    $3840, %ecx
        movl    %edi, %eax
        cmpl    %esi, %edi
        cmovbl  %esi, %eax
        cmpw    %si, %di
        cmovbl  %esi, %edi
        andl    $61440, %edi
        addw    $4096, %di
        cmovbl  2360(%r14), %edi
        leal    5(%rcx,%rdi), %ecx
        movw    %cx, %ax
        movl    %eax, 0(%r15,%r11,4)
        movl    %r11d, (%r8,%r9,4)
        addq    $1, %r9
        movq    %r13, %r12
        addq    2425096(%r14), %r13
        cmpq    2425104(%r14), %r13
        jb      ps_lines__x_on
        jmp     ps_lines__x_wrap
        movl    $0, %eax
        movl    $0, %eax
        xorl    %eax, %eax
        xorl    %eax, %eax
ps_lines_more__z_prev:
        orl     -536868804(%r8,%r9,4), %ecx
        movl    %ecx, -536868800(%r8,%r9,4)
        cmpq    %rbp, 14(%rdx,%r10)
        jne     ps_lines_more__z_out
        cmpq    %r13, 21(%rdx,%r10,2)
        jne     ps_lines_more__z_out
        movq    29(%rdx,%r10,2), %rax
        cmpq    2425168(%r14), %rax
        jne     ps_lines_more__z_end
        movq    37(%rdx,%r10,2), %rax
        cmpq    2425176(%r14), %rax
        jne     ps_lines_more__z_end_old
        leaq    31(%rdx,%r10,2), %rbx
        movl    %r11d, 16(%r15,%r11,4)
        movl    %esi, 20(%r15,%r11,4)
        movl    0(%r15,%r11,4), %edi
        movl    %edi, %ecx
        movl    0(%r15,%rsi,4), %esi
        orl     %esi, %ecx
        andl    $3840, %ecx
        movl    %edi, %eax
        cmpl    %esi, %edi
        cmovbl  %esi, %eax
        cmpw    %si, %di
        cmovbl  %esi, %edi
        andl    $61440, %edi
        addw    $4096, %di
        cmovbl  2360(%r14), %edi
        leal    5(%rcx,%rdi), %ecx
        movw    %cx, %ax
        movl    %eax, 12(%r15,%r11,4)
        addq    $3, %r11
        movl    %r11d, (%r8,%r9,4)
        addq    $1, %r9
        movq    %r13, %r12
        addq    2425096(%r14), %r13
        cmpq    2425104(%r14), %r13
        jb      ps_lines__z_on
        jmp     ps_lines__z_wrap
        retq
ps_lines_more__z_look:
        movq    %rsi, %r12
        shlq    $32, %r12
        orq     %rdi, %r12
        cmpq    %r12, 16(%r15,%rax,4)
        je      ps_lines_more__z_behind
        movabsq $21474836484, %rax
        imulq   %r12, %rax
        mulq    2320(%r14)
        movq    128(%r14), %rcx
        movl    (%rcx,%rdx,4), %eax
        testl   %eax, %eax
        jne     ps_lines_more__z_other
        addq    $3, %r11
        movl    %r11d, (%rcx,%rdx,4)
        movq    %r12, 4(%r15,%r11,4)
        subq    $1, 152(%r14)
        movl    0(%r15,%rdi,4), %edi
        movl    %edi, %ecx
        movl    0(%r15,%rsi,4), %esi
        orl     %esi, %ecx
        andl    $3840, %ecx
        movl    %edi, %eax
        cmpl    %esi, %edi
        cmovbl  %esi, %eax
        cmpw    %si, %di
        cmovbl  %esi, %edi
        andl    $61440, %edi
        addw    $4096, %di
        cmovbl  2360(%r14), %edi
        leal    5(%rcx,%rdi), %ecx
        movw    %cx, %ax
        movl    %eax, 0(%r15,%r11,4)
        movl    %r11d, (%r8,%r9,4)
        addq    $1, %r9
        movq    %r13, %r12
        addq    2425096(%r14), %r13
        cmpq    2425104(%r14), %r13
        jb      ps_lines__z_on
        jmp     ps_lines__z_wrap
        movl    $0, %eax
        movl    $0, %eax
        xorl    %eax, %eax
        xorl    %eax, %eax
ps_lines_more__x_short:
        movq    %rcx, %rdi
        movabsq $3472328296227680304, %rcx
        movq    %rax, %rsi
        xorq    %rcx, %rsi
        cmpb    $48, 14(%rbx)
        je      ps_lines__x_slow
        movabsq $8536140394893047414, %rdx
        addq    %rsi, %rdx
        orq     %rsi, %rdx
        movabsq $-9187201950435737472, %rcx
        andq    %rcx, %rdx
        je      ps_lines__x_slow
        bswapq  %rdx
        bsrq    %rdx, %rcx
        xorl    $63, %ecx
        je      ps_lines__x_slow
        movl    %ecx, %edx
        shrl    $3, %edx
        negl    %ecx
        shlq    %cl, %rsi
        imulq   $2561, %rsi, %rsi
        shrq    $8, %rsi
        movabsq $71777214294589695, %rcx
        andq    %rcx, %rsi
        imulq   $6553601, %rsi, %rsi
        shrq    $16, %rsi
        movabsq $281470681808895, %rcx
        andq    %rcx, %rsi
        movabsq $42949672960001, %rcx
        imulq   %rcx, %rsi
        shrq    $32, %rsi
        cmpq    %r9, %rsi
        jae     ps_lines__x_slow
        movl    -536868800(%r8,%rsi,4), %ecx
        movl    (%r8,%rsi,4), %esi
        cmpq    %rdx, 2424888(%r14)
        jb      ps_lines__x_tab_in
        movq    %rax, 2097152(%r14,%rdi,8)
        movl    %edx, 2129924(%r14,%rdi,8)
        movl    %esi, 2129920(%r14,%rdi,8)
        movl    %ecx, 3112960(%r14,%rdi,4)
        jmp     ps_lines__x_tab_in
ps_lines_more__x_behind:
        leaq    3(%rax), %rax
        jmp     ps_lines__x_nold
ps_lines_more__x_other:
        movq    %r9, 1064(%r14)
        movq    %r12, %r9
        movq    %rcx, %r8
        jmp     ps_lines__x_nfirst
ps_lines_more__x_out:
        movl    %r11d, %edi
        jmp     ps_lines__x_out
ps_lines_more__x_end_old:
        movl    %r11d, %edi
        jmp     ps_lines__x_end_old
ps_lines_more__x_end:
        movl    %r11d, %edi
        jmp     ps_lines__x_end
ps_lines_more__z_short:
        movq    %rcx, %rdi
        movabsq $3472328296227680304, %rcx
        movq    %rax, %rsi
        xorq    %rcx, %rsi
        cmpb    $48, 14(%rbx)
        je      ps_lines__z_slow
        movabsq $8536140394893047414, %rdx
        addq    %rsi, %rdx
        orq     %rsi, %rdx
        movabsq $-9187201950435737472, %rcx
        andq    %rcx, %rdx
        je      ps_lines__z_slow
        bswapq  %rdx
        bsrq    %rdx, %rcx
        xorl    $63, %ecx
        je      ps_lines__z_slow
        movl    %ecx, %edx
        shrl    $3, %edx
        negl    %ecx
        shlq    %cl, %rsi
        imulq   $2561, %rsi, %rsi
        shrq    $8, %rsi
        movabsq $71777214294589695, %rcx
        andq    %rcx, %rsi
        imulq   $6553601, %rsi, %rsi
        shrq    $16, %rsi
        movabsq $281470681808895, %rcx
        andq    %rcx, %rsi
        movabsq $42949672960001, %rcx
        imulq   %rcx, %rsi
        shrq    $32, %rsi
        cmpq    %r9, %rsi
        jae     ps_lines__z_slow
        movl    -536868800(%r8,%rsi,4), %ecx
        movl    (%r8,%rsi,4), %esi
        cmpq    %rdx, 2424888(%r14)
        jb      ps_lines__z_tab_in
        movq    %rax, 2097152(%r14,%rdi,8)
        movl    %edx, 2129924(%r14,%rdi,8)
        movl    %esi, 2129920(%r14,%rdi,8)
        movl    %ecx, 3112960(%r14,%rdi,4)
        jmp     ps_lines__z_tab_in
ps_lines_more__z_behind:
        leaq    3(%rax), %rax
        jmp     ps_lines__z_nold
ps_lines_more__z_other:
        movq    %r9, 1064(%r14)
        movq    %r12, %r9
        movq    %rcx, %r8
        jmp     ps_lines__z_nfirst
ps_lines_more__z_out:
        movl    %r11d, %edi
        jmp     ps_lines__z_out
ps_lines_more__z_end_old:
        movl    %r11d, %edi
        jmp     ps_lines__z_end_old
ps_lines_more__z_end:
        movl    %r11d, %edi
        jmp     ps_lines__z_end
.size ps_lines_more, .-ps_lines_more
