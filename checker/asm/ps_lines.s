# @function ps_lines
        .text
        .globl  ps_lines
        .type   ps_lines, @function
ps_lines:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $24, %rsp
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    $-1, %r12
        movl    $48, %r13d
        movq    $0, 0(%rsp)
        movq    $-1, 8(%rsp)
        movq    $0, 16(%rsp)
        jmp     ps_lines__next
ps_lines__gen:
        movq    %rbx, %rdi
        xorl    %esi, %esi
        callq   pg_line
        movq    %rdx, %rbx
ps_lines__next:
        cmpq    %rbp, %rbx
        je      ps_lines__done
        movq    (%rbx), %rax
        movabsq $8879447481631449723, %rcx
        cmpq    %rcx, %rax
        je      ps_lines__app
        cmpl    $1701388923, %eax
        je      ps_lines__ie
        movabsq $7812726597704098427, %rcx
        cmpq    %rcx, %rax
        je      ps_lines__pi
        jmp     ps_lines__gen
ps_lines__done:
        addq    $24, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
ps_lines__app:
        movabsq $4189024344361564986, %rcx
        cmpq    %rcx, 6(%rbx)
        jne     ps_lines__gen
        leaq    14(%rbx), %rdi
        movq    (%rdi), %rax
        movabsq $3472328296227680304, %rcx
        xorq    %rcx, %rax
        movabsq $8536140394893047414, %rdx
        addq    %rax, %rdx
        orq     %rax, %rdx
        movabsq $-9187201950435737472, %rcx
        andq    %rcx, %rdx
        je      ps_lines__n1_long
        bswapq  %rdx
        bsrq    %rdx, %rcx
        xorl    $63, %ecx
        je      ps_lines__n1_nodigit
        testb   %al, %al
        je      ps_lines__n1_zero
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
ps_lines__n1_ret:
        movq    %rax, %r8
        cmpl    $1852187180, (%rdx)
        jne     ps_lines__gen
ps_lines__n1_sep:
        cmpw    $14882, 4(%rdx)
        jne     ps_lines__gen
        leaq    6(%rdx), %rdi
        movq    (%rdi), %rax
        bswapq  %rax
        leaq    -1(%r13), %rcx
        cmpq    %rcx, %rax
        jne     ps_lines__t6m_fn
        cmpb    $48, %r13b
        je      ps_lines__t6m_fn
        leaq    -1(%r12), %rax
        leaq    8(%rdi), %rdx
ps_lines__t6j_fn:
        movq    %rax, %r9
        cmpl    $1763847293, (%rdx)
        jne     ps_lines__gen
ps_lines__m1_sep:
        cmpl    $975332713, 3(%rdx)
        jne     ps_lines__gen
        leaq    7(%rdx), %rdi
        movq    (%rdi), %rax
        bswapq  %rax
        cmpq    %r13, %rax
        jne     ps_lines__t6m_app
        testq   %r12, %r12
        js      ps_lines__t6m_app
        movq    %r12, %rax
        leaq    8(%rdi), %rdx
        addq    $1, %r12
        cmpb    $57, %r13b
        je      ps_lines__t6c_app
        addq    $1, %r13
ps_lines__t6j_app:
        cmpw    $2685, (%rdx)
        jne     ps_lines__gen
        leaq    2(%rdx), %rbx
        movq    1064(%r14), %rcx
        cmpq    %rcx, %rax
        jne     cl_decline
        cmpq    1072(%r14), %rax
        jae     cl_decline
        cmpq    %rcx, %r9
        jae     cl_reject
        cmpq    %rcx, %r8
        jae     cl_reject
        movq    1040(%r14), %rcx
        movl    (%rcx,%r9,4), %edi
        movl    (%rcx,%r8,4), %esi
        callq   st_mk_app
        movq    1064(%r14), %rcx
        movq    1040(%r14), %rdx
        movl    %eax, (%rdx,%rcx,4)
        addq    $1, 1064(%r14)
        cmpq    %rbp, %rbx
        je      ps_lines__done
        movq    (%rbx), %rax
        movabsq $8879447481631449723, %rcx
        cmpq    %rcx, %rax
        je      ps_lines__app
        cmpl    $1701388923, %eax
        je      ps_lines__ie
        movabsq $7812726597704098427, %rcx
        cmpq    %rcx, %rax
        je      ps_lines__pi
        jmp     ps_lines__gen
ps_lines__n1_zero:
        cmpl    $8, %ecx
        jne     cl_reject
        xorl    %eax, %eax
        leaq    1(%rdi), %rdx
        jmp     ps_lines__n1_ret
ps_lines__n1_nodigit:
        cmpb    $29, %al
        jne     ps_lines__n1_none
        cmpw    $29, %ax
        jne     cl_reject
        movzbl  2(%rdi), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     cl_reject
        xorl    %eax, %eax
        leaq    2(%rdi), %rdx
        jmp     ps_lines__n1_ret
ps_lines__n1_long:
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
        cmpl    $1852187180, (%rdx)
        jne     ps_lines__n1_l8
        movq    %rax, %r8
        jmp     ps_lines__n1_sep
ps_lines__n1_l8:
        movzbl  (%rdx), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     ps_lines__n1_body
        jmp     ps_lines__n1_ret
ps_lines__n1_body:
        leaq    (%rax,%rax,4), %rax
        leaq    (%rcx,%rax,2), %rax
        addq    $1, %rdx
ps_lines__n1_test:
        movzbl  (%rdx), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     ps_lines__n1_body
        movq    %rdx, %rcx
        subq    %rdi, %rcx
        cmpq    $19, %rcx
        ja      cl_decline
        jmp     ps_lines__n1_ret
ps_lines__n1_none:
        leaq    pf_nat__nil(%rip), %rdx
        xorl    %eax, %eax
        jmp     ps_lines__n1_ret
ps_lines__ie:
        cmpw    $14882, 4(%rbx)
        jne     ps_lines__gen
        leaq    6(%rbx), %rdi
        movq    (%rdi), %rax
        bswapq  %rax
        cmpq    %r13, %rax
        jne     ps_lines__t6m_lam
        testq   %r12, %r12
        js      ps_lines__t6m_lam
        movq    %r12, %rax
        leaq    8(%rdi), %rdx
        addq    $1, %r12
        cmpb    $57, %r13b
        je      ps_lines__t6c_lam
        addq    $1, %r13
ps_lines__t6j_lam:
        movq    %rax, %r10
        movabsq $8879447468495610412, %rcx
        cmpq    %rcx, (%rdx)
        jne     ps_lines__gen
        movabsq $7306085894398835514, %rcx
        cmpq    %rcx, 6(%rdx)
        jne     ps_lines__gen
        movabsq $2466321607793985906, %rcx
        cmpq    %rcx, 14(%rdx)
        jne     ps_lines__gen
        leaq    22(%rdx), %rdi
        movabsq $2482728545989059940, %rcx
        cmpq    %rcx, (%rdi)
        jne     ps_lines__lbi1
        xorl    %r11d, %r11d
        leaq    8(%rdi), %rdx
        jmp     ps_lines__lbody
ps_lines__lbi1:
        movabsq $8388345085396282729, %rcx
        cmpq    %rcx, (%rdi)
        jne     ps_lines__lbi2
        cmpb    $34, 8(%rdi)
        jne     ps_lines__gen
        movl    $1, %r11d
        leaq    9(%rdi), %rdx
        jmp     ps_lines__lbody
ps_lines__lbi2:
        movabsq $7813865515741572713, %rcx
        cmpq    %rcx, (%rdi)
        jne     ps_lines__lbi3
        cmpl    $1953063785, 8(%rdi)
        jne     ps_lines__gen
        cmpb    $34, 12(%rdi)
        jne     ps_lines__gen
        movl    $3, %r11d
        leaq    13(%rdi), %rdx
        jmp     ps_lines__lbody
ps_lines__lbi3:
        movabsq $7874953393753715827, %rcx
        cmpq    %rcx, (%rdi)
        jne     ps_lines__gen
        cmpl    $1667853424, 8(%rdi)
        jne     ps_lines__gen
        cmpl    $578054499, 11(%rdi)
        jne     ps_lines__gen
        movl    $2, %r11d
        leaq    15(%rdi), %rdx
ps_lines__lbody:
        movabsq $4189044075680375340, %rcx
        cmpq    %rcx, (%rdx)
        jne     ps_lines__gen
        leaq    8(%rdx), %rdi
        movq    (%rdi), %rax
        movq    %rax, %rcx
        bswapq  %rcx
        leaq    -2(%r13), %rdx
        cmpq    %rdx, %rcx
        jne     ps_lines__lbm
        cmpb    $50, %r13b
        jb      ps_lines__lbm
        leaq    -2(%r12), %rax
        leaq    8(%rdi), %rdx
        jmp     ps_lines__m2_ret
ps_lines__lbm:
        movabsq $3472328296227680304, %rcx
        xorq    %rcx, %rax
        movabsq $8536140394893047414, %rdx
        addq    %rax, %rdx
        orq     %rax, %rdx
        movabsq $-9187201950435737472, %rcx
        andq    %rcx, %rdx
        je      ps_lines__m2_long
        bswapq  %rdx
        bsrq    %rdx, %rcx
        xorl    $63, %ecx
        je      ps_lines__m2_nodigit
        testb   %al, %al
        je      ps_lines__m2_zero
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
ps_lines__m2_ret:
        movq    %rax, %r8
        movabsq $4189022123868430892, %rcx
        cmpq    %rcx, (%rdx)
        jne     ps_lines__gen
ps_lines__m2_sep:
        leaq    8(%rdx), %rdi
        movq    (%rdi), %rax
        movabsq $3472328296227680304, %rcx
        xorq    %rcx, %rax
        movabsq $8536140394893047414, %rdx
        addq    %rax, %rdx
        orq     %rax, %rdx
        movabsq $-9187201950435737472, %rcx
        andq    %rcx, %rdx
        je      ps_lines__m3_long
        bswapq  %rdx
        bsrq    %rdx, %rcx
        xorl    $63, %ecx
        je      ps_lines__m3_nodigit
        testb   %al, %al
        je      ps_lines__m3_zero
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
ps_lines__m3_ret:
        movq    %rax, %r9
        movabsq $4189022137156379180, %rcx
        cmpq    %rcx, (%rdx)
        jne     ps_lines__gen
ps_lines__m3_sep:
        leaq    8(%rdx), %rdi
        movq    (%rdi), %rax
        movabsq $3472328296227680304, %rcx
        xorq    %rcx, %rax
        movabsq $8536140394893047414, %rdx
        addq    %rax, %rdx
        orq     %rax, %rdx
        movabsq $-9187201950435737472, %rcx
        andq    %rcx, %rdx
        je      ps_lines__m4_long
        bswapq  %rdx
        bsrq    %rdx, %rcx
        xorl    $63, %ecx
        je      ps_lines__m4_nodigit
        testb   %al, %al
        je      ps_lines__m4_zero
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
ps_lines__m4_ret:
        cmpw    $32125, (%rdx)
        jne     ps_lines__gen
ps_lines__m4_sep:
        cmpb    $10, 2(%rdx)
        jne     ps_lines__gen
        leaq    3(%rdx), %rbx
ps_lines__lam_mk:
        movq    1064(%r14), %rcx
        cmpq    %rcx, %r10
        jne     cl_decline
        cmpq    1072(%r14), %r10
        jae     cl_decline
        cmpq    %rcx, %rax
        jae     cl_reject
        cmpq    %rcx, %r8
        jae     cl_reject
        movq    1040(%r14), %rdx
        movl    (%rdx,%rax,4), %edi
        movl    (%rdx,%r8,4), %esi
        callq   st_mk_lam
        movq    1064(%r14), %rcx
        movq    1040(%r14), %rdx
        movl    %eax, (%rdx,%rcx,4)
        addq    $1, 1064(%r14)
        jmp     ps_lines__next
ps_lines__pi:
        cmpl    $574975084, 6(%rbx)
        jne     ps_lines__gen
        movabsq $7306085894398835514, %rcx
        cmpq    %rcx, 10(%rbx)
        jne     ps_lines__gen
        movabsq $2466321607793985906, %rcx
        cmpq    %rcx, 18(%rbx)
        jne     ps_lines__gen
        leaq    26(%rbx), %rdi
        movabsq $2482728545989059940, %rcx
        cmpq    %rcx, (%rdi)
        jne     ps_lines__pbi1
        xorl    %r11d, %r11d
        leaq    8(%rdi), %rdx
        jmp     ps_lines__pbody
ps_lines__pbi1:
        movabsq $8388345085396282729, %rcx
        cmpq    %rcx, (%rdi)
        jne     ps_lines__pbi2
        cmpb    $34, 8(%rdi)
        jne     ps_lines__gen
        movl    $1, %r11d
        leaq    9(%rdi), %rdx
        jmp     ps_lines__pbody
ps_lines__pbi2:
        movabsq $7813865515741572713, %rcx
        cmpq    %rcx, (%rdi)
        jne     ps_lines__pbi3
        cmpl    $1953063785, 8(%rdi)
        jne     ps_lines__gen
        cmpb    $34, 12(%rdi)
        jne     ps_lines__gen
        movl    $3, %r11d
        leaq    13(%rdi), %rdx
        jmp     ps_lines__pbody
ps_lines__pbi3:
        movabsq $7874953393753715827, %rcx
        cmpq    %rcx, (%rdi)
        jne     ps_lines__gen
        cmpl    $1667853424, 8(%rdi)
        jne     ps_lines__gen
        cmpl    $578054499, 11(%rdi)
        jne     ps_lines__gen
        movl    $2, %r11d
        leaq    15(%rdi), %rdx
ps_lines__pbody:
        movabsq $4189044075680375340, %rcx
        cmpq    %rcx, (%rdx)
        jne     ps_lines__gen
        leaq    8(%rdx), %rdi
        movq    (%rdi), %rax
        movq    %rax, %rcx
        bswapq  %rcx
        leaq    -1(%r13), %rdx
        cmpq    %rdx, %rcx
        jne     ps_lines__pbm
        cmpb    $49, %r13b
        jb      ps_lines__pbm
        leaq    -1(%r12), %rax
        leaq    8(%rdi), %rdx
        jmp     ps_lines__m5_ret
ps_lines__pbm:
        movabsq $3472328296227680304, %rcx
        xorq    %rcx, %rax
        movabsq $8536140394893047414, %rdx
        addq    %rax, %rdx
        orq     %rax, %rdx
        movabsq $-9187201950435737472, %rcx
        andq    %rcx, %rdx
        je      ps_lines__m5_long
        bswapq  %rdx
        bsrq    %rdx, %rcx
        xorl    $63, %ecx
        je      ps_lines__m5_nodigit
        testb   %al, %al
        je      ps_lines__m5_zero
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
ps_lines__m5_ret:
        movq    %rax, %r8
        movabsq $4189022123868430892, %rcx
        cmpq    %rcx, (%rdx)
        jne     ps_lines__gen
ps_lines__m5_sep:
        leaq    8(%rdx), %rdi
        movq    (%rdi), %rax
        movabsq $3472328296227680304, %rcx
        xorq    %rcx, %rax
        movabsq $8536140394893047414, %rdx
        addq    %rax, %rdx
        orq     %rax, %rdx
        movabsq $-9187201950435737472, %rcx
        andq    %rcx, %rdx
        je      ps_lines__m6_long
        bswapq  %rdx
        bsrq    %rdx, %rcx
        xorl    $63, %ecx
        je      ps_lines__m6_nodigit
        testb   %al, %al
        je      ps_lines__m6_zero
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
ps_lines__m6_ret:
        movq    %rax, %r9
        movabsq $4189022137156379180, %rcx
        cmpq    %rcx, (%rdx)
        jne     ps_lines__gen
ps_lines__m6_sep:
        leaq    8(%rdx), %rdi
        movq    (%rdi), %rax
        movabsq $3472328296227680304, %rcx
        xorq    %rcx, %rax
        movabsq $8536140394893047414, %rdx
        addq    %rax, %rdx
        orq     %rax, %rdx
        movabsq $-9187201950435737472, %rcx
        andq    %rcx, %rdx
        je      ps_lines__m7_long
        bswapq  %rdx
        bsrq    %rdx, %rcx
        xorl    $63, %ecx
        je      ps_lines__m7_nodigit
        testb   %al, %al
        je      ps_lines__m7_zero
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
ps_lines__m7_ret:
        movq    %rax, %r10
        cmpl    $1763847293, (%rdx)
        jne     ps_lines__gen
ps_lines__m7_sep:
        cmpl    $975332713, 3(%rdx)
        jne     ps_lines__gen
        leaq    7(%rdx), %rdi
        movq    (%rdi), %rax
        bswapq  %rax
        cmpq    %r13, %rax
        jne     ps_lines__t6m_pi
        testq   %r12, %r12
        js      ps_lines__t6m_pi
        movq    %r12, %rax
        leaq    8(%rdi), %rdx
        addq    $1, %r12
        cmpb    $57, %r13b
        je      ps_lines__t6c_pi
        addq    $1, %r13
ps_lines__t6j_pi:
        cmpw    $2685, (%rdx)
        jne     ps_lines__gen
        leaq    2(%rdx), %rbx
ps_lines__pi_mk:
        movq    1064(%r14), %rcx
        cmpq    %rcx, %rax
        jne     cl_decline
        cmpq    1072(%r14), %rax
        jae     cl_decline
        cmpq    %rcx, %r10
        jae     cl_reject
        cmpq    %rcx, %r8
        jae     cl_reject
        movq    1040(%r14), %rdx
        movl    (%rdx,%r10,4), %edi
        movl    (%rdx,%r8,4), %esi
        callq   st_mk_pi
        movq    1064(%r14), %rcx
        movq    1040(%r14), %rdx
        movl    %eax, (%rdx,%rcx,4)
        addq    $1, 1064(%r14)
        jmp     ps_lines__next
ps_lines__t6m_fn:
        movq    (%rdi), %rax
        movabsq $3472328296227680304, %rcx
        xorq    %rcx, %rax
        movabsq $8536140394893047414, %rdx
        addq    %rax, %rdx
        orq     %rax, %rdx
        movabsq $-9187201950435737472, %rcx
        andq    %rcx, %rdx
        je      ps_lines__m1_long
        bswapq  %rdx
        bsrq    %rdx, %rcx
        xorl    $63, %ecx
        je      ps_lines__m1_nodigit
        testb   %al, %al
        je      ps_lines__m1_zero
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
ps_lines__m1_ret:
        jmp     ps_lines__t6j_fn
ps_lines__t6m_app:
        movq    16(%rsp), %rcx
        movq    (%rdi,%rcx), %rax
        bswapq  %rax
        cmpq    0(%rsp), %rax
        jne     ps_lines__t6p_app
        movzbl  (%rdi), %eax
        cmpb    12(%rsp), %al
        jne     ps_lines__t6p_app
        movl    8(%rsp), %eax
        leaq    8(%rdi,%rcx), %rdx
        addl    $1, 8(%rsp)
        cmpb    $57, 0(%rsp)
        je      ps_lines__t6z_app
        addq    $1, 0(%rsp)
        jmp     ps_lines__t6j_app
ps_lines__t6z_app:
        movq    $0, 0(%rsp)
        movq    $0, 16(%rsp)
        jmp     ps_lines__t6j_app
ps_lines__t6p_app:
        callq   pf_nat
        leaq    -10000000(%rax), %rcx
        cmpq    $90000000, %rcx
        jae     ps_lines__t6n_app
        leaq    1(%rax), %r12
        movq    (%rdi), %r13
        bswapq  %r13
        cmpb    $57, %r13b
        je      ps_lines__t6c_app
        addq    $1, %r13
        jmp     ps_lines__t6j_app
ps_lines__t6n_app:
        leaq    -100(%rax), %rcx
        cmpq    $999999900, %rcx
        jae     ps_lines__t6j_app
        movq    %rdx, %rcx
        subq    %rdi, %rcx
        subq    $8, %rcx
        movq    (%rdi,%rcx), %rsi
        bswapq  %rsi
        cmpb    $57, %sil
        je      ps_lines__t6j_app
        addq    $1, %rsi
        movq    %rsi, 0(%rsp)
        movq    %rcx, 16(%rsp)
        leal    1(%rax), %esi
        movl    %esi, 8(%rsp)
        movzbl  (%rdi), %esi
        movb    %sil, 12(%rsp)
        jmp     ps_lines__t6j_app
ps_lines__t6i_app:
        movq    $-1, %r12
        movl    $48, %r13d
        jmp     ps_lines__t6j_app
ps_lines__t6m_lam:
        movq    16(%rsp), %rcx
        movq    (%rdi,%rcx), %rax
        bswapq  %rax
        cmpq    0(%rsp), %rax
        jne     ps_lines__t6p_lam
        movzbl  (%rdi), %eax
        cmpb    12(%rsp), %al
        jne     ps_lines__t6p_lam
        movl    8(%rsp), %eax
        leaq    8(%rdi,%rcx), %rdx
        addl    $1, 8(%rsp)
        cmpb    $57, 0(%rsp)
        je      ps_lines__t6z_lam
        addq    $1, 0(%rsp)
        jmp     ps_lines__t6j_lam
ps_lines__t6z_lam:
        movq    $0, 0(%rsp)
        movq    $0, 16(%rsp)
        jmp     ps_lines__t6j_lam
ps_lines__t6p_lam:
        callq   pf_nat
        leaq    -10000000(%rax), %rcx
        cmpq    $90000000, %rcx
        jae     ps_lines__t6n_lam
        leaq    1(%rax), %r12
        movq    (%rdi), %r13
        bswapq  %r13
        cmpb    $57, %r13b
        je      ps_lines__t6c_lam
        addq    $1, %r13
        jmp     ps_lines__t6j_lam
ps_lines__t6n_lam:
        leaq    -100(%rax), %rcx
        cmpq    $999999900, %rcx
        jae     ps_lines__t6j_lam
        movq    %rdx, %rcx
        subq    %rdi, %rcx
        subq    $8, %rcx
        movq    (%rdi,%rcx), %rsi
        bswapq  %rsi
        cmpb    $57, %sil
        je      ps_lines__t6j_lam
        addq    $1, %rsi
        movq    %rsi, 0(%rsp)
        movq    %rcx, 16(%rsp)
        leal    1(%rax), %esi
        movl    %esi, 8(%rsp)
        movzbl  (%rdi), %esi
        movb    %sil, 12(%rsp)
        jmp     ps_lines__t6j_lam
ps_lines__t6i_lam:
        movq    $-1, %r12
        movl    $48, %r13d
        jmp     ps_lines__t6j_lam
ps_lines__t6m_pi:
        movq    16(%rsp), %rcx
        movq    (%rdi,%rcx), %rax
        bswapq  %rax
        cmpq    0(%rsp), %rax
        jne     ps_lines__t6p_pi
        movzbl  (%rdi), %eax
        cmpb    12(%rsp), %al
        jne     ps_lines__t6p_pi
        movl    8(%rsp), %eax
        leaq    8(%rdi,%rcx), %rdx
        addl    $1, 8(%rsp)
        cmpb    $57, 0(%rsp)
        je      ps_lines__t6z_pi
        addq    $1, 0(%rsp)
        jmp     ps_lines__t6j_pi
ps_lines__t6z_pi:
        movq    $0, 0(%rsp)
        movq    $0, 16(%rsp)
        jmp     ps_lines__t6j_pi
ps_lines__t6p_pi:
        callq   pf_nat
        leaq    -10000000(%rax), %rcx
        cmpq    $90000000, %rcx
        jae     ps_lines__t6n_pi
        leaq    1(%rax), %r12
        movq    (%rdi), %r13
        bswapq  %r13
        cmpb    $57, %r13b
        je      ps_lines__t6c_pi
        addq    $1, %r13
        jmp     ps_lines__t6j_pi
ps_lines__t6n_pi:
        leaq    -100(%rax), %rcx
        cmpq    $999999900, %rcx
        jae     ps_lines__t6j_pi
        movq    %rdx, %rcx
        subq    %rdi, %rcx
        subq    $8, %rcx
        movq    (%rdi,%rcx), %rsi
        bswapq  %rsi
        cmpb    $57, %sil
        je      ps_lines__t6j_pi
        addq    $1, %rsi
        movq    %rsi, 0(%rsp)
        movq    %rcx, 16(%rsp)
        leal    1(%rax), %esi
        movl    %esi, 8(%rsp)
        movzbl  (%rdi), %esi
        movb    %sil, 12(%rsp)
        jmp     ps_lines__t6j_pi
ps_lines__t6i_pi:
        movq    $-1, %r12
        movl    $48, %r13d
        jmp     ps_lines__t6j_pi
ps_lines__t6c_app:
        movabsq $4123389851770370361, %rcx
        cmpq    %rcx, %r13
        je      ps_lines__t6i_app
        addq    $1, %r13
        movabsq $-4123389851770370362, %rcx
        addq    %rcx, %r13
        movabsq $-9187201950435737472, %rcx
        andq    %r13, %rcx
        shrq    $7, %rcx
        imulq   $246, %rcx, %rcx
        subq    %rcx, %r13
        movabsq $3472328296227680304, %rcx
        addq    %rcx, %r13
        jmp     ps_lines__t6j_app
ps_lines__t6c_lam:
        movabsq $4123389851770370361, %rcx
        cmpq    %rcx, %r13
        je      ps_lines__t6i_lam
        addq    $1, %r13
        movabsq $-4123389851770370362, %rcx
        addq    %rcx, %r13
        movabsq $-9187201950435737472, %rcx
        andq    %r13, %rcx
        shrq    $7, %rcx
        imulq   $246, %rcx, %rcx
        subq    %rcx, %r13
        movabsq $3472328296227680304, %rcx
        addq    %rcx, %r13
        jmp     ps_lines__t6j_lam
ps_lines__t6c_pi:
        movabsq $4123389851770370361, %rcx
        cmpq    %rcx, %r13
        je      ps_lines__t6i_pi
        addq    $1, %r13
        movabsq $-4123389851770370362, %rcx
        addq    %rcx, %r13
        movabsq $-9187201950435737472, %rcx
        andq    %r13, %rcx
        shrq    $7, %rcx
        imulq   $246, %rcx, %rcx
        subq    %rcx, %r13
        movabsq $3472328296227680304, %rcx
        addq    %rcx, %r13
        jmp     ps_lines__t6j_pi
ps_lines__m1_zero:
        cmpl    $8, %ecx
        jne     cl_reject
        xorl    %eax, %eax
        leaq    1(%rdi), %rdx
        jmp     ps_lines__m1_ret
ps_lines__m1_nodigit:
        cmpb    $29, %al
        jne     ps_lines__m1_none
        cmpw    $29, %ax
        jne     cl_reject
        movzbl  2(%rdi), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     cl_reject
        xorl    %eax, %eax
        leaq    2(%rdi), %rdx
        jmp     ps_lines__m1_ret
ps_lines__m1_long:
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
        cmpl    $1763847293, (%rdx)
        jne     ps_lines__m1_l8
        movq    %rax, %r9
        jmp     ps_lines__m1_sep
ps_lines__m1_l8:
        movzbl  (%rdx), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     ps_lines__m1_body
        jmp     ps_lines__m1_ret
ps_lines__m1_body:
        leaq    (%rax,%rax,4), %rax
        leaq    (%rcx,%rax,2), %rax
        addq    $1, %rdx
ps_lines__m1_test:
        movzbl  (%rdx), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     ps_lines__m1_body
        movq    %rdx, %rcx
        subq    %rdi, %rcx
        cmpq    $19, %rcx
        ja      cl_decline
        jmp     ps_lines__m1_ret
ps_lines__m1_none:
        leaq    pf_nat__nil(%rip), %rdx
        xorl    %eax, %eax
        jmp     ps_lines__m1_ret
ps_lines__m2_zero:
        cmpl    $8, %ecx
        jne     cl_reject
        xorl    %eax, %eax
        leaq    1(%rdi), %rdx
        jmp     ps_lines__m2_ret
ps_lines__m2_nodigit:
        cmpb    $29, %al
        jne     ps_lines__m2_none
        cmpw    $29, %ax
        jne     cl_reject
        movzbl  2(%rdi), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     cl_reject
        xorl    %eax, %eax
        leaq    2(%rdi), %rdx
        jmp     ps_lines__m2_ret
ps_lines__m2_long:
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
        movabsq $4189022123868430892, %rcx
        cmpq    %rcx, (%rdx)
        jne     ps_lines__m2_l8
        movq    %rax, %r8
        jmp     ps_lines__m2_sep
ps_lines__m2_l8:
        movzbl  (%rdx), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     ps_lines__m2_body
        jmp     ps_lines__m2_ret
ps_lines__m2_body:
        leaq    (%rax,%rax,4), %rax
        leaq    (%rcx,%rax,2), %rax
        addq    $1, %rdx
ps_lines__m2_test:
        movzbl  (%rdx), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     ps_lines__m2_body
        movq    %rdx, %rcx
        subq    %rdi, %rcx
        cmpq    $19, %rcx
        ja      cl_decline
        jmp     ps_lines__m2_ret
ps_lines__m2_none:
        leaq    pf_nat__nil(%rip), %rdx
        xorl    %eax, %eax
        jmp     ps_lines__m2_ret
ps_lines__m3_zero:
        cmpl    $8, %ecx
        jne     cl_reject
        xorl    %eax, %eax
        leaq    1(%rdi), %rdx
        jmp     ps_lines__m3_ret
ps_lines__m3_nodigit:
        cmpb    $29, %al
        jne     ps_lines__m3_none
        cmpw    $29, %ax
        jne     cl_reject
        movzbl  2(%rdi), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     cl_reject
        xorl    %eax, %eax
        leaq    2(%rdi), %rdx
        jmp     ps_lines__m3_ret
ps_lines__m3_long:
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
        movabsq $4189022137156379180, %rcx
        cmpq    %rcx, (%rdx)
        jne     ps_lines__m3_l8
        movq    %rax, %r9
        jmp     ps_lines__m3_sep
ps_lines__m3_l8:
        movzbl  (%rdx), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     ps_lines__m3_body
        jmp     ps_lines__m3_ret
ps_lines__m3_body:
        leaq    (%rax,%rax,4), %rax
        leaq    (%rcx,%rax,2), %rax
        addq    $1, %rdx
ps_lines__m3_test:
        movzbl  (%rdx), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     ps_lines__m3_body
        movq    %rdx, %rcx
        subq    %rdi, %rcx
        cmpq    $19, %rcx
        ja      cl_decline
        jmp     ps_lines__m3_ret
ps_lines__m3_none:
        leaq    pf_nat__nil(%rip), %rdx
        xorl    %eax, %eax
        jmp     ps_lines__m3_ret
ps_lines__m4_zero:
        cmpl    $8, %ecx
        jne     cl_reject
        xorl    %eax, %eax
        leaq    1(%rdi), %rdx
        jmp     ps_lines__m4_ret
ps_lines__m4_nodigit:
        cmpb    $29, %al
        jne     ps_lines__m4_none
        cmpw    $29, %ax
        jne     cl_reject
        movzbl  2(%rdi), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     cl_reject
        xorl    %eax, %eax
        leaq    2(%rdi), %rdx
        jmp     ps_lines__m4_ret
ps_lines__m4_long:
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
        cmpw    $32125, (%rdx)
        jne     ps_lines__m4_l8
        jmp     ps_lines__m4_sep
ps_lines__m4_l8:
        movzbl  (%rdx), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     ps_lines__m4_body
        jmp     ps_lines__m4_ret
ps_lines__m4_body:
        leaq    (%rax,%rax,4), %rax
        leaq    (%rcx,%rax,2), %rax
        addq    $1, %rdx
ps_lines__m4_test:
        movzbl  (%rdx), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     ps_lines__m4_body
        movq    %rdx, %rcx
        subq    %rdi, %rcx
        cmpq    $19, %rcx
        ja      cl_decline
        jmp     ps_lines__m4_ret
ps_lines__m4_none:
        leaq    pf_nat__nil(%rip), %rdx
        xorl    %eax, %eax
        jmp     ps_lines__m4_ret
ps_lines__m5_zero:
        cmpl    $8, %ecx
        jne     cl_reject
        xorl    %eax, %eax
        leaq    1(%rdi), %rdx
        jmp     ps_lines__m5_ret
ps_lines__m5_nodigit:
        cmpb    $29, %al
        jne     ps_lines__m5_none
        cmpw    $29, %ax
        jne     cl_reject
        movzbl  2(%rdi), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     cl_reject
        xorl    %eax, %eax
        leaq    2(%rdi), %rdx
        jmp     ps_lines__m5_ret
ps_lines__m5_long:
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
        movabsq $4189022123868430892, %rcx
        cmpq    %rcx, (%rdx)
        jne     ps_lines__m5_l8
        movq    %rax, %r8
        jmp     ps_lines__m5_sep
ps_lines__m5_l8:
        movzbl  (%rdx), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     ps_lines__m5_body
        jmp     ps_lines__m5_ret
ps_lines__m5_body:
        leaq    (%rax,%rax,4), %rax
        leaq    (%rcx,%rax,2), %rax
        addq    $1, %rdx
ps_lines__m5_test:
        movzbl  (%rdx), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     ps_lines__m5_body
        movq    %rdx, %rcx
        subq    %rdi, %rcx
        cmpq    $19, %rcx
        ja      cl_decline
        jmp     ps_lines__m5_ret
ps_lines__m5_none:
        leaq    pf_nat__nil(%rip), %rdx
        xorl    %eax, %eax
        jmp     ps_lines__m5_ret
ps_lines__m6_zero:
        cmpl    $8, %ecx
        jne     cl_reject
        xorl    %eax, %eax
        leaq    1(%rdi), %rdx
        jmp     ps_lines__m6_ret
ps_lines__m6_nodigit:
        cmpb    $29, %al
        jne     ps_lines__m6_none
        cmpw    $29, %ax
        jne     cl_reject
        movzbl  2(%rdi), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     cl_reject
        xorl    %eax, %eax
        leaq    2(%rdi), %rdx
        jmp     ps_lines__m6_ret
ps_lines__m6_long:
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
        movabsq $4189022137156379180, %rcx
        cmpq    %rcx, (%rdx)
        jne     ps_lines__m6_l8
        movq    %rax, %r9
        jmp     ps_lines__m6_sep
ps_lines__m6_l8:
        movzbl  (%rdx), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     ps_lines__m6_body
        jmp     ps_lines__m6_ret
ps_lines__m6_body:
        leaq    (%rax,%rax,4), %rax
        leaq    (%rcx,%rax,2), %rax
        addq    $1, %rdx
ps_lines__m6_test:
        movzbl  (%rdx), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     ps_lines__m6_body
        movq    %rdx, %rcx
        subq    %rdi, %rcx
        cmpq    $19, %rcx
        ja      cl_decline
        jmp     ps_lines__m6_ret
ps_lines__m6_none:
        leaq    pf_nat__nil(%rip), %rdx
        xorl    %eax, %eax
        jmp     ps_lines__m6_ret
ps_lines__m7_zero:
        cmpl    $8, %ecx
        jne     cl_reject
        xorl    %eax, %eax
        leaq    1(%rdi), %rdx
        jmp     ps_lines__m7_ret
ps_lines__m7_nodigit:
        cmpb    $29, %al
        jne     ps_lines__m7_none
        cmpw    $29, %ax
        jne     cl_reject
        movzbl  2(%rdi), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     cl_reject
        xorl    %eax, %eax
        leaq    2(%rdi), %rdx
        jmp     ps_lines__m7_ret
ps_lines__m7_long:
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
        cmpl    $1763847293, (%rdx)
        jne     ps_lines__m7_l8
        movq    %rax, %r10
        jmp     ps_lines__m7_sep
ps_lines__m7_l8:
        movzbl  (%rdx), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     ps_lines__m7_body
        jmp     ps_lines__m7_ret
ps_lines__m7_body:
        leaq    (%rax,%rax,4), %rax
        leaq    (%rcx,%rax,2), %rax
        addq    $1, %rdx
ps_lines__m7_test:
        movzbl  (%rdx), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     ps_lines__m7_body
        movq    %rdx, %rcx
        subq    %rdi, %rcx
        cmpq    $19, %rcx
        ja      cl_decline
        jmp     ps_lines__m7_ret
ps_lines__m7_none:
        leaq    pf_nat__nil(%rip), %rdx
        xorl    %eax, %eax
        jmp     ps_lines__m7_ret
        .size   ps_lines, .-ps_lines
