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
        callq   pf_nat
        movq    %rax, %r12
        cmpl    $1852187180, (%rdx)
        jne     ps_lines__gen
        cmpw    $14882, 4(%rdx)
        jne     ps_lines__gen
        leaq    6(%rdx), %rdi
        callq   pf_nat
        movq    %rax, %r13
        cmpl    $1763847293, (%rdx)
        jne     ps_lines__gen
        cmpl    $975332713, 3(%rdx)
        jne     ps_lines__gen
        leaq    7(%rdx), %rdi
        callq   pf_nat
        cmpw    $2685, (%rdx)
        jne     ps_lines__gen
        leaq    2(%rdx), %rbx
        movq    %rax, %rdi
        movq    %r13, %rsi
        movq    %r12, %rdx
        callq   pa_app
        jmp     ps_lines__next
ps_lines__ie:
        cmpw    $14882, 4(%rbx)
        jne     ps_lines__gen
        leaq    6(%rbx), %rdi
        callq   pf_nat
        movq    %rax, %r12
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
        xorl    %r13d, %r13d
        leaq    8(%rdi), %rdx
        jmp     ps_lines__lbody
ps_lines__lbi1:
        movabsq $8388345085396282729, %rcx
        cmpq    %rcx, (%rdi)
        jne     ps_lines__lbi2
        cmpb    $34, 8(%rdi)
        jne     ps_lines__gen
        movl    $1, %r13d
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
        movl    $3, %r13d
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
        movl    $2, %r13d
        leaq    15(%rdi), %rdx
ps_lines__lbody:
        movabsq $4189044075680375340, %rcx
        cmpq    %rcx, (%rdx)
        jne     ps_lines__gen
        leaq    8(%rdx), %rdi
        callq   pf_nat
        movq    %rax, 0(%rsp)
        movabsq $4189022123868430892, %rcx
        cmpq    %rcx, (%rdx)
        jne     ps_lines__gen
        leaq    8(%rdx), %rdi
        callq   pf_nat
        movq    %rax, 8(%rsp)
        movabsq $4189022137156379180, %rcx
        cmpq    %rcx, (%rdx)
        jne     ps_lines__gen
        leaq    8(%rdx), %rdi
        callq   pf_nat
        cmpw    $32125, (%rdx)
        jne     ps_lines__gen
        cmpb    $10, 2(%rdx)
        jne     ps_lines__gen
        leaq    3(%rdx), %rbx
        movq    %rax, %rcx
        movq    %r12, %rdi
        movq    8(%rsp), %rsi
        movq    %r13, %rdx
        movq    0(%rsp), %r8
        callq   pa_lam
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
        xorl    %r13d, %r13d
        leaq    8(%rdi), %rdx
        jmp     ps_lines__pbody
ps_lines__pbi1:
        movabsq $8388345085396282729, %rcx
        cmpq    %rcx, (%rdi)
        jne     ps_lines__pbi2
        cmpb    $34, 8(%rdi)
        jne     ps_lines__gen
        movl    $1, %r13d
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
        movl    $3, %r13d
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
        movl    $2, %r13d
        leaq    15(%rdi), %rdx
ps_lines__pbody:
        movabsq $4189044075680375340, %rcx
        cmpq    %rcx, (%rdx)
        jne     ps_lines__gen
        leaq    8(%rdx), %rdi
        callq   pf_nat
        movq    %rax, 0(%rsp)
        movabsq $4189022123868430892, %rcx
        cmpq    %rcx, (%rdx)
        jne     ps_lines__gen
        leaq    8(%rdx), %rdi
        callq   pf_nat
        movq    %rax, 8(%rsp)
        movabsq $4189022137156379180, %rcx
        cmpq    %rcx, (%rdx)
        jne     ps_lines__gen
        leaq    8(%rdx), %rdi
        callq   pf_nat
        movq    %rax, 16(%rsp)
        cmpl    $1763847293, (%rdx)
        jne     ps_lines__gen
        cmpl    $975332713, 3(%rdx)
        jne     ps_lines__gen
        leaq    7(%rdx), %rdi
        callq   pf_nat
        cmpw    $2685, (%rdx)
        jne     ps_lines__gen
        leaq    2(%rdx), %rbx
        movq    %rax, %rdi
        movq    8(%rsp), %rsi
        movq    %r13, %rdx
        movq    16(%rsp), %rcx
        movq    0(%rsp), %r8
        callq   pa_pi
        jmp     ps_lines__next
        .size   ps_lines, .-ps_lines
