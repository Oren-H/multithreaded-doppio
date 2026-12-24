# @function pi_natlist
        .text
        .globl  pi_natlist
        .type   pi_natlist, @function
pi_natlist:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        xorl    %r12d, %r12d
        movq    %rdx, 8(%rbp)
        movq    760(%r14), %rax
        movq    %rax, (%rbp)
        cmpb    $91, (%rbx)
        jne     cl_reject
        addq    $1, %rbx
        cmpb    $32, (%rbx)
        ja      pi_natlist__open_ok
        movq    %rbx, %rdi
        callq   ps_skip_ws
        movq    %rdx, %rbx
pi_natlist__open_ok:
        cmpb    $93, (%rbx)
        je      pi_natlist__close
pi_natlist__elem:
        movq    %rbx, %rdi
        movl    8(%rbp), %esi
        callq   ps_id
        movq    760(%r14), %rcx
        movq    768(%r14), %rsi
        subq    %rcx, %rsi
        cmpq    $8, %rsi
        jb      cl_exhausted
        movq    %rax, (%rcx)
        leaq    8(%rcx), %rsi
        movq    %rsi, 760(%r14)
        addq    $1, %r12
        movq    %rdx, %rbx
        cmpb    $32, (%rbx)
        ja      pi_natlist__val_ok
        movq    %rbx, %rdi
        callq   ps_skip_ws
        movq    %rdx, %rbx
pi_natlist__val_ok:
        cmpb    $44, (%rbx)
        jne     pi_natlist__end
        addq    $1, %rbx
        cmpb    $32, (%rbx)
        ja      pi_natlist__sep_ok
        movq    %rbx, %rdi
        callq   ps_skip_ws
        movq    %rdx, %rbx
pi_natlist__sep_ok:
        subq    $1, 64(%r14)
        jb      cl_exhausted
        jmp     pi_natlist__elem
pi_natlist__end:
        cmpb    $93, (%rbx)
        jne     cl_reject
pi_natlist__close:
        movq    %r12, 8(%rbp)
        leaq    1(%rbx), %rdx
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   pi_natlist, .-pi_natlist
