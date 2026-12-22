# @function rn_parse

        .text
        .globl  rn_parse
        .type   rn_parse, @function
rn_parse:
        pushq   %rbx
        pushq   %rbp
        subq    $8, %rsp
        leaq    65(%rsi), %rax
        cmpq    2168(%r14), %rax
        ja      cl_exhausted
        movq    744(%r14), %rbx
        movq    %rsi, %rcx
        movq    %rdi, %rsi
        movq    %rbx, %rdi
rn_parse__copy:
        movzbl  (%rsi), %eax
        movb    %al, (%rdi)
        addq    $1, %rsi
        addq    $1, %rdi
        subq    $1, %rcx
        jne     rn_parse__copy
        cmpb    $10, -1(%rdi)
        je      rn_parse__lf
        movb    $10, (%rdi)
        addq    $1, %rdi
rn_parse__lf:
        movq    %rdi, %rbp
        movl    $1, 54525952(%r14)
        movl    $1, 58720256(%r14)
        movq    %rbx, %rdi
        movl    $3, %esi
        callq   pg_line
        movq    %rdx, %rbx
rn_parse__line:
        cmpq    %rbp, %rbx
        je      rn_parse__done
        movq    %rbx, %rdi
        movl    $2, %esi
        callq   pg_line
        movq    %rdx, %rbx
        leaq    1280(%r14), %rdi
        callq   rn_line
        leaq    1280(%r14), %rdi
        callq   pg_apply
        jmp     rn_parse__line
rn_parse__done:
        addq    $8, %rsp
        popq    %rbp
        popq    %rbx
        retq
        .size   rn_parse, .-rn_parse
