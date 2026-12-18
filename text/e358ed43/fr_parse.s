# @function fr_parse

        .text
        .globl  fr_parse
        .type   fr_parse, @function
fr_parse:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $8, %rsp
        testq   %rsi, %rsi
        je      fr_parse__done
        movq    %rdi, %rbx
        leaq    (%rdi,%rsi), %rbp
        movq    %rdi, %r12
        cmpq    $65, %rsi
        jb      fr_parse__split
        leaq    -65(%rbp), %rax
fr_parse__scan:
        cmpb    $10, (%rax)
        je      fr_parse__found
        cmpq    %rbx, %rax
        je      fr_parse__split
        subq    $1, %rax
        jmp     fr_parse__scan
fr_parse__found:
        leaq    1(%rax), %r12
fr_parse__split:
        movq    %rbp, %rcx
        subq    %r12, %rcx
        cmpq    2168(%r14), %rcx
        jae     cl_exhausted
        movq    %rcx, %rax
        addq    $65, %rax
        cmpq    2168(%r14), %rax
        ja      cl_exhausted
        movq    744(%r14), %rdi
        movq    %r12, %rsi
        jmp     fr_parse__ctest
fr_parse__copy:
        movzbl  (%rsi), %eax
        movb    %al, (%rdi)
        addq    $1, %rsi
        addq    $1, %rdi
        subq    $1, %rcx
fr_parse__ctest:
        testq   %rcx, %rcx
        jne     fr_parse__copy
        cmpb    $10, -1(%rbp)
        je      fr_parse__lf
        movb    $10, (%rdi)
        addq    $1, %rdi
fr_parse__lf:
        movq    %rdi, %r13
        cmpq    %rbx, %r12
        je      fr_parse__htail
        movq    %rbx, %rdi
        movl    $1, %esi
        callq   pg_line
        movq    %rdx, %rdi
        movq    %r12, %rsi
        callq   ps_lines
        movq    744(%r14), %rdi
        movq    %r13, %rsi
        callq   ps_lines
        jmp     fr_parse__done
fr_parse__htail:
        movq    744(%r14), %rdi
        movl    $1, %esi
        callq   pg_line
        movq    %rdx, %rdi
        movq    %r13, %rsi
        callq   ps_lines
fr_parse__done:
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   fr_parse, .-fr_parse
