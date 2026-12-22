# @function ps_hex
        .text
        .globl  ps_hex
        .type   ps_hex, @function
ps_hex:
        pushq   %rsi
        callq   ps_str
        popq    %rsi
        testl   $1, %eax
        jne     cl_reject
        shrq    %rax
        cmpq    2176(%r14), %rax
        ja      cl_exhausted
        movq    (%rsi), %rdi
        movq    1616(%r14), %r8
        movq    %r8, (%rsi)
        movq    %rax, 8(%rsi)
        xorl    %r9d, %r9d
ps_hex__pair:
        cmpq    %rax, %r9
        je      ps_hex__done
        movzbl  (%rdi,%r9,2), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     ps_hex__lo
        subl    $49, %ecx
        cmpl    $5, %ecx
        ja      cl_reject
        addl    $10, %ecx
ps_hex__lo:
        movzbl  1(%rdi,%r9,2), %r10d
        subl    $48, %r10d
        cmpl    $9, %r10d
        jbe     ps_hex__byte
        subl    $49, %r10d
        cmpl    $5, %r10d
        ja      cl_reject
        addl    $10, %r10d
ps_hex__byte:
        shll    $4, %ecx
        addl    %r10d, %ecx
        movb    %cl, (%r8,%r9)
        addq    $1, %r9
        jmp     ps_hex__pair
ps_hex__done:
        retq
        .size   ps_hex, .-ps_hex
