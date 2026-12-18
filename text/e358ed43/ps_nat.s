# @function ps_nat

        .text
        .globl  ps_nat
        .type   ps_nat, @function
ps_nat:
        movq    (%rdi), %rax
        movabsq $3472328296227680304, %rcx
        xorq    %rcx, %rax
        movabsq $8536140394893047414, %rdx
        addq    %rax, %rdx
        orq     %rax, %rdx
        movabsq $-9187201950435737472, %rcx
        andq    %rcx, %rdx
        je      ps_nat__long
        bswapq  %rdx
        bsrq    %rdx, %rcx
        xorl    $63, %ecx
        je      ps_nat__nodigit
        testb   %al, %al
        je      ps_nat__zero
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
        retq
ps_nat__zero:
        cmpl    $8, %ecx
        jne     cl_exhausted
        xorl    %eax, %eax
        leaq    1(%rdi), %rdx
        retq
ps_nat__nodigit:
        cmpw    $29, %ax
        jne     cl_exhausted
        movzbl  2(%rdi), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     cl_exhausted
        xorl    %eax, %eax
        leaq    2(%rdi), %rdx
        retq
ps_nat__long:
        testb   %al, %al
        je      cl_exhausted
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
        jmp     ps_nat__test
ps_nat__body:
        leaq    (%rax,%rax,4), %rax
        leaq    (%rcx,%rax,2), %rax
        addq    $1, %rdx
ps_nat__test:
        movzbl  (%rdx), %ecx
        subl    $48, %ecx
        cmpl    $9, %ecx
        jbe     ps_nat__body
        movq    %rdx, %rcx
        subq    %rdi, %rcx
        cmpq    $19, %rcx
        ja      cl_decline
        retq
        .size   ps_nat, .-ps_nat
