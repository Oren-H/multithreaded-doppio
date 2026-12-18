# @function pi_key

        .text
        .globl  pi_key
        .type   pi_key, @function
pi_key:
        cmpb    $34, (%rdi)
        jne     cl_exhausted
        addq    $1, %rdi
        xorl    %eax, %eax
        xorl    %r8d, %r8d
        xorl    %ecx, %ecx
pi_key__n8:
        movzbl  (%rdi), %r9d
        cmpl    $34, %r9d
        je      pi_key__end
        cmpl    $92, %r9d
        je      pi_key__esc
        addq    $1, %rdi
        movl    %r9d, %r10d
        orl     $32, %r10d
        subl    $97, %r10d
        cmpl    $25, %r10d
        ja      cl_exhausted
        shlq    $8, %rax
        orq     %r9, %rax
        addl    $1, %ecx
        cmpl    $8, %ecx
        jb      pi_key__n8
pi_key__next:
        movzbl  (%rdi), %r9d
        cmpl    $34, %r9d
        je      pi_key__end
        cmpl    $15, %ecx
        jae     cl_exhausted
        cmpl    $92, %r9d
        je      pi_key__esc
        addq    $1, %rdi
pi_key__char:
        movl    %r9d, %r10d
        orl     $32, %r10d
        subl    $97, %r10d
        cmpl    $25, %r10d
        ja      cl_exhausted
        shlq    $8, %r8
        movq    %rax, %r10
        shrq    $56, %r10
        orq     %r10, %r8
        shlq    $8, %rax
        orq     %r9, %rax
        addl    $1, %ecx
        jmp     pi_key__next
pi_key__esc:
        cmpb    $117, 1(%rdi)
        jne     cl_exhausted
        cmpb    $48, 2(%rdi)
        jne     cl_exhausted
        cmpb    $48, 3(%rdi)
        jne     cl_exhausted
        movzbl  4(%rdi), %r9d
        subl    $48, %r9d
        cmpl    $7, %r9d
        ja      cl_exhausted
        movzbl  5(%rdi), %r10d
        movl    %r10d, %r11d
        subl    $48, %r11d
        cmpl    $9, %r11d
        jbe     pi_key__hex
        orl     $32, %r10d
        subl    $97, %r10d
        cmpl    $5, %r10d
        ja      cl_exhausted
        leal    10(%r10), %r11d
pi_key__hex:
        shll    $4, %r9d
        orl     %r11d, %r9d
        addq    $6, %rdi
        jmp     pi_key__char
pi_key__end:
        leaq    1(%rdi), %r11
        movq    %rcx, %r9
        shlq    $56, %r9
        orq     %r9, %r8
        xorl    %r10d, %r10d
pi_key__scan:
        cmpl    %edx, %r10d
        jae     cl_exhausted
        cmpq    (%rsi), %rax
        jne     pi_key__skip
        cmpq    8(%rsi), %r8
        je      pi_key__found
pi_key__skip:
        addq    $32, %rsi
        addl    $1, %r10d
        jmp     pi_key__scan
pi_key__found:
        movl    %r10d, %eax
        movq    %r11, %rdx
        retq
        .size   pi_key, .-pi_key
