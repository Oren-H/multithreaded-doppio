# @function ps_str

        .text
        .globl  ps_str
        .type   ps_str, @function
ps_str:
        leaq    ps_str__cls(%rip), %r8
        movq    %rdi, %rdx
        xorl    %r11d, %r11d
        jmp     ps_str__fast
ps_str__fnext:
        addq    $1, %rdx
ps_str__fast:
        movzbl  (%rdx), %eax
        movzbl  (%r8,%rax), %ecx
        testl   %ecx, %ecx
        je      ps_str__fnext
        cmpl    $1, %ecx
        jne     ps_str__fother
        movq    %rdx, %rax
        subq    %rdi, %rax
        movq    %rdi, (%rsi)
        movq    %rax, 8(%rsi)
        addq    $1, %rdx
        retq
ps_str__fother:
        cmpl    $4, %ecx
        je      ps_str__utf8
        cmpl    $2, %ecx
        jne     cl_exhausted
        movq    1616(%r14), %r10
        xorl    %r9d, %r9d
        movl    $1, %r11d
        movq    %rdx, %rcx
        subq    %rdi, %rcx
        cmpq    2176(%r14), %rcx
        ja      cl_exhausted
        movq    %rdi, %rcx
        jmp     ps_str__ctest
ps_str__cloop:
        movzbl  (%rcx), %eax
        movb    %al, (%r10,%r9)
        addq    $1, %rcx
        addq    $1, %r9
ps_str__ctest:
        cmpq    %rdx, %rcx
        jne     ps_str__cloop
        jmp     ps_str__esc
ps_str__copy:
        movzbl  (%rdx), %eax
        movzbl  (%r8,%rax), %ecx
        testl   %ecx, %ecx
        jne     ps_str__cother
        cmpq    2176(%r14), %r9
        jae     cl_exhausted
        movb    %al, (%r10,%r9)
        addq    $1, %r9
        addq    $1, %rdx
        jmp     ps_str__copy
ps_str__cother:
        cmpl    $1, %ecx
        jne     ps_str__cother2
        movq    %r10, (%rsi)
        movq    %r9, 8(%rsi)
        movq    %r9, %rax
        addq    $1, %rdx
        retq
ps_str__cother2:
        cmpl    $4, %ecx
        je      ps_str__utf8
        cmpl    $2, %ecx
        jne     cl_exhausted
ps_str__esc:
        movzbl  1(%rdx), %eax
        cmpl    $117, %eax
        je      ps_str__u
        movl    $34, %ecx
        cmpl    $34, %eax
        je      ps_str__estore
        movl    $92, %ecx
        cmpl    $92, %eax
        je      ps_str__estore
        movl    $47, %ecx
        cmpl    $47, %eax
        je      ps_str__estore
        movl    $8, %ecx
        cmpl    $98, %eax
        je      ps_str__estore
        movl    $12, %ecx
        cmpl    $102, %eax
        je      ps_str__estore
        movl    $10, %ecx
        cmpl    $110, %eax
        je      ps_str__estore
        movl    $13, %ecx
        cmpl    $114, %eax
        je      ps_str__estore
        movl    $9, %ecx
        cmpl    $116, %eax
        jne     cl_exhausted
ps_str__estore:
        cmpq    2176(%r14), %r9
        jae     cl_exhausted
        movb    %cl, (%r10,%r9)
        addq    $1, %r9
        addq    $2, %rdx
        jmp     ps_str__copy
ps_str__u:
        movzbl  2(%rdx), %eax
        movzbl  256(%r8,%rax), %eax
        cmpl    $15, %eax
        ja      cl_exhausted
        movzbl  3(%rdx), %ecx
        movzbl  256(%r8,%rcx), %ecx
        cmpl    $15, %ecx
        ja      cl_exhausted
        shll    $4, %eax
        orl     %ecx, %eax
        movzbl  4(%rdx), %ecx
        movzbl  256(%r8,%rcx), %ecx
        cmpl    $15, %ecx
        ja      cl_exhausted
        shll    $4, %eax
        orl     %ecx, %eax
        movzbl  5(%rdx), %ecx
        movzbl  256(%r8,%rcx), %ecx
        cmpl    $15, %ecx
        ja      cl_exhausted
        shll    $4, %eax
        orl     %ecx, %eax
        cmpl    $55296, %eax
        jb      ps_str__ubmp
        cmpl    $57344, %eax
        jae     ps_str__ubmp
        cmpl    $56320, %eax
        jae     ps_str__bad
        cmpb    $92, 6(%rdx)
        jne     ps_str__bad
        cmpb    $117, 7(%rdx)
        jne     ps_str__bad
        movzbl  8(%rdx), %edi
        movzbl  256(%r8,%rdi), %edi
        cmpl    $15, %edi
        ja      cl_exhausted
        movzbl  9(%rdx), %ecx
        movzbl  256(%r8,%rcx), %ecx
        cmpl    $15, %ecx
        ja      cl_exhausted
        shll    $4, %edi
        orl     %ecx, %edi
        movzbl  10(%rdx), %ecx
        movzbl  256(%r8,%rcx), %ecx
        cmpl    $15, %ecx
        ja      cl_exhausted
        shll    $4, %edi
        orl     %ecx, %edi
        movzbl  11(%rdx), %ecx
        movzbl  256(%r8,%rcx), %ecx
        cmpl    $15, %ecx
        ja      cl_exhausted
        shll    $4, %edi
        orl     %ecx, %edi
        subl    $56320, %edi
        cmpl    $1023, %edi
        ja      ps_str__bad
        subl    $55296, %eax
        shll    $10, %eax
        addl    %edi, %eax
        addl    $65536, %eax
        leaq    4(%r9), %rcx
        cmpq    2176(%r14), %rcx
        ja      cl_exhausted
        movl    %eax, %ecx
        shrl    $18, %ecx
        orl     $240, %ecx
        movb    %cl, (%r10,%r9)
        movl    %eax, %ecx
        shrl    $12, %ecx
        andl    $63, %ecx
        orl     $128, %ecx
        movb    %cl, 1(%r10,%r9)
        movl    %eax, %ecx
        shrl    $6, %ecx
        andl    $63, %ecx
        orl     $128, %ecx
        movb    %cl, 2(%r10,%r9)
        andl    $63, %eax
        orl     $128, %eax
        movb    %al, 3(%r10,%r9)
        addq    $4, %r9
        addq    $12, %rdx
        jmp     ps_str__copy
ps_str__ubmp:
        addq    $6, %rdx
        cmpl    $128, %eax
        jae     ps_str__ub2
        cmpq    2176(%r14), %r9
        jae     cl_exhausted
        movb    %al, (%r10,%r9)
        addq    $1, %r9
        jmp     ps_str__copy
ps_str__ub2:
        cmpl    $2048, %eax
        jae     ps_str__ub3
        leaq    2(%r9), %rcx
        cmpq    2176(%r14), %rcx
        ja      cl_exhausted
        movl    %eax, %ecx
        shrl    $6, %ecx
        orl     $192, %ecx
        movb    %cl, (%r10,%r9)
        andl    $63, %eax
        orl     $128, %eax
        movb    %al, 1(%r10,%r9)
        addq    $2, %r9
        jmp     ps_str__copy
ps_str__ub3:
        leaq    3(%r9), %rcx
        cmpq    2176(%r14), %rcx
        ja      cl_exhausted
        movl    %eax, %ecx
        shrl    $12, %ecx
        orl     $224, %ecx
        movb    %cl, (%r10,%r9)
        movl    %eax, %ecx
        shrl    $6, %ecx
        andl    $63, %ecx
        orl     $128, %ecx
        movb    %cl, 1(%r10,%r9)
        andl    $63, %eax
        orl     $128, %eax
        movb    %al, 2(%r10,%r9)
        addq    $3, %r9
        jmp     ps_str__copy
ps_str__utf8:
        movzbl  1(%rdx), %ecx
        cmpl    $224, %eax
        jae     ps_str__u3
        cmpl    $194, %eax
        jb      ps_str__bad
        subl    $128, %ecx
        cmpl    $63, %ecx
        ja      ps_str__bad
        movl    $2, %eax
        jmp     ps_str__uok
ps_str__u3:
        cmpl    $240, %eax
        jae     ps_str__u4
        cmpl    $224, %eax
        je      ps_str__ue0
        cmpl    $237, %eax
        je      ps_str__ued
        subl    $128, %ecx
        cmpl    $63, %ecx
        ja      ps_str__bad
        jmp     ps_str__u3c
ps_str__ue0:
        subl    $160, %ecx
        cmpl    $31, %ecx
        ja      ps_str__bad
        jmp     ps_str__u3c
ps_str__ued:
        subl    $128, %ecx
        cmpl    $31, %ecx
        ja      ps_str__bad
ps_str__u3c:
        movzbl  2(%rdx), %ecx
        subl    $128, %ecx
        cmpl    $63, %ecx
        ja      ps_str__bad
        movl    $3, %eax
        jmp     ps_str__uok
ps_str__u4:
        cmpl    $244, %eax
        ja      ps_str__bad
        je      ps_str__uf4
        cmpl    $240, %eax
        je      ps_str__uf0
        subl    $128, %ecx
        cmpl    $63, %ecx
        ja      ps_str__bad
        jmp     ps_str__u4c
ps_str__uf0:
        subl    $144, %ecx
        cmpl    $47, %ecx
        ja      ps_str__bad
        jmp     ps_str__u4c
ps_str__uf4:
        subl    $128, %ecx
        cmpl    $15, %ecx
        ja      ps_str__bad
ps_str__u4c:
        movzbl  2(%rdx), %ecx
        subl    $128, %ecx
        cmpl    $63, %ecx
        ja      ps_str__bad
        movzbl  3(%rdx), %ecx
        subl    $128, %ecx
        cmpl    $63, %ecx
        ja      ps_str__bad
        movl    $4, %eax
ps_str__uok:
        testl   %r11d, %r11d
        jne     ps_str__ucopy
        addq    %rax, %rdx
        jmp     ps_str__fast
ps_str__ucopy:
        leaq    (%r9,%rax), %rcx
        cmpq    2176(%r14), %rcx
        ja      cl_exhausted
ps_str__ucl:
        movzbl  (%rdx), %ecx
        movb    %cl, (%r10,%r9)
        addq    $1, %rdx
        addq    $1, %r9
        subl    $1, %eax
        jne     ps_str__ucl
        jmp     ps_str__copy
ps_str__bad:
        movzbl  (%rdx), %eax
        movzbl  (%r8,%rax), %ecx
        cmpl    $1, %ecx
        je      cl_reject
        cmpl    $3, %ecx
        je      cl_exhausted
        cmpl    $2, %ecx
        jne     ps_str__bnext
        cmpb    $32, 1(%rdx)
        jb      cl_exhausted
        addq    $1, %rdx
ps_str__bnext:
        addq    $1, %rdx
        jmp     ps_str__bad
        .size   ps_str, .-ps_str
        .section .rodata

ps_str__cls:
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   3
        .byte   0
        .byte   0
        .byte   1
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   2
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   0
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   4
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   0
        .byte   1
        .byte   2
        .byte   3
        .byte   4
        .byte   5
        .byte   6
        .byte   7
        .byte   8
        .byte   9
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   10
        .byte   11
        .byte   12
        .byte   13
        .byte   14
        .byte   15
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   10
        .byte   11
        .byte   12
        .byte   13
        .byte   14
        .byte   15
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .byte   255
        .size   ps_str__cls, .-ps_str__cls
