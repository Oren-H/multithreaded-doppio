# @function nat_op_guard

        .text
        .globl  nat_op_guard
        .type   nat_op_guard, @function
nat_op_guard:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $8, %rsp
        movl    %edi, %ebx
        shlq    $5, %rbx
        addq    1080(%r14), %rbx
        movl    8(%rbx), %r13d
        leaq    nat_op_tbl(%rip), %r12
        xorl    %ebp, %ebp
nat_op_guard__find:
        cmpl    $15, %ebp
        jae     cl_exhausted
        movl    (%r12), %eax
        cmpl    (%r14,%rax), %r13d
        je      nat_op_guard__hit
        addq    $48, %r12
        addl    $1, %ebp
        jmp     nat_op_guard__find
nat_op_guard__hit:
        movl    8204(%r14), %edi
        movl    $4, %esi
        movl    8484(%r14), %edx
        movl    $1, %ecx
        callq   nat_shape
        testl   %eax, %eax
        je      nat_op_guard__no
        movl    8208(%r14), %edi
        movl    $5, %esi
        movl    8468(%r14), %edx
        movl    $1, %ecx
        callq   nat_shape
        testl   %eax, %eax
        je      nat_op_guard__no
        movl    8212(%r14), %edi
        movl    $5, %esi
        movl    8488(%r14), %edx
        movl    $1, %ecx
        callq   nat_shape
        testl   %eax, %eax
        je      nat_op_guard__no
        xorl    %ebp, %ebp
nat_op_guard__dep:
        cmpl    16(%r12), %ebp
        jae     nat_op_guard__deps_ok
        movl    20(%r12,%rbp,4), %eax
        movl    (%r14,%rax), %edi
        addl    $1, %ebp
        cmpl    %r13d, %edi
        je      nat_op_guard__dep
        callq   env_find
        testq   %rax, %rax
        je      nat_op_guard__no
        jmp     nat_op_guard__dep
nat_op_guard__deps_ok:
        testl   $1, 4(%r12)
        je      nat_op_guard__stored
        movl    8364(%r14), %edi
        xorl    %esi, %esi
        movl    8516(%r14), %edx
        movl    $1, %ecx
        callq   nat_shape
        testl   %eax, %eax
        je      nat_op_guard__no
        movl    8368(%r14), %edi
        xorl    %esi, %esi
        movl    8516(%r14), %edx
        movl    $1, %ecx
        callq   nat_shape
        testl   %eax, %eax
        je      nat_op_guard__no
nat_op_guard__stored:
        movl    12(%rbx), %eax
        shlq    $3, %rax
        addq    1112(%r14), %rax
        cmpl    $0, (%rax)
        jne     nat_op_guard__no
        movl    8(%r12), %eax
        movl    (%r14,%rax), %eax
        cmpl    16(%rbx), %eax
        jne     nat_op_guard__no
        testl   $2, 4(%r12)
        je      nat_op_guard__yes
        movl    8360(%r14), %edi
        xorl    %esi, %esi
        movl    8484(%r14), %edx
        movl    $1, %ecx
        callq   nat_shape
        testl   %eax, %eax
        je      nat_op_guard__no
nat_op_guard__yes:
        movl    $1, %eax
        jmp     nat_op_guard__out
nat_op_guard__no:
        xorl    %eax, %eax
nat_op_guard__out:
        movq    %r12, %rdx
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   nat_op_guard, .-nat_op_guard

        .section .rodata
        .p2align 3
        .globl  nat_op_tbl
        .type   nat_op_tbl, @object
nat_op_tbl:

        .long   8300
        .long   0
        .long   8488
        .long   14336
        .long   1
        .long   8300
        .long   0
        .long   0
        .long   0
        .long   0
        .long   0
        .long   0

        .long   8304
        .long   0
        .long   8552
        .long   14400
        .long   1
        .long   8304
        .long   0
        .long   0
        .long   0
        .long   0
        .long   0
        .long   0

        .long   8308
        .long   0
        .long   8552
        .long   14464
        .long   2
        .long   8300
        .long   8308
        .long   0
        .long   0
        .long   0
        .long   0
        .long   0

        .long   8312
        .long   0
        .long   8552
        .long   14528
        .long   2
        .long   8304
        .long   8312
        .long   0
        .long   0
        .long   0
        .long   0
        .long   0

        .long   8316
        .long   0
        .long   8552
        .long   14592
        .long   3
        .long   8304
        .long   8312
        .long   8316
        .long   0
        .long   0
        .long   0
        .long   0

        .long   8320
        .long   3
        .long   8556
        .long   14656
        .long   1
        .long   8320
        .long   0
        .long   0
        .long   0
        .long   0
        .long   0
        .long   0

        .long   8324
        .long   3
        .long   8556
        .long   14720
        .long   1
        .long   8324
        .long   0
        .long   0
        .long   0
        .long   0
        .long   0
        .long   0

        .long   8328
        .long   1
        .long   8552
        .long   11392
        .long   4
        .long   8300
        .long   8308
        .long   8324
        .long   8328
        .long   0
        .long   0
        .long   0

        .long   8332
        .long   257
        .long   8552
        .long   11456
        .long   4
        .long   8300
        .long   8308
        .long   8324
        .long   8332
        .long   0
        .long   0
        .long   0

        .long   8336
        .long   513
        .long   8552
        .long   11520
        .long   3
        .long   8324
        .long   8332
        .long   8336
        .long   0
        .long   0
        .long   0
        .long   0

        .long   8340
        .long   769
        .long   8552
        .long   11584
        .long   6
        .long   8304
        .long   8312
        .long   8324
        .long   8328
        .long   8332
        .long   8340
        .long   0

        .long   8344
        .long   1025
        .long   8552
        .long   11648
        .long   7
        .long   8304
        .long   8308
        .long   8312
        .long   8324
        .long   8328
        .long   8332
        .long   8344

        .long   8348
        .long   1281
        .long   8552
        .long   11712
        .long   6
        .long   8304
        .long   8312
        .long   8324
        .long   8328
        .long   8332
        .long   8348
        .long   0

        .long   8352
        .long   1537
        .long   8552
        .long   11776
        .long   4
        .long   8308
        .long   8312
        .long   8324
        .long   8352
        .long   0
        .long   0
        .long   0

        .long   8356
        .long   1793
        .long   8552
        .long   11840
        .long   4
        .long   8308
        .long   8324
        .long   8328
        .long   8356
        .long   0
        .long   0
        .long   0
        .size   nat_op_tbl, .-nat_op_tbl
