# @function pv_recs

        .text
        .globl  pv_recs
        .type   pv_recs, @function
pv_recs:
        movq    16(%rdi), %rax
        movq    24(%rdi), %rcx
pv_recs__nest:
        testq   %rcx, %rcx
        je      pv_recs__flat
        cmpq    $0, 96(%rax)
        jne     pv_recs__none
        addq    $160, %rax
        subq    $1, %rcx
        jmp     pv_recs__nest
pv_recs__none:
        retq
pv_recs__flat:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $24, %rsp
        movq    %rdi, %rbp
        movq    %rsi, %r12
        movq    48(%rbp), %rbx
        movq    56(%rbp), %rax
        movq    %rax, (%rsp)
pv_recs__rec:
        cmpq    $0, (%rsp)
        je      pv_recs__ret
        cmpq    88(%rbx), %r12
        jne     cl_reject
        movq    24(%rbp), %rax
        cmpq    80(%rbx), %rax
        jne     cl_reject
        movq    40(%rbp), %rax
        cmpq    72(%rbx), %rax
        jne     cl_reject
        movq    56(%rbx), %rcx
        movzbl  (%r15,%rcx,4), %eax
        cmpl    $25, %eax
        jne     pv_recs__next
        movl    12(%r15,%rcx,4), %edx
        movzbl  (%r15,%rdx,4), %eax
        cmpl    $28, %eax
        jne     pv_recs__next
        cmpq    $3, 8(%r15,%rdx,4)
        jne     pv_recs__next
        cmpq    $6514034, 16(%r15,%rdx,4)
        jne     pv_recs__next
        movl    8(%r15,%rcx,4), %eax
        movq    %rax, 16(%rsp)
        movq    16(%rbp), %r13
        movq    24(%rbp), %rax
        movq    %rax, 8(%rsp)
pv_recs__ty:
        cmpq    $0, 8(%rsp)
        je      pv_recs__next
        movq    16(%rsp), %rax
        cmpq    80(%r13), %rax
        jne     pv_recs__tynext
        movq    112(%r13), %rdi
        callq   pv_tele
        testl   %edx, %edx
        je      pv_recs__tynext
        subq    %r12, %rax
        jb      cl_reject
        cmpq    64(%rbx), %rax
        jne     cl_reject
pv_recs__tynext:
        addq    $160, %r13
        subq    $1, 8(%rsp)
        jmp     pv_recs__ty
pv_recs__next:
        addq    $120, %rbx
        subq    $1, (%rsp)
        jmp     pv_recs__rec
pv_recs__ret:
        addq    $24, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   pv_recs, .-pv_recs
