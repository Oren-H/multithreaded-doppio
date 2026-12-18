# @function pn_ref

        .text
        .globl  pn_ref
        .type   pn_ref, @function
pn_ref:
        pushq   %rbx
        movq    %rdx, %r8
        movq    %rsi, %r9
        cmpb    $34, (%rdi)
        je      pn_ref__word
        callq   ps_nat
        cmpq    %r9, %rax
        jae     cl_exhausted
        movq    840(%r14), %rcx
        movq    32768(%rcx,%rax,8), %rax
        movq    %rax, %rcx
        shrq    $32, %rcx
        cmpq    %r8, %rcx
        jne     cl_exhausted
        movl    %eax, %eax
        popq    %rbx
        retq
pn_ref__word:
        movq    (%rdi), %rax
        movabsq $281474976710655, %rcx
        andq    %rax, %rcx
        movabsq $37857711251746, %rdx
        cmpq    %rdx, %rcx
        je      pn_ref__anon
        movabsq $72057594037927935, %rcx
        andq    %rax, %rcx
        movabsq $9692686327639074, %rdx
        cmpq    %rdx, %rcx
        jne     cl_exhausted
        cmpq    $2, %r8
        jne     cl_exhausted
        leaq    7(%rdi), %rbx
        callq   st_mk_lzero
        movq    %rbx, %rdx
        popq    %rbx
        retq
pn_ref__anon:
        cmpq    $1, %r8
        jne     cl_exhausted
        leaq    6(%rdi), %rbx
        callq   st_mk_nanon
        movq    %rbx, %rdx
        popq    %rbx
        retq
        .size   pn_ref, .-pn_ref
