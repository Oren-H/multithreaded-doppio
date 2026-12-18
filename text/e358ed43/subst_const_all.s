# @function subst_const_all

        .text
        .globl  subst_const_all
        .type   subst_const_all, @function
subst_const_all:
        cmpq    56(%r14), %rsp
        jb      cl_exhausted
        movzbl  (%r15,%rdx,4), %eax
        cmpl    $4, %eax
        je      subst_const_all__const
        cmpl    $5, %eax
        je      subst_const_all__comp
        cmpl    $6, %eax
        je      subst_const_all__comp
        cmpl    $7, %eax
        je      subst_const_all__comp
        cmpl    $8, %eax
        je      subst_const_all__comp
        cmpl    $11, %eax
        je      subst_const_all__comp
        movl    %edx, %eax
        retq
subst_const_all__const:
        cmpl    8(%r15,%rdx,4), %edi
        jne     subst_const_all__keep
        movl    12(%r15,%rdx,4), %ecx
        movzbl  (%r15,%rcx,4), %eax
        cmpl    $21, %eax
        jne     subst_const_all__keep
        cmpq    $0, 8(%r15,%rcx,4)
        jne     subst_const_all__keep
        movl    %esi, %eax
        retq
subst_const_all__keep:
        movl    %edx, %eax
        retq
subst_const_all__comp:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $24, %rsp
        movl    %edi, %ebx
        movl    %esi, %ebp
        movl    %edx, %r12d
        movabsq $11400714819323198485, %rax
        imulq   %r12, %rax
        shrq    $44, %rax
        andq    $-16, %rax
        addq    928(%r14), %rax
        addq    $15728640, %rax
        cmpq    %r12, 0(%rax)
        jne     subst_const_all__miss
        movl    8(%rax), %ecx
        cmpl    532(%r14), %ecx
        jne     subst_const_all__miss
        movl    12(%rax), %eax
        jmp     subst_const_all__out
subst_const_all__miss:
        movzbl  (%r15,%r12,4), %eax
        cmpl    $8, %eax
        je      subst_const_all__w1q
        cmpl    $11, %eax
        je      subst_const_all__w1q
        movl    4(%r15,%r12,4), %eax
        movl    %eax, (%rsp)
        movl    8(%r15,%r12,4), %eax
        movl    %eax, 4(%rsp)
        jmp     subst_const_all__w1d
subst_const_all__w1q:
        movq    8(%r15,%r12,4), %rax
        movq    %rax, (%rsp)
subst_const_all__w1d:
        movzbl  (%r15,%r12,4), %eax
        cmpl    $8, %eax
        je      subst_const_all__let
        cmpl    $11, %eax
        je      subst_const_all__proj
        cmpl    %r12d, (%rsp)
        jae     cl_exhausted
        cmpl    %r12d, 4(%rsp)
        jae     cl_exhausted
        movl    %ebx, %edi
        movl    %ebp, %esi
        movl    (%rsp), %edx
        callq   subst_const_all
        movl    %eax, %r13d
        movl    %ebx, %edi
        movl    %ebp, %esi
        movl    4(%rsp), %edx
        callq   subst_const_all
        movl    %eax, 16(%rsp)
        cmpl    (%rsp), %r13d
        jne     subst_const_all__bin_mk
        cmpl    4(%rsp), %eax
        jne     subst_const_all__bin_mk
        movl    %r12d, %eax
        jmp     subst_const_all__put
subst_const_all__bin_mk:
        movl    %r13d, %edi
        movl    16(%rsp), %esi
        movzbl  (%r15,%r12,4), %eax
        cmpl    $5, %eax
        je      subst_const_all__mk_app
        cmpl    $6, %eax
        je      subst_const_all__mk_lam
        callq   st_mk_pi
        jmp     subst_const_all__put
subst_const_all__mk_app:
        callq   st_mk_app
        jmp     subst_const_all__put
subst_const_all__mk_lam:
        callq   st_mk_lam
        jmp     subst_const_all__put
subst_const_all__let:
        movq    24(%r15,%r12,4), %rax
        movq    %rax, 8(%rsp)
        cmpl    %r12d, (%rsp)
        jae     cl_exhausted
        cmpl    %r12d, 4(%rsp)
        jae     cl_exhausted
        cmpl    %r12d, 8(%rsp)
        jae     cl_exhausted
        movl    %ebx, %edi
        movl    %ebp, %esi
        movl    (%rsp), %edx
        callq   subst_const_all
        movl    %eax, %r13d
        movl    %ebx, %edi
        movl    %ebp, %esi
        movl    4(%rsp), %edx
        callq   subst_const_all
        movl    %eax, 16(%rsp)
        movl    %ebx, %edi
        movl    %ebp, %esi
        movl    8(%rsp), %edx
        callq   subst_const_all
        movl    %eax, 20(%rsp)
        cmpl    (%rsp), %r13d
        jne     subst_const_all__let_mk
        movl    16(%rsp), %ecx
        cmpl    4(%rsp), %ecx
        jne     subst_const_all__let_mk
        cmpl    8(%rsp), %eax
        jne     subst_const_all__let_mk
        movl    %r12d, %eax
        jmp     subst_const_all__put
subst_const_all__let_mk:
        movl    %r13d, %edi
        movl    16(%rsp), %esi
        movl    20(%rsp), %edx
        callq   st_mk_let
        jmp     subst_const_all__put
subst_const_all__proj:
        movq    24(%r15,%r12,4), %rax
        movq    %rax, 8(%rsp)
        cmpl    %r12d, 4(%rsp)
        jae     cl_exhausted
        movl    %ebx, %edi
        movl    %ebp, %esi
        movl    4(%rsp), %edx
        callq   subst_const_all
        cmpl    4(%rsp), %eax
        jne     subst_const_all__proj_mk
        movl    %r12d, %eax
        jmp     subst_const_all__put
subst_const_all__proj_mk:
        movl    %eax, %edx
        movl    (%rsp), %edi
        movq    8(%rsp), %rsi
        callq   st_mk_proj
subst_const_all__put:
        movl    %eax, %r13d
        movabsq $11400714819323198485, %rax
        imulq   %r12, %rax
        shrq    $44, %rax
        andq    $-16, %rax
        addq    928(%r14), %rax
        addq    $15728640, %rax
        movq    %r12, 0(%rax)
        movl    532(%r14), %ecx
        movq    %r13, %rdx
        shlq    $32, %rdx
        orq     %rcx, %rdx
        movq    %rdx, 8(%rax)
        movl    %r13d, %eax
subst_const_all__out:
        addq    $24, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   subst_const_all, .-subst_const_all
