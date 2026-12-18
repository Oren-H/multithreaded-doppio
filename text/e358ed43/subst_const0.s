# @function subst_const0

        .text
        .globl  subst_const0
        .type   subst_const0, @function
subst_const0:
        cmpq    56(%r14), %rsp
        jb      cl_exhausted
        movzbl  (%r15,%rdx,4), %eax
        cmpl    $4, %eax
        je      subst_const0__const
        cmpl    $5, %eax
        je      subst_const0__app
        movl    %edx, %eax
        retq
subst_const0__const:
        cmpl    8(%r15,%rdx,4), %edi
        jne     subst_const0__keep
        movl    12(%r15,%rdx,4), %ecx
        movzbl  (%r15,%rcx,4), %eax
        cmpl    $21, %eax
        jne     subst_const0__keep
        cmpq    $0, 8(%r15,%rcx,4)
        jne     subst_const0__keep
        movl    %esi, %eax
        retq
subst_const0__keep:
        movl    %edx, %eax
        retq
subst_const0__app:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $8, %rsp
        movl    %edi, %ebx
        movl    %esi, %ebp
        movl    %edx, %r12d
        movl    4(%r15,%r12,4), %eax
        movl    %eax, (%rsp)
        movl    8(%r15,%r12,4), %eax
        movl    %eax, 4(%rsp)
        cmpl    %r12d, (%rsp)
        jae     cl_exhausted
        cmpl    %r12d, 4(%rsp)
        jae     cl_exhausted
        movl    (%rsp), %edx
        callq   subst_const0
        movl    %eax, %r13d
        movl    %ebx, %edi
        movl    %ebp, %esi
        movl    4(%rsp), %edx
        callq   subst_const0
        cmpl    (%rsp), %r13d
        jne     subst_const0__mk
        cmpl    4(%rsp), %eax
        jne     subst_const0__mk
        movl    %r12d, %eax
        jmp     subst_const0__out
subst_const0__mk:
        movl    %r13d, %edi
        movl    %eax, %esi
        callq   st_mk_app
subst_const0__out:
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   subst_const0, .-subst_const0
