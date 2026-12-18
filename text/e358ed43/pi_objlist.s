# @function pi_objlist

        .text
        .globl  pi_objlist
        .type   pi_objlist, @function
pi_objlist:
        cmpq    56(%r14), %rsp
        jb      cl_exhausted
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $8, %rsp
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movl    %edx, %r12d
        movl    %edx, %edi
        callq   pi_desc
        movq    16(%rax), %rax
        shlq    $3, %rax
        movq    %rax, (%rsp)
        cmpl    $4, %r12d
        je      pi_objlist__rulearea
        movq    784(%r14), %rax
        jmp     pi_objlist__start
pi_objlist__rulearea:
        movq    808(%r14), %rax
pi_objlist__start:
        movq    %rax, (%rbp)
        xorl    %r13d, %r13d
        cmpb    $91, (%rbx)
        jne     cl_exhausted
        leaq    1(%rbx), %rdi
        callq   ps_skip_ws
        movq    %rdx, %rbx
        cmpb    $93, (%rbx)
        je      pi_objlist__close
pi_objlist__elem:
        movq    (%rsp), %rcx
        cmpl    $4, %r12d
        je      pi_objlist__rulealloc
        movq    784(%r14), %rdx
        movq    792(%r14), %rax
        subq    %rdx, %rax
        cmpq    %rcx, %rax
        jb      cl_exhausted
        addq    %rdx, %rcx
        movq    %rcx, 784(%r14)
        jmp     pi_objlist__read
pi_objlist__rulealloc:
        movq    808(%r14), %rdx
        movq    816(%r14), %rax
        subq    %rdx, %rax
        cmpq    %rcx, %rax
        jb      cl_exhausted
        addq    %rdx, %rcx
        movq    %rcx, 808(%r14)
pi_objlist__read:
        movq    %rbx, %rdi
        movl    %r12d, %esi
        callq   pi_obj
        addq    $1, %r13
        movq    %rdx, %rdi
        callq   ps_skip_ws
        movq    %rdx, %rbx
        cmpb    $44, (%rbx)
        jne     pi_objlist__end
        leaq    1(%rbx), %rdi
        callq   ps_skip_ws
        movq    %rdx, %rbx
        subq    $1, 64(%r14)
        jb      cl_exhausted
        jmp     pi_objlist__elem
pi_objlist__end:
        cmpb    $93, (%rbx)
        jne     cl_exhausted
pi_objlist__close:
        movq    %r13, 8(%rbp)
        leaq    1(%rbx), %rdx
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   pi_objlist, .-pi_objlist
