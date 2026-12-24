# @function pi_obj
        .text
        .globl  pi_obj
        .type   pi_obj, @function
pi_obj:
        cmpq    56(%r14), %rsp
        jb      cl_exhausted
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $8, %rsp
        movq    %rdi, %rbx
        movq    %rdx, %rbp
        movl    %esi, %edi
        callq   pi_desc
        movq    %rax, %r12
        xorl    %r13d, %r13d
        cmpb    $123, (%rbx)
        jne     cl_reject
        leaq    1(%rbx), %rdi
        callq   ps_skip_ws
        movq    %rdx, %rbx
        cmpb    $125, (%rbx)
        je      pi_obj__close
pi_obj__member:
        movq    %rbx, %rdi
        leaq    32(%r12), %rsi
        movl    (%r12), %edx
        callq   pi_key
        movq    %rdx, %rbx
        shlq    $5, %rax
        leaq    32(%r12,%rax), %rax
        movq    %rax, (%rsp)
        movl    16(%rax), %ecx
        testq   %rcx, %r13
        jne     cl_reject
        orq     %rcx, %r13
        movq    %rbx, %rdi
        callq   ps_skip_ws
        cmpb    $58, (%rdx)
        jne     cl_reject
        leaq    1(%rdx), %rdi
        callq   ps_skip_ws
        movq    %rdx, %rdi
        movq    (%rsp), %rax
        movzbl  21(%rax), %esi
        leaq    (%rbp,%rsi,8), %rsi
        movzbl  20(%rax), %ecx
        cmpl    $1, %ecx
        je      pi_obj__nat
        cmpl    $2, %ecx
        je      pi_obj__bool
        cmpl    $3, %ecx
        je      pi_obj__natlist
        movzbl  22(%rax), %edx
        callq   pi_objlist
        jmp     pi_obj__after
pi_obj__natlist:
        movzbl  23(%rax), %edx
        callq   pi_natlist
        jmp     pi_obj__after
pi_obj__nat:
        movzbl  23(%rax), %esi
        testl   %esi, %esi
        je      pi_obj__num
        callq   ps_id
        jmp     pi_obj__store
pi_obj__num:
        callq   ps_nat
        jmp     pi_obj__store
pi_obj__bool:
        callq   pi_bool
pi_obj__store:
        movq    (%rsp), %rcx
        movzbl  21(%rcx), %ecx
        movq    %rax, (%rbp,%rcx,8)
pi_obj__after:
        movq    %rdx, %rdi
        callq   ps_skip_ws
        movq    %rdx, %rbx
        cmpb    $44, (%rbx)
        jne     pi_obj__end
        leaq    1(%rbx), %rdi
        callq   ps_skip_ws
        movq    %rdx, %rbx
        subq    $1, 64(%r14)
        jb      cl_exhausted
        jmp     pi_obj__member
pi_obj__end:
        cmpb    $125, (%rbx)
        jne     cl_reject
pi_obj__close:
        movq    8(%r12), %rcx
        movq    %r13, %rax
        andq    %rcx, %rax
        cmpq    %rcx, %rax
        jne     cl_reject
        movq    %r13, (%rbp)
        movq    %r13, %rax
        leaq    1(%rbx), %rdx
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   pi_obj, .-pi_obj
