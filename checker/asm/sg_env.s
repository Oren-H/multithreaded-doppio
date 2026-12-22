# @function sg_str_env

        .text
        .globl  sg_str_env
        .type   sg_str_env, @function
sg_str_env:
        subq    $8, %rsp
        callq   byte_arr_ok
        testl   %eax, %eax
        je      sg_str_env__no
        movl    8588(%r14), %edi
        xorl    %esi, %esi
        movl    14984(%r14), %edx
        movl    $1, %ecx
        callq   nat_shape
        testl   %eax, %eax
        je      sg_str_env__no
        movl    8304(%r14), %edi
        callq   env_find
        testq   %rax, %rax
        je      sg_str_env__no
        movl    8328(%r14), %edi
        callq   env_find
        testq   %rax, %rax
        je      sg_str_env__no
        movl    8332(%r14), %edi
        callq   env_find
        testq   %rax, %rax
        je      sg_str_env__no
        movl    8324(%r14), %edi
        callq   env_find
        testq   %rax, %rax
        je      sg_str_env__no
        movl    8192(%r14), %edi
        callq   env_find
        testq   %rax, %rax
        je      sg_str_env__no
        movl    8360(%r14), %edi
        callq   env_find
        testq   %rax, %rax
        je      sg_str_env__no
        movl    8364(%r14), %edi
        callq   env_find
        testq   %rax, %rax
        je      sg_str_env__no
        movl    15004(%r14), %edi
        xorl    %esi, %esi
        movl    21388(%r14), %edx
        movl    $1, %ecx
        callq   nat_shape
        testl   %eax, %eax
        je      sg_str_env__no
        movl    21384(%r14), %edi
        callq   env_find
        testq   %rax, %rax
        je      sg_str_env__no
        movzbl  0(%rax), %ecx
        cmpl    $2, %ecx
        jne     sg_str_env__no
        movl    12(%rax), %ecx
        cmpl    $0, (%rdx,%rcx,8)
        jne     sg_str_env__no
        movl    20(%rax), %eax
        jmp     sg_str_env__out
sg_str_env__no:
        xorl    %eax, %eax
sg_str_env__out:
        addq    $8, %rsp
        retq
        .size   sg_str_env, .-sg_str_env
