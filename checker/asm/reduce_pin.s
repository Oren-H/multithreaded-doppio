# @function reduce_pin

        .text
        .globl  reduce_pin
        .type   reduce_pin, @function
reduce_pin:
        pushq   %rbx
        pushq   %r12
        pushq   %r13
        movl    %edi, %ebx
        shlq    $5, %rbx
        addq    1080(%r14), %rbx
        movl    20(%rbx), %r13d
        xorl    %r12d, %r12d
        movl    8(%rbx), %edi
        cmpl    8420(%r14), %edi
        jne     reduce_pin__op_bool
        movl    $1, %r12d
        leaq    13824(%r14), %rcx
        jmp     reduce_pin__stored
reduce_pin__op_bool:
        leaq    13952(%r14), %rcx
reduce_pin__stored:
        movl    12(%rbx), %esi
        shlq    $3, %rsi
        addq    1112(%r14), %rsi
        movl    16(%rbx), %edx
        callq   pin_matches
        testl   %eax, %eax
        je      cl_decline
        testl   %r12d, %r12d
        je      reduce_pin__elem_bool
        movl    8204(%r14), %edi
        jmp     reduce_pin__elem_find
reduce_pin__elem_bool:
        movl    8360(%r14), %edi
reduce_pin__elem_find:
        callq   env_find
        testq   %rax, %rax
        je      cl_decline
        movzbl  0(%rax), %ecx
        cmpl    $4, %ecx
        jne     cl_decline
        movl    12(%rax), %esi
        shlq    $3, %rsi
        addq    %rdx, %rsi
        movl    8(%rax), %edi
        movl    16(%rax), %edx
        testl   %r12d, %r12d
        je      reduce_pin__elem_pin_bool
        leaq    9088(%r14), %rcx
        jmp     reduce_pin__elem_match
reduce_pin__elem_pin_bool:
        leaq    13696(%r14), %rcx
reduce_pin__elem_match:
        callq   pin_matches
        testl   %eax, %eax
        je      cl_decline
        testl   %r12d, %r12d
        je      reduce_pin__guard_bool
        movl    8544(%r14), %edi
        jmp     reduce_pin__guard
reduce_pin__guard_bool:
        movl    8548(%r14), %edi
reduce_pin__guard:
        callq   pin_term_guard
        testl   %eax, %eax
        je      cl_decline
        movl    %r13d, %edi
        testl   %r12d, %r12d
        je      reduce_pin__val_bool
        movl    8544(%r14), %esi
        jmp     reduce_pin__val
reduce_pin__val_bool:
        movl    8548(%r14), %esi
reduce_pin__val:
        xorl    %edx, %edx
        callq   defeq
        testl   %eax, %eax
        je      cl_decline
        movl    %r13d, %edi
        testl   %r12d, %r12d
        je      reduce_pin__app_bool
        movl    8560(%r14), %esi
        jmp     reduce_pin__app
reduce_pin__app_bool:
        movl    8564(%r14), %esi
reduce_pin__app:
        callq   st_mk_app
        movq    %rax, %rdi
        testl   %r12d, %r12d
        je      reduce_pin__id_bool
        movl    8560(%r14), %esi
        jmp     reduce_pin__id
reduce_pin__id_bool:
        movl    8564(%r14), %esi
reduce_pin__id:
        movl    $1, %edx
        callq   defeq
        testl   %eax, %eax
        je      cl_exhausted
        popq    %r13
        popq    %r12
        popq    %rbx
        retq
        .size   reduce_pin, .-reduce_pin
