# @function rn_ids

        .text
        .globl  rn_ids
        .type   rn_ids, @function
rn_ids:
        leaq    -1(%rdx), %r9
        shlq    $22, %r9
        leaq    54525952(%r14,%r9), %r9
        xorl    %ecx, %ecx
rn_ids__loop:
        cmpq    %rsi, %rcx
        jae     rn_ids__done
        movq    (%rdi,%rcx,8), %rax
        cmpq    $1048576, %rax
        jae     rn_ids__none
        movl    (%r9,%rax,4), %eax
        subq    $1, %rax
        movq    %rax, (%rdi,%rcx,8)
        addq    $1, %rcx
        jmp     rn_ids__loop
rn_ids__none:
        movq    $-1, (%rdi,%rcx,8)
        addq    $1, %rcx
        jmp     rn_ids__loop
rn_ids__done:
        retq
        .size   rn_ids, .-rn_ids
