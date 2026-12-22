# @function rn_line

        .text
        .globl  rn_line
        .type   rn_line, @function
rn_line:
        pushq   %rbx
        movq    %rdi, %rbx
        movq    0(%rbx), %rax
        cmpq    $22, %rax
        je      rn_line__ind
        leaq    16(%rbx), %rdi
        movl    $2, %esi
        movl    $3, %edx
        cmpq    $10, %rax
        je      rn_line__last
        movl    $2, %edx
        cmpq    $4, %rax
        je      rn_line__last
        cmpq    $5, %rax
        je      rn_line__last
        movl    $1, %esi
        cmpq    $3, %rax
        je      rn_line__last
        cmpq    $8, %rax
        je      rn_line__last
        movl    $1, %edx
        cmpq    $1, %rax
        je      rn_line__last
        cmpq    $2, %rax
        je      rn_line__last
        cmpq    $6, %rax
        je      rn_line__last
        cmpq    $7, %rax
        je      rn_line__bind
        cmpq    $15, %rax
        je      rn_line__bind
        cmpq    $16, %rax
        je      rn_line__bind
        cmpq    $24, %rax
        je      rn_line__bind
        leaq    32(%rbx), %rdi
        movl    $2, %esi
        movl    $3, %edx
        cmpq    $11, %rax
        je      rn_line__last
        cmpq    $12, %rax
        je      rn_line__last
        leaq    24(%rbx), %rdi
        movl    $3, %esi
        cmpq    $13, %rax
        je      rn_line__last
rn_line__two:
        leaq    16(%rbx), %rdi
        movl    $1, %esi
        movl    $1, %edx
        callq   rn_ids
        movq    0(%rbx), %rax
        leaq    32(%rbx), %rdi
        movl    $1, %esi
        movl    $3, %edx
        cmpq    $14, %rax
        je      rn_line__last
        movq    24(%rbx), %rdi
        movq    32(%rbx), %rsi
        movl    $2, %edx
        cmpq    $9, %rax
        je      rn_line__last
        movl    $1, %edx
        callq   rn_ids
        movq    0(%rbx), %rax
        leaq    40(%rbx), %rdi
        movl    $1, %esi
        movl    $3, %edx
        cmpq    $17, %rax
        je      rn_line__last
        cmpq    $21, %rax
        je      rn_line__last
        movl    $2, %esi
rn_line__last:
        callq   rn_ids
rn_line__bind:
        movq    0(%rbx), %rax
        movl    $1, %ecx
        cmpq    $3, %rax
        jb      rn_line__new
        movl    $2, %ecx
        cmpq    $7, %rax
        jb      rn_line__new
        movl    $3, %ecx
        cmpq    $17, %rax
        jb      rn_line__new
        cmpq    $24, %rax
        jne     rn_line__ret
rn_line__new:
        movq    8(%rbx), %rax
        cmpq    $1048576, %rax
        jae     cl_decline
        movq    1040(%r14,%rcx,8), %rsi
        cmpq    $1048576, %rsi
        ja      cl_decline
        leaq    -1(%rcx), %rdx
        shlq    $22, %rdx
        leaq    54525952(%r14,%rdx), %rdx
        cmpl    $0, (%rdx,%rax,4)
        jne     cl_reject
        movq    %rsi, 8(%rbx)
        addq    $1, %rsi
        movl    %esi, (%rdx,%rax,4)
        jmp     rn_line__ret
rn_line__ind:
        movq    %rbx, %rdi
        callq   rn_ind
rn_line__ret:
        popq    %rbx
        retq
        .size   rn_line, .-rn_line
