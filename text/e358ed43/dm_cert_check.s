# @function dm_cert_check

        .text
        .globl  dm_cert_check
        .type   dm_cert_check, @function
dm_cert_check:
        pushq   %rbx
        pushq   %r12
        pushq   %r13
        subq    $16, %rsp
        movq    %rsi, %rbx
        movl    %edi, %r12d
        callq   dm_cert_guard
        testl   %eax, %eax
        je      dm_cert_check__no
        xorl    %edi, %edi
        movl    8468(%r14), %esi
        callq   st_mk_fvar
        movl    %eax, %r13d
        movl    $1, %edi
        movl    8468(%r14), %esi
        callq   st_mk_fvar
        movl    %eax, (%rsp)
        movl    %r12d, %edi
        movl    %r13d, %esi
        callq   st_mk_app
        movl    %eax, %edi
        movl    (%rsp), %esi
        callq   st_mk_app
        movl    %eax, %r13d
        movl    (%rbx), %eax
        cmpl    $1, %eax
        je      dm_cert_check__one
        cmpl    $2, %eax
        je      dm_cert_check__two
        jmp     dm_cert_check__applied
dm_cert_check__one:
        movl    $2, %edi
        movl    4(%rbx), %esi
        callq   st_mk_fvar
        movl    %r13d, %edi
        movl    %eax, %esi
        callq   st_mk_app
        movl    %eax, %r13d
        jmp     dm_cert_check__applied
dm_cert_check__two:
        movl    $2, %edi
        movl    4(%rbx), %esi
        callq   st_mk_fvar
        movl    %r13d, %edi
        movl    %eax, %esi
        callq   st_mk_app
        movl    %eax, %r13d
        movl    $3, %edi
        movl    8(%rbx), %esi
        callq   st_mk_fvar
        movl    %r13d, %edi
        movl    %eax, %esi
        callq   st_mk_app
        movl    %eax, %r13d
dm_cert_check__applied:
        movl    %r13d, %edi
        xorl    %esi, %esi
        movl    $4, %edx
        callq   infer
        movl    %eax, %edi
        movl    12(%rbx), %esi
        movl    $4, %edx
        callq   defeq
        jmp     dm_cert_check__out
dm_cert_check__no:
        xorl    %eax, %eax
dm_cert_check__out:
        addq    $16, %rsp
        popq    %r13
        popq    %r12
        popq    %rbx
        retq
        .size   dm_cert_check, .-dm_cert_check
