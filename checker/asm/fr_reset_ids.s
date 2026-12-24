# @function fr_reset_ids

        .text
        .globl  fr_reset_ids
        .type   fr_reset_ids, @function
fr_reset_ids:
        cmpl    $0, 3696(%r14)
        jne     cl_exhausted
        movq    1048(%r14), %rcx
        movq    1024(%r14), %rdx
        jmp     fr_reset_ids__nm_t
fr_reset_ids__nm:
        subq    $1, %rcx
        movl    $0, (%rdx,%rcx,4)
fr_reset_ids__nm_t:
        testq   %rcx, %rcx
        jne     fr_reset_ids__nm
        movq    1056(%r14), %rcx
        movq    1032(%r14), %rdx
        jmp     fr_reset_ids__lv_t
fr_reset_ids__lv:
        subq    $1, %rcx
        movl    $0, (%rdx,%rcx,4)
fr_reset_ids__lv_t:
        testq   %rcx, %rcx
        jne     fr_reset_ids__lv
        movq    1064(%r14), %rcx
        movq    1040(%r14), %rdx
        jmp     fr_reset_ids__ex_t
fr_reset_ids__ex:
        subq    $1, %rcx
        movl    $0, (%rdx,%rcx,4)
fr_reset_ids__ex_t:
        testq   %rcx, %rcx
        jne     fr_reset_ids__ex
        movl    $0, 3696(%r14)
        movq    $1, 1048(%r14)
        movq    $1, 1056(%r14)
        movq    $0, 1064(%r14)
        subq    $8, %rsp
        callq   st_mk_nanon
        movq    1024(%r14), %rdx
        movl    %eax, (%rdx)
        callq   st_mk_lzero
        movq    1032(%r14), %rdx
        movl    %eax, (%rdx)
        addq    $8, %rsp
        retq
        .size   fr_reset_ids, .-fr_reset_ids
