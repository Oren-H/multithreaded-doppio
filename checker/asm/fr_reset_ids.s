# @function fr_reset_ids

        .text
        .globl  fr_reset_ids
        .type   fr_reset_ids, @function
fr_reset_ids:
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
