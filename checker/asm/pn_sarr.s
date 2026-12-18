# @function pn_sarr

        .text
        .globl  pn_sarr
        .type   pn_sarr, @function
pn_sarr:
        subq    $8, %rsp
        cmpb    $91, (%rdi)
        jne     cl_exhausted
        addq    $1, %rdi
        cmpb    $93, (%rdi)
        je      pn_sarr__close
pn_sarr__item:
        callq   pn_str
        cmpb    $44, (%rdx)
        jne     pn_sarr__last
        leaq    1(%rdx), %rdi
        jmp     pn_sarr__item
pn_sarr__last:
        movq    %rdx, %rdi
        cmpb    $93, (%rdi)
        jne     cl_exhausted
pn_sarr__close:
        leaq    1(%rdi), %rax
        addq    $8, %rsp
        retq
        .size   pn_sarr, .-pn_sarr
