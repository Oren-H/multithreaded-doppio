# @function pn_entry

        .text
        .globl  pn_entry
        .type   pn_entry, @function
pn_entry:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $24, %rsp
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    (%rbx), %rax
        movabsq $1099511627775, %rcx
        andq    %rax, %rcx
        movabsq $281474976710655, %rsi
        andq    %rax, %rsi
        movabsq $72057594037927935, %rdi
        andq    %rax, %rdi
        movabsq $189555352155, %rdx
        cmpq    %rdx, %rcx
        je      pn_entry__a
        movabsq $12422752156525147, %rdx
        cmpq    %rdx, %rdi
        je      pn_entry__lam
        movabsq $48526477107803, %rdx
        cmpq    %rdx, %rsi
        je      pn_entry__ns
        movabsq $189555483227, %rdx
        cmpq    %rdx, %rcx
        je      pn_entry__c
        movabsq $48526174593627, %rdx
        cmpq    %rdx, %rsi
        je      pn_entry__fa
        movabsq $189555417691, %rdx
        cmpq    %rdx, %rcx
        je      pn_entry__b
        movabsq $189556335195, %rdx
        cmpq    %rdx, %rcx
        je      pn_entry__p
        movabsq $48526393090651, %rdx
        cmpq    %rdx, %rsi
        je      pn_entry__ln
        movabsq $189556531803, %rdx
        cmpq    %rdx, %rcx
        je      pn_entry__s
        movabsq $48526476976731, %rdx
        cmpq    %rdx, %rsi
        je      pn_entry__ls
        movabsq $48526393221723, %rdx
        cmpq    %rdx, %rsi
        je      pn_entry__nn
        movabsq $48526426645083, %rdx
        cmpq    %rdx, %rsi
        je      pn_entry__lp
        movabsq $189555679835, %rdx
        cmpq    %rdx, %rcx
        je      pn_entry__f
        movabsq $48526242095707, %rdx
        cmpq    %rdx, %rsi
        je      pn_entry__le
        movabsq $48525839442523, %rdx
        cmpq    %rdx, %rsi
        je      pn_entry__lmax
        movabsq $48525772333659, %rdx
        cmpq    %rdx, %rsi
        je      pn_entry__limax
        movabsq $3180230131355230811, %rdx
        cmpq    %rdx, %rax
        je      pn_entry__lstr
        jmp     cl_exhausted

pn_entry__a:
        leaq    5(%rbx), %rdi
        movq    %rbp, %rsi
        movl    $3, %edx
        callq   pn_ref
        movq    %rax, %r12
        cmpb    $44, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rdi
        movq    %rbp, %rsi
        movl    $3, %edx
        callq   pn_ref
        movq    %rax, %r13
        cmpb    $93, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rbx
        movq    %r12, %rdi
        movq    %r13, %rsi
        callq   st_mk_app
        jmp     pn_entry__retexpr

pn_entry__lam:
        leaq    7(%rbx), %rdi
        movq    %rbp, %rsi
        movl    $3, %edx
        callq   pn_ref
        movq    %rax, %r12
        cmpb    $44, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rdi
        movq    %rbp, %rsi
        movl    $3, %edx
        callq   pn_ref
        movq    %rax, %r13
        cmpb    $93, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rbx
        movq    %r12, %rdi
        movq    %r13, %rsi
        callq   st_mk_lam
        jmp     pn_entry__retexpr

pn_entry__ns:
        leaq    6(%rbx), %rdi
        movq    %rbp, %rsi
        movl    $1, %edx
        callq   pn_ref
        movq    %rax, %r12
        cmpb    $44, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rdi
        leaq    2(%rdx), %r13
        callq   pn_str
        cmpb    $93, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rbx
        movq    %r13, %rdi
        movq    %rax, %rsi
        callq   st_intern_str
        movq    %r12, %rdi
        movq    %rax, %rsi
        callq   st_mk_nstr
        movabsq $4294967296, %rcx
        orq     %rcx, %rax
        jmp     pn_entry__ret

pn_entry__c:
        leaq    5(%rbx), %rdi
        movq    %rbp, %rsi
        movl    $1, %edx
        callq   pn_ref
        movq    %rax, %r12
        cmpb    $44, (%rdx)
        jne     cl_exhausted
        cmpb    $91, 1(%rdx)
        jne     cl_exhausted
        leaq    2(%rdx), %rbx
        xorl    %r13d, %r13d
        cmpb    $93, (%rbx)
        je      pn_entry__cend
pn_entry__clist:
        cmpq    $4096, %r13
        jae     cl_exhausted
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movl    $2, %edx
        callq   pn_ref
        movq    840(%r14), %rcx
        movl    %eax, 16384(%rcx,%r13,4)
        addq    $1, %r13
        movq    %rdx, %rbx
        cmpb    $44, (%rbx)
        jne     pn_entry__cend
        addq    $1, %rbx
        jmp     pn_entry__clist
pn_entry__cend:
        cmpb    $93, (%rbx)
        jne     cl_exhausted
        cmpb    $93, 1(%rbx)
        jne     cl_exhausted
        addq    $2, %rbx
        movq    840(%r14), %rdi
        addq    $16384, %rdi
        movq    %r13, %rsi
        callq   st_mk_llist
        movq    %r12, %rdi
        movq    %rax, %rsi
        callq   st_mk_const
        jmp     pn_entry__retexpr

pn_entry__fa:
        leaq    6(%rbx), %rdi
        movq    %rbp, %rsi
        movl    $3, %edx
        callq   pn_ref
        movq    %rax, %r12
        cmpb    $44, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rdi
        movq    %rbp, %rsi
        movl    $3, %edx
        callq   pn_ref
        movq    %rax, %r13
        cmpb    $93, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rbx
        movq    %r12, %rdi
        movq    %r13, %rsi
        callq   st_mk_pi
        jmp     pn_entry__retexpr

pn_entry__b:
        leaq    5(%rbx), %rdi
        callq   ps_nat
        cmpb    $93, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rbx
        movq    %rax, %rdi
        callq   st_mk_bvar
        jmp     pn_entry__retexpr

pn_entry__p:
        leaq    5(%rbx), %rdi
        movq    %rbp, %rsi
        movl    $1, %edx
        callq   pn_ref
        movq    %rax, %r12
        cmpb    $44, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rdi
        callq   ps_nat
        movq    %rax, %r13
        cmpb    $44, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rdi
        movq    %rbp, %rsi
        movl    $3, %edx
        callq   pn_ref
        cmpb    $93, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rbx
        movq    %r12, %rdi
        movq    %r13, %rsi
        movq    %rax, %rdx
        callq   st_mk_proj
        jmp     pn_entry__retexpr

pn_entry__ln:
        leaq    6(%rbx), %rdi
        callq   ps_nat
        cmpb    $93, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rbx
        movq    %rax, %rdi
        callq   st_mk_natlit
        jmp     pn_entry__retexpr

pn_entry__s:
        leaq    5(%rbx), %rdi
        movq    %rbp, %rsi
        movl    $2, %edx
        callq   pn_ref
        cmpb    $93, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rbx
        movq    %rax, %rdi
        callq   st_mk_sort
        jmp     pn_entry__retexpr

pn_entry__ls:
        leaq    6(%rbx), %rdi
        movq    %rbp, %rsi
        movl    $2, %edx
        callq   pn_ref
        cmpb    $93, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rbx
        movq    %rax, %rdi
        callq   st_mk_lsucc
        jmp     pn_entry__retlevel

pn_entry__nn:
        leaq    6(%rbx), %rdi
        movq    %rbp, %rsi
        movl    $1, %edx
        callq   pn_ref
        movq    %rax, %r12
        cmpb    $44, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rdi
        callq   ps_nat
        cmpb    $93, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rbx
        movq    %r12, %rdi
        movq    %rax, %rsi
        callq   st_mk_nnum
        movabsq $4294967296, %rcx
        orq     %rcx, %rax
        jmp     pn_entry__ret

pn_entry__lp:
        leaq    6(%rbx), %rdi
        movq    %rbp, %rsi
        movl    $1, %edx
        callq   pn_ref
        cmpb    $93, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rbx
        movq    %rax, %rdi
        callq   st_mk_lparam
        jmp     pn_entry__retlevel

pn_entry__f:
        leaq    5(%rbx), %rdi
        callq   ps_nat
        movq    %rax, %r12
        cmpb    $44, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rdi
        movq    %rbp, %rsi
        movl    $3, %edx
        callq   pn_ref
        cmpb    $93, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rbx
        movq    %r12, %rdi
        movq    %rax, %rsi
        callq   st_mk_fvar
        jmp     pn_entry__retexpr

pn_entry__le:
        leaq    6(%rbx), %rdi
        movq    %rbp, %rsi
        movl    $3, %edx
        callq   pn_ref
        movq    %rax, %r12
        cmpb    $44, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rdi
        movq    %rbp, %rsi
        movl    $3, %edx
        callq   pn_ref
        movq    %rax, %r13
        cmpb    $44, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rdi
        movq    %rbp, %rsi
        movl    $3, %edx
        callq   pn_ref
        movq    %rax, (%rsp)
        cmpb    $93, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rbx
        movq    %r12, %rdi
        movq    %r13, %rsi
        movq    (%rsp), %rdx
        callq   st_mk_let
        jmp     pn_entry__retexpr

pn_entry__lmax:
        leaq    6(%rbx), %rdi
        movq    %rbp, %rsi
        movl    $2, %edx
        callq   pn_ref
        movq    %rax, %r12
        cmpb    $44, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rdi
        movq    %rbp, %rsi
        movl    $2, %edx
        callq   pn_ref
        cmpb    $93, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rbx
        movq    %r12, %rdi
        movq    %rax, %rsi
        callq   st_mk_lmax
        jmp     pn_entry__retlevel

pn_entry__limax:
        leaq    6(%rbx), %rdi
        movq    %rbp, %rsi
        movl    $2, %edx
        callq   pn_ref
        movq    %rax, %r12
        cmpb    $44, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rdi
        movq    %rbp, %rsi
        movl    $2, %edx
        callq   pn_ref
        cmpb    $93, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rbx
        movq    %r12, %rdi
        movq    %rax, %rsi
        callq   st_mk_limax
        jmp     pn_entry__retlevel

pn_entry__lstr:
        leaq    8(%rbx), %rdi
        leaq    9(%rbx), %r13
        callq   pn_str
        cmpb    $93, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rbx
        movq    %r13, %rdi
        movq    %rax, %rsi
        callq   st_intern_str
        movq    %rax, %rdi
        callq   st_mk_strlit
        jmp     pn_entry__retexpr

pn_entry__retlevel:
        movabsq $8589934592, %rcx
        orq     %rcx, %rax
        jmp     pn_entry__ret
pn_entry__retexpr:
        movabsq $12884901888, %rcx
        orq     %rcx, %rax
pn_entry__ret:
        movq    %rbx, %rdx
        addq    $24, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   pn_entry, .-pn_entry
