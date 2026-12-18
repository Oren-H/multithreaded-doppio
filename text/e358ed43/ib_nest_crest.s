# @function ib_nest_crest ib_nest_canon_crest

.text
.globl ib_nest_crest
.type ib_nest_crest, @function
ib_nest_crest:
    pushq %rbx
    movq %rcx, %rbx
    movq 16(%rbx), %rcx
    callq ib_nest_canon_crest
    testl %eax, %eax
    je ib_nest_crest__out
    movq %rbx, %rdi
    movl %eax, %esi
    callq ib_replace_fvars
ib_nest_crest__out:
    popq %rbx
    retq
.size ib_nest_crest, .-ib_nest_crest
.globl ib_nest_canon_crest
.type ib_nest_canon_crest, @function
ib_nest_canon_crest:
    movq %rcx, %rax
    shrq $32, %rax
    jne cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %rdi
    pushq %rsi
    pushq %rdx
    pushq %r8
    subq $8, %rsp
    movq %rsp, %r13
    movq %rcx, %rbp
    leaq 15(,%rbp,4), %rcx
    andq $-16, %rcx
    movq %rsp, %rax
    subq 56(%r14), %rax
    jb cl_exhausted
    cmpq %rcx, %rax
    jb cl_exhausted
    subq %rcx, %rsp
    movq %rsp, %rbx
    xorl %r12d, %r12d
ib_nest_canon_crest__phs:
    cmpq %rbp, %r12
    jae ib_nest_canon_crest__inst
    callq st_mk_lzero
    movl %eax, %edi
    callq st_mk_sort
    movl %eax, %esi
    movq %r12, %rdi
    callq st_mk_fvar
    movl %eax, (%rbx,%r12,4)
    addq $1, %r12
    jmp ib_nest_canon_crest__phs
ib_nest_canon_crest__inst:
    movq %rbx, %rdi
    movq %rbp, %rsi
    movl 8(%r13), %edx
    callq ib_inst_pis_with
    testl %eax, %eax
    je ib_nest_canon_crest__out
    movl %eax, %r8d
    movq 32(%r13), %rdi
    movq 24(%r13), %rsi
    movl 16(%r13), %edx
    movq %rbp, %rcx
    callq ib_replace_apps
ib_nest_canon_crest__out:
    leaq 40(%r13), %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_nest_canon_crest, .-ib_nest_canon_crest
