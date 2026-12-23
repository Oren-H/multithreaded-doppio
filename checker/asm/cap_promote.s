# @function cap_promote cap_promote_field cap_promote_kid cap_promote_list cap_promote_rules cap_promote_fire cap_promote_proj cap_promote_go

.text
.globl cap_promote
.type cap_promote, @function
cap_promote:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    addl $1, 532(%r14)
    jb cap_promote__wrap
cap_promote__gen:
    movq 2104(%r14), %rax
    movq %rax, 72(%r14)
    movq 2112(%r14), %rax
    movq %rax, 80(%r14)
    movq %rax, 88(%r14)
    subq $3, 88(%r14)
    movq 1272(%r14), %r12
cap_promote__crec:
    cmpq 1256(%r14), %r12
    jae cap_promote__done
    movq %r12, %rbx
    movl 4(%rbx), %ebp
    movzbl 0(%rbx), %r13d
    movl $8, %edi
    callq cap_promote_field
    movl $16, %edi
    callq cap_promote_field
    movl 12(%rbx), %edi
    callq cap_promote_list
    cmpl $2, %r13d
    je cap_promote__value
    cmpl $3, %r13d
    je cap_promote__value
    cmpl $5, %r13d
    je cap_promote__induct
    cmpl $4, %r13d
    je cap_promote__ind
    cmpl $6, %r13d
    je cap_promote__rec
    jmp cap_promote__next
cap_promote__value:
    movl $20, %edi
    callq cap_promote_field
    jmp cap_promote__next
cap_promote__induct:
    movl $20, %edi
    callq cap_promote_field
    jmp cap_promote__next
cap_promote__ind:
    movl 32(%rbx), %edi
    callq cap_promote_list
    movl 36(%rbx), %edi
    callq cap_promote_list
    movl 40(%rbx), %edi
    callq cap_promote_proj
    jmp cap_promote__next
cap_promote__rec:
    movl %ebp, %edx
    shlq $3, %rdx
    addq %rbx, %rdx
    movl 36(%rbx), %edi
    movl 32(%rbx), %esi
    callq cap_promote_rules
    jmp cap_promote__next
cap_promote__next:
    movl %ebp, %eax
    shlq $3, %rax
    addq %rax, %r12
    jmp cap_promote__crec
cap_promote__done:
    movq 1256(%r14), %rax
    movq %rax, 1272(%r14)
    movq 72(%r14), %rax
    movq %rax, 2104(%r14)
    cmpq 2112(%r14), %rax
    jae cap_promote__full
    movl $0, (%r15,%rax,4)
    addq $1, %rax
    cmpq 2112(%r14), %rax
    jae cap_promote__full
    movl $0, (%r15,%rax,4)
cap_promote__full:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq

cap_promote__wrap:
    callq walk_wrap
    jmp cap_promote__gen
.size cap_promote, .-cap_promote
.globl cap_promote_field
.type cap_promote_field, @function
cap_promote_field:
    movl (%rbx,%rdi), %eax
    cmpq 2048(%r14), %rax
    jb cap_promote_field__ret
    pushq %rdi
    movl %eax, %edi
    callq cap_promote_go
    popq %rdi
    movl %eax, (%rbx,%rdi)
cap_promote_field__ret:
    retq

.size cap_promote_field, .-cap_promote_field
.globl cap_promote_kid
.type cap_promote_kid, @function
cap_promote_kid:
    cmpq 2048(%r14), %rdi
    jb cap_promote_kid__keep
    jmp cap_promote_go
cap_promote_kid__keep:
    movq %rdi, %rax
    retq

.size cap_promote_kid, .-cap_promote_kid
.globl cap_promote_list
.type cap_promote_list, @function
cap_promote_list:
    testl %edi, %edi
    je cap_promote_list__ret
    movq 1248(%r14), %rax
    movl %edi, %edi
    leaq (%rax,%rdi,8), %rax
    pushq %rbx
    pushq %rbp
    subq $8, %rsp
    movq %rax, %rbx
    movl (%rbx), %ebp
    addq $4, %rbx
cap_promote_list__loop:
    testl %ebp, %ebp
    je cap_promote_list__out
    movl (%rbx), %eax
    cmpq 2048(%r14), %rax
    jb cap_promote_list__skip
    movl %eax, %edi
    callq cap_promote_go
    movl %eax, (%rbx)
cap_promote_list__skip:
    addq $4, %rbx
    subl $1, %ebp
    jmp cap_promote_list__loop
cap_promote_list__out:
    addq $8, %rsp
    popq %rbp
    popq %rbx
cap_promote_list__ret:
    retq

.size cap_promote_list, .-cap_promote_list
.globl cap_promote_rules
.type cap_promote_rules, @function
cap_promote_rules:
    testl %edi, %edi
    je cap_promote_rules__ret
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq %rdx, %rbx
    movq 1248(%r14), %rax
    movl %edi, %edi
    leaq (%rax,%rdi,8), %r13
    movl %esi, %ebp
    xorl %r12d, %r12d
cap_promote_rules__loop:
    cmpq %rbp, %r12
    jae cap_promote_rules__fire
    movl 0(%r13), %edi
    callq cap_promote_kid
    movl %eax, 0(%r13)
    movl 8(%r13), %edi
    callq cap_promote_kid
    movl %eax, 8(%r13)
    addq $16, %r13
    addq $1, %r12
    jmp cap_promote_rules__loop
cap_promote_rules__fire:
    cmpq %rbx, %r13
    jae cap_promote_rules__out
    movq %r13, %rdi
    callq cap_promote_fire
cap_promote_rules__out:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
cap_promote_rules__ret:
    retq

.size cap_promote_rules, .-cap_promote_rules
.globl cap_promote_fire
.type cap_promote_fire, @function
cap_promote_fire:
    movzbl (%rdi), %eax
    cmpl $1, %eax
    je cap_promote_fire__go
    cmpl $2, %eax
    je cap_promote_fire__go
    retq
cap_promote_fire__go:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq %rdi, %rbx
    movzbl (%rbx), %r13d
    movl 4(%rbx), %ebp
    xorl %r12d, %r12d
cap_promote_fire__lev:
    cmpq %rbp, %r12
    jae cap_promote_fire__pins
    leaq 8(%rbx,%r12,4), %rax
    pushq %rax
    pushq %rax
    movl (%rax), %edi
    callq cap_promote_kid
    popq %rcx
    popq %rcx
    movl %eax, (%rcx)
    addq $1, %r12
    jmp cap_promote_fire__lev
cap_promote_fire__pins:
    cmpl $1, %r13d
    jne cap_promote_fire__out
    movq %rbp, %rax
    addq $1, %rax
    andq $-2, %rax
    leaq 8(%rbx,%rax,4), %rbx
    movl (%rbx), %ebp
    addq $4, %rbx
    xorl %r12d, %r12d
cap_promote_fire__pin:
    cmpq %rbp, %r12
    jae cap_promote_fire__out
    leaq (%rbx,%r12,4), %rax
    pushq %rax
    pushq %rax
    movl (%rax), %edi
    callq cap_promote_kid
    popq %rcx
    popq %rcx
    movl %eax, (%rcx)
    addq $1, %r12
    jmp cap_promote_fire__pin
cap_promote_fire__out:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq

.size cap_promote_fire, .-cap_promote_fire
.globl cap_promote_proj
.type cap_promote_proj, @function
cap_promote_proj:
    testl %edi, %edi
    je cap_promote_proj__ret
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r12
    subq $8, %rsp
    movq 1248(%r14), %rax
    movl %edi, %edi
    leaq (%rax,%rdi,8), %rbx
    movl 4(%rbx), %ebp
    movl 0(%rbx), %edi
    callq cap_promote_kid
    movl %eax, 0(%rbx)
    xorl %r12d, %r12d
cap_promote_proj__loop:
    cmpq %rbp, %r12
    jae cap_promote_proj__out
    leaq 16(%rbx,%r12,4), %rax
    pushq %rax
    pushq %rax
    movl (%rax), %edi
    callq cap_promote_kid
    popq %rcx
    popq %rcx
    movl %eax, (%rcx)
    addq $1, %r12
    jmp cap_promote_proj__loop
cap_promote_proj__out:
    addq $8, %rsp
    popq %r12
    popq %r12
    popq %rbp
    popq %rbx
cap_promote_proj__ret:
    retq

.size cap_promote_proj, .-cap_promote_proj
.globl cap_promote_go
.type cap_promote_go, @function
cap_promote_go:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movabsq $11400714819323198485, %rcx
    imulq %rdi, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq 928(%r14), %rcx
    cmpq %rdi, 14680064(%rcx)
    jne cap_promote_go__miss
    movl 532(%r14), %eax
    cmpl %eax, 14680072(%rcx)
    jne cap_promote_go__miss
    movl 14680076(%rcx), %eax
    retq
cap_promote_go__miss:
    pushq %rbx
    movq %rdi, %rbx
    movl (%r15,%rbx,4), %eax
    andl $255, %eax
    cmpl $5, %eax
    je cap_promote_go__app
    cmpl $6, %eax
    je cap_promote_go__lam
    cmpl $7, %eax
    je cap_promote_go__pi
    cmpl $4, %eax
    je cap_promote_go__const
    cmpl $3, %eax
    je cap_promote_go__sort
    cmpl $1, %eax
    je cap_promote_go__bvar
    cmpl $2, %eax
    je cap_promote_go__fvar
    cmpl $8, %eax
    je cap_promote_go__let
    cmpl $11, %eax
    je cap_promote_go__proj
    cmpl $9, %eax
    je cap_promote_go__natlit
    cmpl $10, %eax
    je cap_promote_go__strlit
    cmpl $16, %eax
    je cap_promote_go__lzero
    cmpl $17, %eax
    je cap_promote_go__lsucc
    cmpl $18, %eax
    je cap_promote_go__lmax
    cmpl $19, %eax
    je cap_promote_go__limax
    cmpl $20, %eax
    je cap_promote_go__lparam
    cmpl $21, %eax
    je cap_promote_go__llist
    cmpl $24, %eax
    je cap_promote_go__nanon
    cmpl $25, %eax
    je cap_promote_go__nstr
    cmpl $26, %eax
    je cap_promote_go__nnum
    cmpl $28, %eax
    je cap_promote_go__tstr
    jmp cl_exhausted

cap_promote_go__app:
    movl 4(%r15,%rbx,4), %edi
    callq cap_promote_kid
    pushq %rax
    pushq %rax
    movl 8(%r15,%rbx,4), %edi
    callq cap_promote_kid
    movq %rax, %rsi
    popq %rdi
    popq %rdi
    callq st_mk_app
    jmp cap_promote_go__out
cap_promote_go__lam:
    movl 4(%r15,%rbx,4), %edi
    callq cap_promote_kid
    pushq %rax
    pushq %rax
    movl 8(%r15,%rbx,4), %edi
    callq cap_promote_kid
    movq %rax, %rsi
    popq %rdi
    popq %rdi
    callq st_mk_lam
    jmp cap_promote_go__out
cap_promote_go__pi:
    movl 4(%r15,%rbx,4), %edi
    callq cap_promote_kid
    pushq %rax
    pushq %rax
    movl 8(%r15,%rbx,4), %edi
    callq cap_promote_kid
    movq %rax, %rsi
    popq %rdi
    popq %rdi
    callq st_mk_pi
    jmp cap_promote_go__out

cap_promote_go__const:
    movl 8(%r15,%rbx,4), %edi
    callq cap_promote_kid
    pushq %rax
    pushq %rax
    movl 12(%r15,%rbx,4), %edi
    callq cap_promote_kid
    movq %rax, %rsi
    popq %rdi
    popq %rdi
    callq st_mk_const
    jmp cap_promote_go__out

cap_promote_go__sort:
    movl 8(%r15,%rbx,4), %edi
    callq cap_promote_kid
    movq %rax, %rdi
    callq st_mk_sort
    jmp cap_promote_go__out
cap_promote_go__lsucc:
    movl 8(%r15,%rbx,4), %edi
    callq cap_promote_kid
    movq %rax, %rdi
    callq st_mk_lsucc
    jmp cap_promote_go__out
cap_promote_go__lparam:
    movl 8(%r15,%rbx,4), %edi
    callq cap_promote_kid
    movq %rax, %rdi
    callq st_mk_lparam
    jmp cap_promote_go__out
cap_promote_go__strlit:
    cmpl $0, 12(%r15,%rbx,4)
    jne cap_promote_go__bytelit
    movl 8(%r15,%rbx,4), %edi
    callq cap_promote_kid
    movq %rax, %rdi
    callq st_mk_strlit
    jmp cap_promote_go__out
cap_promote_go__bytelit:
    movl 8(%r15,%rbx,4), %edi
    callq cap_promote_kid
    movq %rax, %rdi
    callq st_mk_bytelit
    jmp cap_promote_go__out

cap_promote_go__lmax:
    movl 8(%r15,%rbx,4), %edi
    callq cap_promote_kid
    pushq %rax
    pushq %rax
    movl 12(%r15,%rbx,4), %edi
    callq cap_promote_kid
    movq %rax, %rsi
    popq %rdi
    popq %rdi
    callq st_mk_lmax
    jmp cap_promote_go__out
cap_promote_go__limax:
    movl 8(%r15,%rbx,4), %edi
    callq cap_promote_kid
    pushq %rax
    pushq %rax
    movl 12(%r15,%rbx,4), %edi
    callq cap_promote_kid
    movq %rax, %rsi
    popq %rdi
    popq %rdi
    callq st_mk_limax
    jmp cap_promote_go__out

cap_promote_go__bvar:
    movl 8(%r15,%rbx,4), %edi
    callq st_mk_bvar
    jmp cap_promote_go__out
cap_promote_go__lzero:
    callq st_mk_lzero
    jmp cap_promote_go__out
cap_promote_go__nanon:
    callq st_mk_nanon
    jmp cap_promote_go__out

cap_promote_go__fvar:
    movl 12(%r15,%rbx,4), %edi
    callq cap_promote_kid
    movq %rax, %rsi
    movl 8(%r15,%rbx,4), %edi
    callq st_mk_fvar
    jmp cap_promote_go__out

cap_promote_go__let:
    movl 8(%r15,%rbx,4), %edi
    callq cap_promote_kid
    pushq %rax
    pushq %rax
    movl 12(%r15,%rbx,4), %edi
    callq cap_promote_kid
    pushq %rax
    pushq %rax
    movl 24(%r15,%rbx,4), %edi
    callq cap_promote_kid
    movq %rax, %rdx
    popq %rsi
    popq %rsi
    popq %rdi
    popq %rdi
    callq st_mk_let
    jmp cap_promote_go__out

cap_promote_go__proj:
    movl 8(%r15,%rbx,4), %edi
    callq cap_promote_kid
    pushq %rax
    pushq %rax
    movl 12(%r15,%rbx,4), %edi
    callq cap_promote_kid
    movq %rax, %rdx
    popq %rdi
    popq %rdi
    movq 24(%r15,%rbx,4), %rsi
    callq st_mk_proj
    jmp cap_promote_go__out

cap_promote_go__nstr:
    movl 8(%r15,%rbx,4), %edi
    callq cap_promote_kid
    pushq %rax
    pushq %rax
    movl 12(%r15,%rbx,4), %edi
    callq cap_promote_kid
    movq %rax, %rsi
    popq %rdi
    popq %rdi
    callq st_mk_nstr
    jmp cap_promote_go__out

cap_promote_go__nnum:
    movl 8(%r15,%rbx,4), %edi
    callq cap_promote_kid
    movq %rax, %rdi
    movq 24(%r15,%rbx,4), %rsi
    callq st_mk_nnum
    jmp cap_promote_go__out

cap_promote_go__natlit:
    movq (%r15,%rbx,4), %rax
    testl $2048, %eax
    jne cap_promote_go__bignat
    movq 8(%r15,%rbx,4), %rdi
    callq st_mk_natlit
    jmp cap_promote_go__out
cap_promote_go__bignat:
    movl 8(%r15,%rbx,4), %ecx
    movq 8(%r15,%rcx,4), %rdx
    movq %rdx, %r9
    shlq $3, %r9
    addq $15, %r9
    andq $-16, %r9
    movq %rsp, %r8
    subq 56(%r14), %r8
    jb cl_exhausted
    cmpq %r8, %r9
    ja cl_exhausted
    subq %r9, %rsp
    leaq 16(%r15,%rcx,4), %rsi
    movq %rsp, %rdi
    movq %rdx, %r10
cap_promote_go__bignat_copy:
    testq %r10, %r10
    je cap_promote_go__bignat_mk
    movq (%rsi), %rax
    movq %rax, (%rdi)
    addq $8, %rsi
    addq $8, %rdi
    subq $1, %r10
    jmp cap_promote_go__bignat_copy
cap_promote_go__bignat_mk:
    movq %rsp, %rdi
    movq %rdx, %rsi
    movq %r9, %rbx
    callq st_mk_bignat
    addq %rbx, %rsp
    jmp cap_promote_go__ret

cap_promote_go__tstr:
    movq 8(%r15,%rbx,4), %rdx
    movq %rdx, %r9
    addq $15, %r9
    andq $-16, %r9
    movq %rsp, %r8
    subq 56(%r14), %r8
    jb cl_exhausted
    cmpq %r8, %r9
    ja cl_exhausted
    subq %r9, %rsp
    leaq 16(%r15,%rbx,4), %rsi
    movq %rsp, %rdi
    movq %rdx, %r10
cap_promote_go__tstr_copy:
    testq %r10, %r10
    je cap_promote_go__tstr_mk
    movb (%rsi), %al
    movb %al, (%rdi)
    addq $1, %rsi
    addq $1, %rdi
    subq $1, %r10
    jmp cap_promote_go__tstr_copy
cap_promote_go__tstr_mk:
    movq %rsp, %rdi
    movq %rdx, %rsi
    movq %r9, %rbx
    callq st_intern_str
    addq %rbx, %rsp
    jmp cap_promote_go__ret

cap_promote_go__llist:
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r13
    movq 8(%r15,%rbx,4), %rbp
    movq %rbp, %r9
    shlq $2, %r9
    addq $15, %r9
    andq $-16, %r9
    movq %rsp, %r8
    subq 56(%r14), %r8
    jb cl_exhausted
    cmpq %r8, %r9
    ja cl_exhausted
    subq %r9, %rsp
    movq %rsp, %r13
    leaq 16(%r15,%rbx,4), %r12
    xorl %eax, %eax
    pushq %rax
    pushq %rax
cap_promote_go__llist_loop:
    movq (%rsp), %rax
    cmpq %rbp, %rax
    jae cap_promote_go__llist_mk
    movl (%r12,%rax,4), %edi
    callq cap_promote_kid
    movq (%rsp), %rcx
    movl %eax, (%r13,%rcx,4)
    addq $1, %rcx
    movq %rcx, (%rsp)
    jmp cap_promote_go__llist_loop
cap_promote_go__llist_mk:
    movq %r13, %rdi
    movq %rbp, %rsi
    callq st_mk_llist
    movq %r13, %rsp
    movq %rbp, %r9
    shlq $2, %r9
    addq $15, %r9
    andq $-16, %r9
    addq %r9, %rsp
    popq %r13
    popq %r13
    popq %r12
    popq %rbp
    jmp cap_promote_go__out

cap_promote_go__out:
    movabsq $11400714819323198485, %rcx
    imulq %rbx, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq 928(%r14), %rcx
    movq %rbx, 14680064(%rcx)
    movl 532(%r14), %edx
    movl %edx, 14680072(%rcx)
    movl %eax, 14680076(%rcx)
cap_promote_go__ret:
    popq %rbx
    retq
.size cap_promote_go, .-cap_promote_go
