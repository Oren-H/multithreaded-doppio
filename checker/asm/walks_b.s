# @function consts_resolve_b cr_go_b cr_go_set_b ib_mentions_any_b ib_mentions_any_go_b ib_nest_occ_b ib_nest_occ_go_b ib_replace_apps_b ib_replace_apps_go_b ib_fv_map_at_b ib_nest_hole_img_b ib_replace_fvars_b ib_replace_fvars_go_b ib_depth_b ib_depth_go_b inst_lift_b inst_lift_go_b inst_lift_go_e_b leaf_go_b leaf_guard_b leaf_mark_b ib_target_abs_b ib_target_abs_go_b ib_fvar_range_b ib_fvr_go_b
.text
.globl consts_resolve_b
.type consts_resolve_b, @function
consts_resolve_b:
    pushq %rbx
    pushq %r12
    subq $8, %rsp
    xorl %r12d, %r12d
    cmpq $0, 536(%r14)
    sete %r12b
    addl $1, 532(%r14)
    jb consts_resolve_b__wrap
consts_resolve_b__go:
    movq 928(%r14), %rbx
    addq $5242880, %rbx
    movl %edi, %edi
    callq cr_go_b
    addq $8, %rsp
    popq %r12
    popq %rbx
    retq
consts_resolve_b__wrap:
    callq walk_wrap
    jmp consts_resolve_b__go
.size consts_resolve_b, .-consts_resolve_b
.globl cr_go_b
.type cr_go_b, @function
cr_go_b:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 0(%r15,%rdi,4), %eax
    testl $1024, %eax
    je cr_go_b__one
    cmpb $5, %al
    je cr_go_b__c3
cr_go_b__t1:
    cmpb $4, %al
    je cr_go_b__const
    cmpb $6, %al
    je cr_go_b__c3
    cmpb $7, %al
    je cr_go_b__c3
    cmpb $1, %al
    je cr_go_b__one
    cmpb $3, %al
    je cr_go_b__one
    cmpb $2, %al
    je cr_go_b__compound
    cmpb $8, %al
    je cr_go_b__compound
    cmpb $11, %al
    je cr_go_b__compound
    cmpb $9, %al
    je cr_go_b__natlit
    cmpb $10, %al
    je cr_go_b__strlit
    jmp cl_exhausted
cr_go_b__one:
    movl $1, %eax
    retq
cr_go_b__const:
    movl 8(%r15,%rdi,4), %edi
    jmp cr_find
cr_go_b__natlit:
    movl $8204, %edi
    movl $3, %esi
    jmp cr_names
cr_go_b__strlit:
    jmp lit_stored
cr_go_b__compound:
    movabsq $11400714819323198485, %rcx
    imulq %rdi, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq %rbx, %rcx
    cmpq %rdi, 0(%rcx)
    jne cr_go_b__miss
    movl 532(%r14), %edx
    cmpl %edx, 8(%rcx)
    je cr_go_b__one
cr_go_b__miss:
    pushq %rbp
    movq %rdi, %rbp
    cmpb $2, %al
    je cr_go_b__second
    cmpb $11, %al
    je cr_go_b__proj
    movl 8(%r15,%rbp,4), %edi
    callq cr_go_b
    testl %eax, %eax
    je cr_go_b__pop
cr_go_b__second:
    movl 12(%r15,%rbp,4), %edi
    callq cr_go_b
    testl %eax, %eax
    je cr_go_b__pop
    cmpb $8, 0(%r15,%rbp,4)
    jne cr_go_b__mark
    movl 24(%r15,%rbp,4), %edi
    callq cr_go_b
    testl %eax, %eax
    je cr_go_b__pop
    jmp cr_go_b__mark
cr_go_b__c3:
    movabsq $11400714819323198485, %rcx
    imulq %rdi, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq %rbx, %rcx
    cmpq %rdi, 0(%rcx)
    jne cr_go_b__m3
    movl 532(%r14), %edx
    cmpl %edx, 8(%rcx)
    je cr_go_b__one
cr_go_b__m3:
    pushq %rbp
    movq %rdi, %rbp
    movl 4(%r15,%rbp,4), %edi
    testl $1024, 0(%r15,%rdi,4)
    je cr_go_b__k1
    callq cr_go_set_b
    testl %eax, %eax
    je cr_go_b__pop
cr_go_b__k1:
    movl 8(%r15,%rbp,4), %edi
    testl $1024, 0(%r15,%rdi,4)
    je cr_go_b__mark
    callq cr_go_set_b
    testl %eax, %eax
    je cr_go_b__pop
cr_go_b__mark:
    movabsq $11400714819323198485, %rcx
    imulq %rbp, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq %rbx, %rcx
    movq %rbp, 0(%rcx)
    movl 532(%r14), %edx
    movl $1, %eax
    shlq $32, %rax
    orq %rdx, %rax
    movq %rax, 8(%rcx)
    movl $1, %eax
cr_go_b__pop:
    popq %rbp
    retq
cr_go_b__proj:
    movl 8(%r15,%rbp,4), %edi
    callq cr_find
    testl %eax, %eax
    je cr_go_b__pop
    jmp cr_go_b__second
    movq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
.size cr_go_b, .-cr_go_b
.globl cr_go_set_b
.type cr_go_set_b, @function
cr_go_set_b:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 0(%r15,%rdi,4), %eax
    cmpb $5, %al
    je cr_go_b__c3
    jmp cr_go_b__t1
.size cr_go_set_b, .-cr_go_set_b
.globl ib_mentions_any_b
.type ib_mentions_any_b, @function
ib_mentions_any_b:
    addl $1, 532(%r14)
    jb ib_mentions_any_b__wrap
ib_mentions_any_b__run:
    pushq %rbx
    pushq %rbp
    movq %rdi, %rbx
    movq %rsi, %rbp
    movl %edx, %edi
    subq $8, %rsp
    callq ib_mentions_any_go_b
    addq $8, %rsp
    popq %rbp
    popq %rbx
    retq
ib_mentions_any_b__wrap:
    subq $8, %rsp
    callq walk_wrap
    addq $8, %rsp
    jmp ib_mentions_any_b__run
.size ib_mentions_any_b, .-ib_mentions_any_b
.globl ib_mentions_any_go_b
.type ib_mentions_any_go_b, @function
ib_mentions_any_go_b:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 0(%r15,%rdi,4), %eax
    cmpb $4, %al
    je ib_mentions_any_go_b__const
    cmpb $2, %al
    je ib_mentions_any_go_b__memo
    cmpb $5, %al
    je ib_mentions_any_go_b__memo
    cmpb $6, %al
    je ib_mentions_any_go_b__memo
    cmpb $7, %al
    je ib_mentions_any_go_b__memo
    cmpb $8, %al
    je ib_mentions_any_go_b__memo
    cmpb $11, %al
    je ib_mentions_any_go_b__memo
    xorl %eax, %eax
    retq
ib_mentions_any_go_b__const:
    movl 8(%r15,%rdi,4), %edx
    movq %rbx, %rdi
    movq %rbp, %rsi
    subq $8, %rsp
    callq lps_has
    addq $8, %rsp
    retq
ib_mentions_any_go_b__memo:
    movabsq $11400714819323198485, %rcx
    imulq %rdi, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq 928(%r14), %rcx
    addq $1048576, %rcx
    cmpq %rdi, 0(%rcx)
    jne ib_mentions_any_go_b__miss
    movl 532(%r14), %edx
    cmpl %edx, 8(%rcx)
    jne ib_mentions_any_go_b__miss
    movl 12(%rcx), %eax
    retq
ib_mentions_any_go_b__miss:
    pushq %rdi
    pushq %rcx
    pushq %r12
    cmpb $2, %al
    je ib_mentions_any_go_b__fvar
    cmpb $8, %al
    je ib_mentions_any_go_b__let
    cmpb $11, %al
    je ib_mentions_any_go_b__proj
    movl 4(%r15,%rdi,4), %edi
    callq ib_mentions_any_go_b
    movl %eax, %r12d
    movq 16(%rsp), %rdi
    movl 8(%r15,%rdi,4), %edi
    callq ib_mentions_any_go_b
    orl %r12d, %eax
    jmp ib_mentions_any_go_b__put
ib_mentions_any_go_b__fvar:
    movl 12(%r15,%rdi,4), %edi
    callq ib_mentions_any_go_b
    jmp ib_mentions_any_go_b__put
ib_mentions_any_go_b__let:
    movl 8(%r15,%rdi,4), %edi
    callq ib_mentions_any_go_b
    movl %eax, %r12d
    movq 16(%rsp), %rdi
    movl 12(%r15,%rdi,4), %edi
    callq ib_mentions_any_go_b
    orl %eax, %r12d
    movq 16(%rsp), %rdi
    movl 24(%r15,%rdi,4), %edi
    callq ib_mentions_any_go_b
    orl %r12d, %eax
    jmp ib_mentions_any_go_b__put
ib_mentions_any_go_b__proj:
    movl 12(%r15,%rdi,4), %edi
    callq ib_mentions_any_go_b
    movl %eax, %r12d
    movq 16(%rsp), %rdi
    movl 8(%r15,%rdi,4), %edx
    movq %rbx, %rdi
    movq %rbp, %rsi
    callq lps_has
    orl %r12d, %eax
ib_mentions_any_go_b__put:
    popq %r12
    popq %rcx
    popq %rdi
    movq %rdi, 0(%rcx)
    movl 532(%r14), %edx
    movl %edx, 8(%rcx)
    movl %eax, 12(%rcx)
    retq
.size ib_mentions_any_go_b, .-ib_mentions_any_go_b
.globl ib_nest_occ_b
.type ib_nest_occ_b, @function
ib_nest_occ_b:
    addl $1, 532(%r14)
    jb ib_nest_occ_b__wrap
ib_nest_occ_b__run:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    movq %rdi, %rbx
    movq %rsi, %rbp
    movq %rdx, %r12
    movq %rcx, %r13
    movl %r8d, %edi
    subq $8, %rsp
    callq ib_nest_occ_go_b
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
ib_nest_occ_b__wrap:
    subq $8, %rsp
    callq walk_wrap
    addq $8, %rsp
    jmp ib_nest_occ_b__run
.size ib_nest_occ_b, .-ib_nest_occ_b
.globl ib_nest_occ_go_b
.type ib_nest_occ_go_b, @function
ib_nest_occ_go_b:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 0(%r15,%rdi,4), %eax
    cmpb $2, %al
    je ib_nest_occ_go_b__fvar
    cmpb $4, %al
    je ib_nest_occ_go_b__const
    cmpb $5, %al
    je ib_nest_occ_go_b__memo
    cmpb $6, %al
    je ib_nest_occ_go_b__memo
    cmpb $7, %al
    je ib_nest_occ_go_b__memo
    cmpb $8, %al
    je ib_nest_occ_go_b__memo
    cmpb $11, %al
    je ib_nest_occ_go_b__memo
    xorl %eax, %eax
    retq
ib_nest_occ_go_b__fvar:
    movl 8(%r15,%rdi,4), %ecx
    xorl %eax, %eax
    cmpq %r12, %rcx
    jb ib_nest_occ_go_b__ret
    cmpq %r13, %rcx
    jae ib_nest_occ_go_b__ret
    movl $1, %eax
ib_nest_occ_go_b__ret:
    retq
ib_nest_occ_go_b__const:
    movl 8(%r15,%rdi,4), %edx
    movq %rbx, %rdi
    movq %rbp, %rsi
    subq $8, %rsp
    callq lps_has
    addq $8, %rsp
    retq
ib_nest_occ_go_b__memo:
    movabsq $11400714819323198485, %rcx
    imulq %rdi, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq 928(%r14), %rcx
    addq $8388608, %rcx
    cmpq %rdi, 0(%rcx)
    jne ib_nest_occ_go_b__miss
    movl 532(%r14), %edx
    cmpl %edx, 8(%rcx)
    jne ib_nest_occ_go_b__miss
    movl 12(%rcx), %eax
    retq
ib_nest_occ_go_b__miss:
    pushq %rdi
    pushq %rcx
    subq $8, %rsp
    cmpb $8, %al
    je ib_nest_occ_go_b__let
    cmpb $11, %al
    je ib_nest_occ_go_b__proj
    movl 4(%r15,%rdi,4), %edi
    callq ib_nest_occ_go_b
    testl %eax, %eax
    jne ib_nest_occ_go_b__put
    movq 16(%rsp), %rdi
    movl 8(%r15,%rdi,4), %edi
    callq ib_nest_occ_go_b
    jmp ib_nest_occ_go_b__put
ib_nest_occ_go_b__let:
    movl 8(%r15,%rdi,4), %edi
    callq ib_nest_occ_go_b
    testl %eax, %eax
    jne ib_nest_occ_go_b__put
    movq 16(%rsp), %rdi
    movl 12(%r15,%rdi,4), %edi
    callq ib_nest_occ_go_b
    testl %eax, %eax
    jne ib_nest_occ_go_b__put
    movq 16(%rsp), %rdi
    movl 24(%r15,%rdi,4), %edi
    callq ib_nest_occ_go_b
    jmp ib_nest_occ_go_b__put
ib_nest_occ_go_b__proj:
    movl 12(%r15,%rdi,4), %edi
    callq ib_nest_occ_go_b
ib_nest_occ_go_b__put:
    addq $8, %rsp
    popq %rcx
    popq %rdi
    movq %rdi, 0(%rcx)
    movl 532(%r14), %edx
    movl %edx, 8(%rcx)
    movl %eax, 12(%rcx)
    retq
.size ib_nest_occ_go_b, .-ib_nest_occ_go_b
.globl ib_replace_apps_b
.type ib_replace_apps_b, @function
ib_replace_apps_b:
    addl $1, 532(%r14)
    jb ib_replace_apps_b__wrap
ib_replace_apps_b__run:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    movq %rdi, %rbx
    movq %rsi, %rbp
    movl %edx, %r12d
    movq %rcx, %r13
    movl %r8d, %edi
    subq $8, %rsp
    callq ib_replace_apps_go_b
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
ib_replace_apps_b__wrap:
    subq $8, %rsp
    callq walk_wrap
    addq $8, %rsp
    jmp ib_replace_apps_b__run
.size ib_replace_apps_b, .-ib_replace_apps_b
.globl ib_replace_apps_go_b
.type ib_replace_apps_go_b, @function
ib_replace_apps_go_b:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 0(%r15,%rdi,4), %eax
    cmpb $4, %al
    je ib_replace_apps_go_b__const
    cmpb $5, %al
    je ib_replace_apps_go_b__memo
    cmpb $6, %al
    je ib_replace_apps_go_b__memo
    cmpb $7, %al
    je ib_replace_apps_go_b__memo
    cmpb $8, %al
    je ib_replace_apps_go_b__memo
    cmpb $11, %al
    je ib_replace_apps_go_b__memo
    movl %edi, %eax
    retq
ib_replace_apps_go_b__const:
    pushq %rdi
    callq ib_ph_app
    testq %rax, %rax
    je ib_replace_apps_go_b__keep
    movq %rax, %rdi
    callq ib_canon_sub
    testl %eax, %eax
    jne ib_replace_apps_go_b__cret
ib_replace_apps_go_b__keep:
    movl (%rsp), %eax
ib_replace_apps_go_b__cret:
    addq $8, %rsp
    retq
ib_replace_apps_go_b__memo:
    movabsq $11400714819323198485, %rcx
    imulq %rdi, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq 928(%r14), %rcx
    addq $11534336, %rcx
    cmpq %rdi, 0(%rcx)
    jne ib_replace_apps_go_b__miss
    movl 532(%r14), %edx
    cmpl %edx, 8(%rcx)
    jne ib_replace_apps_go_b__miss
    movl 12(%rcx), %eax
    retq
ib_replace_apps_go_b__miss:
    pushq %rdi
    pushq %rcx
    subq $8, %rsp
    cmpb $5, %al
    je ib_replace_apps_go_b__app
    cmpb $8, %al
    je ib_replace_apps_go_b__let
    cmpb $11, %al
    je ib_replace_apps_go_b__proj
    jmp ib_replace_apps_go_b__bin
ib_replace_apps_go_b__app:
    callq ib_ph_app
    testq %rax, %rax
    je ib_replace_apps_go_b__appdesc
    movq %rax, %rdi
    callq ib_canon_sub
    testl %eax, %eax
    jne ib_replace_apps_go_b__put
ib_replace_apps_go_b__appdesc:
    movq 16(%rsp), %rdi
ib_replace_apps_go_b__bin:
    movl 4(%r15,%rdi,4), %edi
    callq ib_replace_apps_go_b
    movl %eax, (%rsp)
    movq 16(%rsp), %rdi
    movl 8(%r15,%rdi,4), %edi
    callq ib_replace_apps_go_b
    movl %eax, %esi
    movl (%rsp), %edi
    movq 16(%rsp), %rax
    movl 0(%r15,%rax,4), %eax
    cmpb $5, %al
    je ib_replace_apps_go_b__mkapp
    cmpb $6, %al
    je ib_replace_apps_go_b__mklam
    callq st_mk_pi
    jmp ib_replace_apps_go_b__put
ib_replace_apps_go_b__mkapp:
    callq st_mk_app
    jmp ib_replace_apps_go_b__put
ib_replace_apps_go_b__mklam:
    callq st_mk_lam
    jmp ib_replace_apps_go_b__put
ib_replace_apps_go_b__let:
    movl 8(%r15,%rdi,4), %edi
    callq ib_replace_apps_go_b
    movl %eax, (%rsp)
    movq 16(%rsp), %rdi
    movl 12(%r15,%rdi,4), %edi
    callq ib_replace_apps_go_b
    movl %eax, 4(%rsp)
    movq 16(%rsp), %rdi
    movl 24(%r15,%rdi,4), %edi
    callq ib_replace_apps_go_b
    movl %eax, %edx
    movl (%rsp), %edi
    movl 4(%rsp), %esi
    callq st_mk_let
    jmp ib_replace_apps_go_b__put
ib_replace_apps_go_b__proj:
    movl 12(%r15,%rdi,4), %edi
    callq ib_replace_apps_go_b
    movl %eax, %edx
    movq 16(%rsp), %rax
    movl 8(%r15,%rax,4), %edi
    movq 24(%r15,%rax,4), %rsi
    callq st_mk_proj
ib_replace_apps_go_b__put:
    addq $8, %rsp
    popq %rcx
    popq %rdi
    movq %rdi, 0(%rcx)
    movl 532(%r14), %edx
    movl %edx, 8(%rcx)
    movl %eax, 12(%rcx)
    retq
.size ib_replace_apps_go_b, .-ib_replace_apps_go_b
.globl ib_replace_fvars_b
.type ib_replace_fvars_b, @function
ib_replace_fvars_b:
    addl $1, 532(%r14)
    jb ib_replace_fvars_b__wrap
ib_replace_fvars_b__run:
    pushq %rbx
    pushq %r12
    movq %rdi, %rbx
    xorl %r12d, %r12d
    cmpq $0, 0(%rbx)
    jne ib_replace_fvars_b__go
    movq 24(%rbx), %r12
    movq %r12, %rax
    shrq $32, %rax
    jne cl_exhausted
ib_replace_fvars_b__go:
    movl %esi, %edi
    subq $8, %rsp
    callq ib_replace_fvars_go_b
    addq $8, %rsp
    popq %r12
    popq %rbx
    retq
ib_replace_fvars_b__wrap:
    subq $8, %rsp
    callq walk_wrap
    addq $8, %rsp
    jmp ib_replace_fvars_b__run
.size ib_replace_fvars_b, .-ib_replace_fvars_b
.globl ib_replace_fvars_go_b
.type ib_replace_fvars_go_b, @function
ib_replace_fvars_go_b:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 0(%r15,%rdi,4), %eax
    cmpb $2, %al
    je ib_replace_fvars_go_b__fvar
    cmpb $5, %al
    je ib_replace_fvars_go_b__memo
    cmpb $6, %al
    je ib_replace_fvars_go_b__memo
    cmpb $7, %al
    je ib_replace_fvars_go_b__memo
    cmpb $8, %al
    je ib_replace_fvars_go_b__memo
    cmpb $11, %al
    je ib_replace_fvars_go_b__memo
    movl %edi, %eax
    retq
ib_replace_fvars_go_b__fvar:
    pushq %rdi
    movl 8(%r15,%rdi,4), %edi
    cmpl $536870912, %edi
    jae cl_exhausted
    callq ib_fv_map_at_b
    popq %rdi
    testl %eax, %eax
    jne ib_replace_fvars_go_b__ret
    movl %edi, %eax
ib_replace_fvars_go_b__ret:
    retq
ib_replace_fvars_go_b__memo:
    movq %r12, %rdx
    shlq $32, %rdx
    orq %rdi, %rdx
    movabsq $11400714819323198485, %rcx
    imulq %rdx, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq 928(%r14), %rcx
    addq $10485760, %rcx
    cmpq %rdx, 0(%rcx)
    jne ib_replace_fvars_go_b__miss
    movl 532(%r14), %esi
    cmpl %esi, 8(%rcx)
    jne ib_replace_fvars_go_b__miss
    movl 12(%rcx), %eax
    retq
ib_replace_fvars_go_b__miss:
    pushq %rdi
    pushq %rcx
    pushq %rdx
    pushq %rbp
    pushq %r13
    cmpb $8, %al
    je ib_replace_fvars_go_b__let
    cmpb $11, %al
    je ib_replace_fvars_go_b__proj
    movl 4(%r15,%rdi,4), %edi
    callq ib_replace_fvars_go_b
    movl %eax, %ebp
    movq 32(%rsp), %rdi
    movl 8(%r15,%rdi,4), %edi
    callq ib_replace_fvars_go_b
    movl %eax, %esi
    movl %ebp, %edi
    movq 32(%rsp), %rax
    movl 0(%r15,%rax,4), %eax
    cmpb $5, %al
    je ib_replace_fvars_go_b__app
    cmpb $6, %al
    je ib_replace_fvars_go_b__lam
    callq st_mk_pi
    jmp ib_replace_fvars_go_b__put
ib_replace_fvars_go_b__app:
    callq st_mk_app
    jmp ib_replace_fvars_go_b__put
ib_replace_fvars_go_b__lam:
    callq st_mk_lam
    jmp ib_replace_fvars_go_b__put
ib_replace_fvars_go_b__let:
    movl 8(%r15,%rdi,4), %edi
    callq ib_replace_fvars_go_b
    movl %eax, %ebp
    movq 32(%rsp), %rdi
    movl 12(%r15,%rdi,4), %edi
    callq ib_replace_fvars_go_b
    movl %eax, %r13d
    movq 32(%rsp), %rdi
    movl 24(%r15,%rdi,4), %edi
    callq ib_replace_fvars_go_b
    movl %eax, %edx
    movl %ebp, %edi
    movl %r13d, %esi
    callq st_mk_let
    jmp ib_replace_fvars_go_b__put
ib_replace_fvars_go_b__proj:
    movl 12(%r15,%rdi,4), %edi
    callq ib_replace_fvars_go_b
    movl %eax, %edx
    movq 32(%rsp), %rax
    movl 8(%r15,%rax,4), %edi
    movq 24(%r15,%rax,4), %rsi
    callq st_mk_proj
ib_replace_fvars_go_b__put:
    popq %r13
    popq %rbp
    popq %rdx
    popq %rcx
    popq %rdi
    movq %rdx, 0(%rcx)
    movl 532(%r14), %esi
    movl %esi, 8(%rcx)
    movl %eax, 12(%rcx)
    retq
.size ib_replace_fvars_go_b, .-ib_replace_fvars_go_b
.globl ib_fv_map_at_b
.type ib_fv_map_at_b, @function
ib_fv_map_at_b:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movq 0(%rbx), %rax
    cmpq $1, %rax
    je ib_fv_map_at_b__key
    cmpq $2, %rax
    je ib_fv_map_at_b__erase
    cmpq $3, %rax
    je ib_fv_map_at_b__canon
    jmp ib_nest_hole_img_b
ib_fv_map_at_b__key:
    movq 16(%rbx), %rcx
    cmpq %rcx, %rdi
    jae ib_fv_map_at_b__hole
    movq 8(%rbx), %rax
    movl (%rax,%rdi,4), %eax
    retq
ib_fv_map_at_b__hole:
    subq %rcx, %rdi
    cmpq 32(%rbx), %rdi
    jae ib_fv_map_at_b__none
    movq 24(%rbx), %rax
    movl (%rax,%rdi,4), %eax
    retq
ib_fv_map_at_b__canon:
    cmpq 16(%rbx), %rdi
    jae ib_fv_map_at_b__none
    movq 8(%rbx), %rax
    movl (%rax,%rdi,4), %eax
    retq
ib_fv_map_at_b__none:
    xorl %eax, %eax
    retq
ib_fv_map_at_b__erase:
    pushq %rdi
    callq st_mk_lzero
    movl %eax, %edi
    callq st_mk_sort
    movl %eax, %esi
    movq (%rsp), %rdi
    callq st_mk_fvar
    addq $8, %rsp
    retq
.size ib_fv_map_at_b, .-ib_fv_map_at_b
.globl ib_nest_hole_img_b
.type ib_nest_hole_img_b, @function
ib_nest_hole_img_b:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbp
    pushq %r13
    pushq %r12
    movq %rdi, %rbp
    movq %r12, %r13
ib_nest_hole_img_b__loop:
    movq 8(%rbx), %rcx
    movl 4(%rcx), %eax
    movl 0(%rcx), %edx
    addq %rdx, %rax
    testq %r13, %r13
    je ib_nest_hole_img_b__root
    leaq -1(%rax,%r13), %rax
    cmpq %rax, %rbp
    je ib_nest_hole_img_b__frame
    subq $1, %r13
    jmp ib_nest_hole_img_b__loop
ib_nest_hole_img_b__root:
    movl 4(%rcx), %edx
    movq %rbp, %rax
    subq %rdx, %rax
    jb ib_nest_hole_img_b__none
    movl 0(%rcx), %edx
    cmpq %rdx, %rax
    jae ib_nest_hole_img_b__none
    movq 8(%rcx), %rdx
    movl (%rdx,%rax,4), %edi
    movl 60(%rcx), %esi
    callq st_mk_const
    movq 8(%rbx), %rcx
    movl %eax, %edi
    movq 32(%rcx), %rsi
    xorl %edx, %edx
    movl 4(%rcx), %ecx
    callq mk_app_n
    jmp ib_nest_hole_img_b__out
ib_nest_hole_img_b__none:
    xorl %eax, %eax
    jmp ib_nest_hole_img_b__out
ib_nest_hole_img_b__frame:
    subq $1, %r13
    movq 16(%rbx), %rax
    movq %r13, %rcx
    shlq $5, %rcx
    leaq 8(%rax,%rcx), %rbp
    movq 16(%rbp), %rcx
    leaq 15(,%rcx,4), %rcx
    andq $-16, %rcx
    movq %rsp, %rax
    subq 56(%r14), %rax
    jb cl_exhausted
    cmpq %rcx, %rax
    jb cl_exhausted
    subq %rcx, %rsp
    movq %r13, %r12
    xorl %r13d, %r13d
ib_nest_hole_img_b__ds:
    cmpq 16(%rbp), %r13
    jae ib_nest_hole_img_b__dsdone
    movq 8(%rbp), %rax
    movl (%rax,%r13,4), %edi
    callq ib_replace_fvars_go_b
    movl %eax, (%rsp,%r13,4)
    addq $1, %r13
    jmp ib_nest_hole_img_b__ds
ib_nest_hole_img_b__dsdone:
    movl 0(%rbp), %edi
    movl 4(%rbp), %esi
    callq st_mk_const
    movl %eax, %edi
    movq %rsp, %rsi
    xorl %edx, %edx
    movq 16(%rbp), %rcx
    callq mk_app_n
    movq 16(%rbp), %rcx
    leaq 15(,%rcx,4), %rcx
    andq $-16, %rcx
    addq %rcx, %rsp
ib_nest_hole_img_b__out:
    popq %r12
    popq %r13
    popq %rbp
    retq
.size ib_nest_hole_img_b, .-ib_nest_hole_img_b
.globl ib_depth_b
.type ib_depth_b, @function
ib_depth_b:
    addl $1, 532(%r14)
    jb ib_depth_b__wrap
ib_depth_b__run:
    subq $8, %rsp
    callq ib_depth_go_b
    addq $8, %rsp
    retq
ib_depth_b__wrap:
    subq $8, %rsp
    callq walk_wrap
    addq $8, %rsp
    jmp ib_depth_b__run
.size ib_depth_b, .-ib_depth_b
.globl ib_depth_go_b
.type ib_depth_go_b, @function
ib_depth_go_b:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 0(%r15,%rdi,4), %eax
    cmpb $5, %al
    je ib_depth_go_b__memo
    cmpb $6, %al
    je ib_depth_go_b__memo
    cmpb $7, %al
    je ib_depth_go_b__memo
    cmpb $8, %al
    je ib_depth_go_b__memo
    cmpb $11, %al
    je ib_depth_go_b__memo
    movl $1, %eax
    retq
ib_depth_go_b__memo:
    movabsq $11400714819323198485, %rcx
    imulq %rdi, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq 928(%r14), %rcx
    addq $9437184, %rcx
    cmpq %rdi, 0(%rcx)
    jne ib_depth_go_b__miss
    movl 532(%r14), %edx
    cmpl %edx, 8(%rcx)
    jne ib_depth_go_b__miss
    movl 12(%rcx), %eax
    retq
ib_depth_go_b__miss:
    pushq %rdi
    pushq %rcx
    pushq %r12
    cmpb $8, %al
    je ib_depth_go_b__let
    cmpb $11, %al
    je ib_depth_go_b__proj
    movl 4(%r15,%rdi,4), %edi
    callq ib_depth_go_b
    movl %eax, %r12d
    movq 16(%rsp), %rdi
    movl 8(%r15,%rdi,4), %edi
    callq ib_depth_go_b
    jmp ib_depth_go_b__max1
ib_depth_go_b__let:
    movl 8(%r15,%rdi,4), %edi
    callq ib_depth_go_b
    movl %eax, %r12d
    movq 16(%rsp), %rdi
    movl 12(%r15,%rdi,4), %edi
    callq ib_depth_go_b
    cmpl %r12d, %eax
    jb ib_depth_go_b__let_b
    movl %eax, %r12d
ib_depth_go_b__let_b:
    movq 16(%rsp), %rdi
    movl 24(%r15,%rdi,4), %edi
    callq ib_depth_go_b
ib_depth_go_b__max1:
    cmpl %r12d, %eax
    jae ib_depth_go_b__inc
    movl %r12d, %eax
ib_depth_go_b__inc:
    addl $1, %eax
    jmp ib_depth_go_b__put
ib_depth_go_b__proj:
    movl 12(%r15,%rdi,4), %edi
    callq ib_depth_go_b
    addl $1, %eax
ib_depth_go_b__put:
    popq %r12
    popq %rcx
    popq %rdi
    movq %rdi, 0(%rcx)
    movl 532(%r14), %edx
    movl %edx, 8(%rcx)
    movl %eax, 12(%rcx)
    retq
.size ib_depth_go_b, .-ib_depth_go_b
.globl inst_lift_b
.type inst_lift_b, @function
inst_lift_b:
    movl %edi, %eax
    movzwl 2(%r15,%rdi,4), %r8d
    cmpq $65535, %r8
    jae inst_lift_b__go
    cmpq %rcx, %r8
    jbe inst_lift_b__ret
inst_lift_b__go:
    cmpq $65535, %rcx
    jae cl_exhausted
    addl $1, 532(%r14)
    jb inst_lift_b__wrap
inst_lift_b__begun:
    movq %rdx, %r8
    shrq $32, %r8
    jne cl_exhausted
    movq %rsi, 472(%r14)
    movl %edx, 480(%r14)
    movl 532(%r14), %r8d
    movl %r8d, 484(%r14)
    movq %rcx, %rsi
    subq $8, %rsp
    callq inst_lift_go_b
    addq $8, %rsp
inst_lift_b__ret:
    retq
inst_lift_b__wrap:
    subq $8, %rsp
    callq walk_wrap
    addq $8, %rsp
    jmp inst_lift_b__begun
.size inst_lift_b, .-inst_lift_b
.globl inst_lift_go_b
.type inst_lift_go_b, @function
inst_lift_go_b:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 0(%r15,%rdi,4), %eax
    cmpb $1, %al
    je inst_lift_go_b__bvar
    movq %rsi, %rdx
    shlq $32, %rdx
    orq %rdi, %rdx
    movabsq $11400714819323198485, %rcx
    imulq %rdx, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq 928(%r14), %rcx
    cmpq %rdx, 4194304(%rcx)
    jne inst_lift_go_b__miss
    movl 484(%r14), %r9d
    cmpl %r9d, 4194312(%rcx)
    jne inst_lift_go_b__miss
    movl 4194316(%rcx), %eax
    retq
inst_lift_go_b__miss:
    pushq %rdx
    pushq %rcx
    cmpb $5, %al
    jne inst_lift_go_b__notapp
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movq %rsi, %rbp
    movl 4(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rbp, %rax
    jbe inst_lift_go_b__app_f
    movq %rbp, %rsi
    callq inst_lift_go_b
    movl %eax, %edi
inst_lift_go_b__app_f:
    movl %edi, %r12d
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rbp, %rax
    jbe inst_lift_go_b__app_a
    movq %rbp, %rsi
    callq inst_lift_go_b
    movl %eax, %edi
inst_lift_go_b__app_a:
    movl %edi, %esi
    movl %r12d, %edi
    callq st_mk_app
inst_lift_go_b__out:
    popq %r12
    popq %rbp
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 4194304(%rcx)
    movl 484(%r14), %r9d
    movl %r9d, 4194312(%rcx)
    movl %eax, 4194316(%rcx)
    retq
inst_lift_go_b__notapp:
    cmpb $6, %al
    je inst_lift_go_b__bin
    cmpb $7, %al
    je inst_lift_go_b__bin
    cmpb $8, %al
    je inst_lift_go_b__let
    cmpb $11, %al
    je inst_lift_go_b__proj
    addq $16, %rsp
    movl %edi, %eax
    retq
inst_lift_go_b__bvar:
    movq 8(%r15,%rdi,4), %rcx
    cmpq %rsi, %rcx
    jb inst_lift_go_b__self
    subq %rsi, %rcx
    movl 480(%r14), %edx
    cmpq %rdx, %rcx
    jae inst_lift_go_b__lower
    movq 472(%r14), %r8
    negq %rcx
    movl -4(%r8,%rcx,4), %edi
    xorl %edx, %edx
    subq $8, %rsp
    callq lift_loose
    addq $8, %rsp
    movl 532(%r14), %r8d
    cmpl %r8d, 484(%r14)
    ja inst_lift_go_b__carry
    retq
inst_lift_go_b__carry:
    movl %r8d, 484(%r14)
    retq
inst_lift_go_b__lower:
    movq 8(%r15,%rdi,4), %rdi
    subq %rdx, %rdi
    subq $8, %rsp
    callq st_mk_bvar
    addq $8, %rsp
    retq
inst_lift_go_b__self:
    movl %edi, %eax
    retq
inst_lift_go_b__bin:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movq %rsi, %rbp
    movl 4(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rbp, %rax
    jbe inst_lift_go_b__bin_t
    movq %rbp, %rsi
    callq inst_lift_go_b
    movl %eax, %edi
inst_lift_go_b__bin_t:
    movl %edi, %r12d
    leaq 1(%rbp), %rsi
    cmpq $65535, %rsi
    jae inst_lift_go_b__bin_e
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rsi, %rax
    jbe inst_lift_go_b__bin_b
    callq inst_lift_go_b
    movl %eax, %edi
inst_lift_go_b__bin_b:
    movl %edi, %esi
    movl %r12d, %edi
    cmpb $6, 0(%r15,%rbx,4)
    jne inst_lift_go_b__bin_pi
    callq st_mk_lam
    jmp inst_lift_go_b__out
inst_lift_go_b__bin_pi:
    callq st_mk_pi
    jmp inst_lift_go_b__out
inst_lift_go_b__let:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movq %rsi, %rbp
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rbp, %rax
    jbe inst_lift_go_b__let_t
    movq %rbp, %rsi
    callq inst_lift_go_b
    movl %eax, %edi
inst_lift_go_b__let_t:
    movl %edi, %r12d
    movl 12(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rbp, %rax
    jbe inst_lift_go_b__let_v
    movq %rbp, %rsi
    callq inst_lift_go_b
    movl %eax, %edi
inst_lift_go_b__let_v:
    shlq $32, %rdi
    orq %rdi, %r12
    leaq 1(%rbp), %rsi
    cmpq $65535, %rsi
    jae inst_lift_go_b__let_e
    movl 24(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rsi, %rax
    jbe inst_lift_go_b__let_b
    callq inst_lift_go_b
    movl %eax, %edi
inst_lift_go_b__let_b:
    movl %edi, %edx
    movl %r12d, %edi
    movq %r12, %rsi
    shrq $32, %rsi
    callq st_mk_let
    jmp inst_lift_go_b__out
inst_lift_go_b__proj:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 12(%r15,%rbx,4), %edi
    callq inst_lift_go_b
    movl %eax, %edx
    movl 8(%r15,%rbx,4), %edi
    movq 24(%r15,%rbx,4), %rsi
    callq st_mk_proj
    jmp inst_lift_go_b__out
inst_lift_go_b__bin_e:
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_lift_go_b__bin_b
    callq inst_lift_go_e_b
    movl %eax, %edi
    jmp inst_lift_go_b__bin_b
inst_lift_go_b__let_e:
    movl 24(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_lift_go_b__let_b
    callq inst_lift_go_e_b
    movl %eax, %edi
    jmp inst_lift_go_b__let_b
.size inst_lift_go_b, .-inst_lift_go_b
.globl inst_lift_go_e_b
.type inst_lift_go_e_b, @function
inst_lift_go_e_b:
    cmpb $1, 0(%r15,%rdi,4)
    je inst_lift_go_e_b__bvar
    movl $65535, %edx
    shlq $32, %rdx
    orq %rdi, %rdx
    movabsq $11400714819323198485, %rcx
    imulq %rdx, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq 928(%r14), %rcx
    cmpq %rdx, 4194304(%rcx)
    jne inst_lift_go_e_b__miss
    movl 484(%r14), %r9d
    cmpl %r9d, 4194312(%rcx)
    jne inst_lift_go_e_b__miss
    movl 4194316(%rcx), %eax
    retq
inst_lift_go_e_b__bvar:
    movl $65535, %esi
    jmp inst_lift_go_b
inst_lift_go_e_b__miss:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rdx
    pushq %rcx
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 0(%r15,%rbx,4), %eax
    cmpb $5, %al
    je inst_lift_go_e_b__app
    cmpb $6, %al
    je inst_lift_go_e_b__bin
    cmpb $7, %al
    je inst_lift_go_e_b__bin
    cmpb $8, %al
    je inst_lift_go_e_b__let
    cmpb $11, %al
    je inst_lift_go_e_b__proj
    movl %ebx, %eax
inst_lift_go_e_b__out:
    popq %r12
    popq %rbp
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 4194304(%rcx)
    movl 484(%r14), %r9d
    movl %r9d, 4194312(%rcx)
    movl %eax, 4194316(%rcx)
    retq
inst_lift_go_e_b__app:
    movl 4(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_lift_go_e_b__app_f
    callq inst_lift_go_e_b
    movl %eax, %edi
inst_lift_go_e_b__app_f:
    movl %edi, %r12d
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_lift_go_e_b__app_a
    callq inst_lift_go_e_b
    movl %eax, %edi
inst_lift_go_e_b__app_a:
    movl %edi, %esi
    movl %r12d, %edi
    callq st_mk_app
    jmp inst_lift_go_e_b__out
inst_lift_go_e_b__bin:
    movl 4(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_lift_go_e_b__bin_t
    callq inst_lift_go_e_b
    movl %eax, %edi
inst_lift_go_e_b__bin_t:
    movl 8(%r15,%rbx,4), %esi
    cmpb $6, 0(%r15,%rbx,4)
    jne inst_lift_go_e_b__bin_pi
    callq st_mk_lam
    jmp inst_lift_go_e_b__out
inst_lift_go_e_b__bin_pi:
    callq st_mk_pi
    jmp inst_lift_go_e_b__out
inst_lift_go_e_b__let:
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_lift_go_e_b__let_t
    callq inst_lift_go_e_b
    movl %eax, %edi
inst_lift_go_e_b__let_t:
    movl %edi, %r12d
    movl 12(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_lift_go_e_b__let_v
    callq inst_lift_go_e_b
    movl %eax, %edi
inst_lift_go_e_b__let_v:
    movl %edi, %esi
    movl %r12d, %edi
    movl 24(%r15,%rbx,4), %edx
    callq st_mk_let
    jmp inst_lift_go_e_b__out
inst_lift_go_e_b__proj:
    movl 12(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_lift_go_e_b__proj_e
    callq inst_lift_go_e_b
    movl %eax, %edi
inst_lift_go_e_b__proj_e:
    movl %edi, %edx
    movl 8(%r15,%rbx,4), %edi
    movq 24(%r15,%rbx,4), %rsi
    callq st_mk_proj
    jmp inst_lift_go_e_b__out
.size inst_lift_go_e_b, .-inst_lift_go_e_b
.globl leaf_guard_b
.type leaf_guard_b, @function
leaf_guard_b:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    testl $256, 0(%r15,%rdi,4)
    jne leaf_guard_b__walk
    movl $1, %eax
    retq
leaf_guard_b__walk:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rsp, %rax
    subq 56(%r14), %rax
    jb cl_exhausted
leaf_guard_b__room:
    cmpq $4128, %rax
    jb cl_exhausted
    subq $4128, %rsp
    movl %edi, %ebp
    movl %esi, %ebx
    movq $0, 4096(%rsp)
    addl $1, 532(%r14)
    jb leaf_guard_b__wrap1
leaf_guard_b__run1:
    movq 928(%r14), %r10
    movl 532(%r14), %r11d
    movabsq $11400714819323198485, %r9
    xorl %esi, %esi
    xorl %edx, %edx
    xorl %edi, %edi
    movl %ebx, %r8d
leaf_guard_b__put:
    testl $256, 0(%r15,%r8,4)
    je leaf_guard_b__second
    movq %r9, %rcx
    imulq %r8, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    cmpq %r8, 12582912(%r10,%rcx)
    jne leaf_guard_b__new
    cmpl %r11d, 12582920(%r10,%rcx)
    je leaf_guard_b__second
leaf_guard_b__new:
    movq %r8, 12582912(%r10,%rcx)
    movl %r11d, 12582920(%r10,%rcx)
    movl %r8d, (%rsp,%rdx,4)
    addq $1, %rdx
    cmpq $16, %rdx
    jae leaf_guard_b__walk1
leaf_guard_b__second:
    movl %edi, %r8d
    xorl %edi, %edi
    testl %r8d, %r8d
    jne leaf_guard_b__put
leaf_guard_b__look:
    cmpq %rdx, %rsi
    jae leaf_guard_b__walk1
    movl (%rsp,%rsi,4), %ecx
    addq $1, %rsi
    movzbl 0(%r15,%rcx,4), %eax
    cmpl $5, %eax
    jb leaf_guard_b__fvar
    cmpl $7, %eax
    ja leaf_guard_b__more
    movl 8(%r15,%rcx,4), %r8d
    movl 4(%r15,%rcx,4), %edi
    jmp leaf_guard_b__put
leaf_guard_b__more:
    cmpl $8, %eax
    jne leaf_guard_b__fvar
    movl 24(%r15,%rcx,4), %edi
leaf_guard_b__fvar:
    movl 12(%r15,%rcx,4), %r8d
    jmp leaf_guard_b__put
leaf_guard_b__walk1:
    movl %ebp, %edi
    movq %rsp, %rbp
    callq leaf_go_b
    movl $1, %eax
    cmpq $0, 4096(%rsp)
    je leaf_guard_b__out
    addl $1, 532(%r14)
    jb leaf_guard_b__wrap2
leaf_guard_b__run2:
    movq 928(%r14), %r10
    movl 532(%r14), %r11d
    movq 4096(%rsp), %r8
    movl %ebx, %edi
    movq %rsp, %rbp
    callq leaf_mark_b
    xorl %eax, %eax
    testq %r8, %r8
    sete %al
leaf_guard_b__out:
    addq $4128, %rsp
    popq %r12
    popq %rbp
    popq %rbx
    retq
leaf_guard_b__wrap1:
    callq walk_wrap
    jmp leaf_guard_b__run1
leaf_guard_b__wrap2:
    callq walk_wrap
    jmp leaf_guard_b__run2
.size leaf_guard_b, .-leaf_guard_b
.globl leaf_go_b
.type leaf_go_b, @function
leaf_go_b:
    movl 0(%r15,%rdi,4), %eax
    testl $256, %eax
    je leaf_go_b__ret
    movabsq $11400714819323198485, %rcx
    imulq %rdi, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    cmpq %rdi, 12582912(%r10,%rcx)
    jne leaf_go_b__enter
    cmpl %r11d, 12582920(%r10,%rcx)
    je leaf_go_b__ret
leaf_go_b__enter:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movq %rdi, 12582912(%r10,%rcx)
    movl %r11d, 12582920(%r10,%rcx)
    pushq %rbx
    movq %rdi, %rbx
    cmpb $5, %al
    je leaf_go_b__two
    cmpb $2, %al
    je leaf_go_b__fvar
    cmpb $6, %al
    je leaf_go_b__two
    cmpb $7, %al
    je leaf_go_b__two
    cmpb $8, %al
    je leaf_go_b__let
    cmpb $11, %al
    je leaf_go_b__proj
    jmp leaf_go_b__out
leaf_go_b__two:
    movl 4(%r15,%rbx,4), %edi
    callq leaf_go_b
    movl 8(%r15,%rbx,4), %edi
    popq %rbx
    jmp leaf_go_b
leaf_go_b__let:
    movl 8(%r15,%rbx,4), %edi
    callq leaf_go_b
    movl 12(%r15,%rbx,4), %edi
    callq leaf_go_b
    movl 24(%r15,%rbx,4), %edi
    popq %rbx
    jmp leaf_go_b
leaf_go_b__proj:
    movl 12(%r15,%rbx,4), %edi
    popq %rbx
    jmp leaf_go_b
leaf_go_b__fvar:
    movq 4096(%rbp), %r8
    xorl %ecx, %ecx
    cmpq %r8, %rcx
    je leaf_go_b__append
leaf_go_b__scan0:
    cmpl %ebx, (%rbp,%rcx,4)
    je leaf_go_b__type
    addq $1, %rcx
    cmpq %r8, %rcx
    jne leaf_go_b__scan0
leaf_go_b__append:
    cmpq $1024, %r8
    je cl_exhausted
    movl %ebx, (%rbp,%r8,4)
    addq $1, %r8
    movq %r8, 4096(%rbp)
leaf_go_b__type:
    movl 12(%r15,%rbx,4), %edi
    popq %rbx
    jmp leaf_go_b
leaf_go_b__out:
    popq %rbx
leaf_go_b__ret:
    retq
.size leaf_go_b, .-leaf_go_b
.globl leaf_mark_b
.type leaf_mark_b, @function
leaf_mark_b:
    movl 0(%r15,%rdi,4), %eax
    testl $256, %eax
    je leaf_mark_b__ret
    movabsq $11400714819323198485, %rcx
    imulq %rdi, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    cmpq %rdi, 12582912(%r10,%rcx)
    jne leaf_mark_b__enter
    cmpl %r11d, 12582920(%r10,%rcx)
    je leaf_mark_b__ret
leaf_mark_b__enter:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movq %rdi, 12582912(%r10,%rcx)
    movl %r11d, 12582920(%r10,%rcx)
    pushq %rbx
    movq %rdi, %rbx
    cmpb $5, %al
    je leaf_mark_b__two
    cmpb $2, %al
    je leaf_mark_b__fvar
    cmpb $6, %al
    je leaf_mark_b__two
    cmpb $7, %al
    je leaf_mark_b__two
    cmpb $8, %al
    je leaf_mark_b__let
    cmpb $11, %al
    je leaf_mark_b__type
    jmp leaf_mark_b__out
leaf_mark_b__two:
    movl 4(%r15,%rbx,4), %edi
    callq leaf_mark_b
    testq %r8, %r8
    je leaf_mark_b__out
    movl 8(%r15,%rbx,4), %edi
    popq %rbx
    jmp leaf_mark_b
leaf_mark_b__let:
    movl 8(%r15,%rbx,4), %edi
    callq leaf_mark_b
    testq %r8, %r8
    je leaf_mark_b__out
    movl 12(%r15,%rbx,4), %edi
    callq leaf_mark_b
    testq %r8, %r8
    je leaf_mark_b__out
    movl 24(%r15,%rbx,4), %edi
    popq %rbx
    jmp leaf_mark_b
leaf_mark_b__fvar:
    xorl %ecx, %ecx
leaf_mark_b__scan:
    cmpl %ebx, (%rbp,%rcx,4)
    je leaf_mark_b__hit
    addq $1, %rcx
    cmpq %r8, %rcx
    jne leaf_mark_b__scan
    jmp leaf_mark_b__type
leaf_mark_b__hit:
    subq $1, %r8
    je leaf_mark_b__out
    movl (%rbp,%r8,4), %edx
    movl %edx, (%rbp,%rcx,4)
leaf_mark_b__type:
    movl 12(%r15,%rbx,4), %edi
    popq %rbx
    jmp leaf_mark_b
leaf_mark_b__out:
    popq %rbx
leaf_mark_b__ret:
    retq
.size leaf_mark_b, .-leaf_mark_b
.globl ib_target_abs_b
.type ib_target_abs_b, @function
ib_target_abs_b:
    pushq %r13
    subq $48, %rsp
    movq 48(%rsi), %rax
    addq $0, %rax
    movq %rax, 0(%rsp)
    movl 0(%rsi), %eax
    movq %rax, 8(%rsp)
    movl 28(%rsi), %eax
    movq %rax, 16(%rsp)
    movq %rdx, 24(%rsp)
    movq %rcx, 32(%rsp)
    addl $1, 532(%r14)
    jb ib_target_abs_b__wrap
ib_target_abs_b__run:
    movq %rsp, %r13
    callq ib_target_abs_go_b
    addq $48, %rsp
    popq %r13
    retq
ib_target_abs_b__wrap:
    callq walk_wrap
    jmp ib_target_abs_b__run
.size ib_target_abs_b, .-ib_target_abs_b
.globl ib_target_abs_go_b
.type ib_target_abs_go_b, @function
ib_target_abs_go_b:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movzbl 0(%r15,%rdi,4), %eax
    cmpl $5, %eax
    je ib_target_abs_go_b__memo
    cmpl $4, %eax
    je ib_target_abs_go_b__const
    cmpl $6, %eax
    je ib_target_abs_go_b__memo
    cmpl $7, %eax
    je ib_target_abs_go_b__memo
    cmpl $8, %eax
    je ib_target_abs_go_b__memo
    cmpl $11, %eax
    je ib_target_abs_go_b__memo
    movl %edi, %eax
    retq
ib_target_abs_go_b__const:
    movl 12(%r15,%rdi,4), %edx
    cmpq 16(%r13), %rdx
    jne ib_target_abs_go_b__keep
    movl 8(%r15,%rdi,4), %edx
    movq 0(%r13), %rcx
    xorl %r8d, %r8d
ib_target_abs_go_b__name:
    cmpq 8(%r13), %r8
    je ib_target_abs_go_b__keep
    cmpl 0(%rcx), %edx
    je ib_target_abs_go_b__found
    addq $40, %rcx
    addq $1, %r8
    jmp ib_target_abs_go_b__name
ib_target_abs_go_b__found:
    cmpq 32(%r13), %r8
    jae ib_target_abs_go_b__keep
    movq 24(%r13), %rcx
    movl 0(%rcx,%r8,4), %eax
    retq
ib_target_abs_go_b__keep:
    movl %edi, %eax
    retq
ib_target_abs_go_b__memo:
    movl %edi, %edx
    movabsq $11400714819323198485, %rcx
    imulq %rdx, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq 928(%r14), %rcx
    addq $13631488, %rcx
    cmpq %rdx, 0(%rcx)
    jne ib_target_abs_go_b__miss
    movl 532(%r14), %r9d
    cmpl %r9d, 8(%rcx)
    jne ib_target_abs_go_b__miss
    movl 12(%rcx), %eax
    retq
ib_target_abs_go_b__miss:
    pushq %rdx
    pushq %rcx
    pushq %rbx
    pushq %rbp
    pushq %r12
    movl %edi, %ebx
    cmpl $5, %eax
    je ib_target_abs_go_b__app
    cmpl $6, %eax
    je ib_target_abs_go_b__lam
    cmpl $7, %eax
    je ib_target_abs_go_b__pi
    cmpl $8, %eax
    je ib_target_abs_go_b__let
ib_target_abs_go_b__proj:
    movl 12(%r15,%rbx,4), %edi
    callq ib_target_abs_go_b
    movl 8(%r15,%rbx,4), %edi
    movq 24(%r15,%rbx,4), %rsi
    movl %eax, %edx
    callq st_mk_proj
    jmp ib_target_abs_go_b__out
ib_target_abs_go_b__app:
    movl 4(%r15,%rbx,4), %edi
    callq ib_target_abs_go_b
    movl %eax, %r12d
    movl 8(%r15,%rbx,4), %edi
    callq ib_target_abs_go_b
    movl %r12d, %edi
    movl %eax, %esi
    callq st_mk_app
    jmp ib_target_abs_go_b__out
ib_target_abs_go_b__lam:
    movl 4(%r15,%rbx,4), %edi
    callq ib_target_abs_go_b
    movl %eax, %r12d
    movl 8(%r15,%rbx,4), %edi
    callq ib_target_abs_go_b
    movl %r12d, %edi
    movl %eax, %esi
    callq st_mk_lam
    jmp ib_target_abs_go_b__out
ib_target_abs_go_b__pi:
    movl 4(%r15,%rbx,4), %edi
    callq ib_target_abs_go_b
    movl %eax, %r12d
    movl 8(%r15,%rbx,4), %edi
    callq ib_target_abs_go_b
    movl %r12d, %edi
    movl %eax, %esi
    callq st_mk_pi
    jmp ib_target_abs_go_b__out
ib_target_abs_go_b__let:
    movl 8(%r15,%rbx,4), %edi
    callq ib_target_abs_go_b
    movl %eax, %r12d
    movl 12(%r15,%rbx,4), %edi
    callq ib_target_abs_go_b
    shlq $32, %rax
    orq %rax, %r12
    movl 24(%r15,%rbx,4), %edi
    callq ib_target_abs_go_b
    movl %eax, %edx
    movl %r12d, %edi
    movq %r12, %rsi
    shrq $32, %rsi
    callq st_mk_let
ib_target_abs_go_b__out:
    popq %r12
    popq %rbp
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 0(%rcx)
    movl 532(%r14), %r9d
    movl %r9d, 8(%rcx)
    movl %eax, 12(%rcx)
    retq
.size ib_target_abs_go_b, .-ib_target_abs_go_b
.globl ib_fvar_range_b
.type ib_fvar_range_b, @function
ib_fvar_range_b:
    movl %edi, %edi
    testl $256, 0(%r15,%rdi,4)
    je ib_fvar_range_b__zero
    pushq %rbx
    addl $1, 532(%r14)
    jb ib_fvar_range_b__wrap
ib_fvar_range_b__go:
    movq 928(%r14), %rbx
    addq $7340032, %rbx
    callq ib_fvr_go_b
    popq %rbx
    retq
ib_fvar_range_b__wrap:
    callq walk_wrap
    jmp ib_fvar_range_b__go
ib_fvar_range_b__zero:
    xorl %eax, %eax
    retq
.size ib_fvar_range_b, .-ib_fvar_range_b
.globl ib_fvr_go_b
.type ib_fvr_go_b, @function
ib_fvr_go_b:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 0(%r15,%rdi,4), %eax
    testl $256, %eax
    je ib_fvr_go_b__zero
    cmpb $2, %al
    je ib_fvr_go_b__fvar
    cmpb $5, %al
    je ib_fvr_go_b__c3
    cmpb $6, %al
    je ib_fvr_go_b__c3
    cmpb $7, %al
    je ib_fvr_go_b__c3
    cmpb $8, %al
    je ib_fvr_go_b__memo
    cmpb $11, %al
    je ib_fvr_go_b__memo
ib_fvr_go_b__zero:
    xorl %eax, %eax
    retq
ib_fvr_go_b__fvar:
    movl 8(%r15,%rdi,4), %eax
    addq $1, %rax
    retq
ib_fvr_go_b__memo:
    movabsq $11400714819323198485, %rcx
    imulq %rdi, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq %rbx, %rcx
    cmpq %rdi, 0(%rcx)
    jne ib_fvr_go_b__miss
    movl 532(%r14), %edx
    cmpl %edx, 8(%rcx)
    jne ib_fvr_go_b__miss
    movl 12(%rcx), %eax
    addq $1, %rax
    retq
ib_fvr_go_b__miss:
    pushq %rbp
    pushq %r12
    subq $8, %rsp
    movq %rdi, %rbp
    cmpb $11, %al
    je ib_fvr_go_b__proj
    movl 8(%r15,%rbp,4), %edi
    callq ib_fvr_go_b
    movq %rax, %r12
    movl 12(%r15,%rbp,4), %edi
    callq ib_fvr_go_b
    cmpq %r12, %rax
    cmovaq %rax, %r12
    cmpb $8, 0(%r15,%rbp,4)
    jne ib_fvr_go_b__write
    movl 24(%r15,%rbp,4), %edi
    callq ib_fvr_go_b
    cmpq %r12, %rax
    cmovaq %rax, %r12
    jmp ib_fvr_go_b__write
ib_fvr_go_b__proj:
    movl 12(%r15,%rbp,4), %edi
    callq ib_fvr_go_b
    movq %rax, %r12
    jmp ib_fvr_go_b__write
ib_fvr_go_b__c3:
    movabsq $11400714819323198485, %rcx
    imulq %rdi, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq %rbx, %rcx
    cmpq %rdi, 0(%rcx)
    jne ib_fvr_go_b__m3
    movl 532(%r14), %edx
    cmpl %edx, 8(%rcx)
    jne ib_fvr_go_b__m3
    movl 12(%rcx), %eax
    addq $1, %rax
    retq
ib_fvr_go_b__m3:
    pushq %rbp
    pushq %r12
    subq $8, %rsp
    movq %rdi, %rbp
    movl 4(%r15,%rbp,4), %edi
    callq ib_fvr_go_b
    movq %rax, %r12
    movl 8(%r15,%rbp,4), %edi
    callq ib_fvr_go_b
    cmpq %r12, %rax
    cmovaq %rax, %r12
ib_fvr_go_b__write:
    movabsq $11400714819323198485, %rcx
    imulq %rbp, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq %rbx, %rcx
    movq %rbp, 0(%rcx)
    movl 532(%r14), %edx
    movl %edx, 8(%rcx)
    leaq -1(%r12), %rdx
    movl %edx, 12(%rcx)
    movq %r12, %rax
    addq $8, %rsp
    popq %r12
    popq %rbp
    retq
.size ib_fvr_go_b, .-ib_fvr_go_b
