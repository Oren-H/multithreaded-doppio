# @function ib_replace_apps ib_replace_apps_go ib_ph_app ib_canon_sub

.text
.globl ib_replace_apps
.type ib_replace_apps, @function
ib_replace_apps:
    addl $1, 532(%r14)
    jb ib_replace_apps__wrap
ib_replace_apps__run:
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
    callq ib_replace_apps_go
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
ib_replace_apps__wrap:
    subq $8, %rsp
    callq walk_wrap
    addq $8, %rsp
    jmp ib_replace_apps__run
.size ib_replace_apps, .-ib_replace_apps
.globl ib_replace_apps_go
.type ib_replace_apps_go, @function
ib_replace_apps_go:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 0(%r15,%rdi,4), %eax
    cmpb $4, %al
    je ib_replace_apps_go__const
    cmpb $5, %al
    je ib_replace_apps_go__memo
    cmpb $6, %al
    je ib_replace_apps_go__memo
    cmpb $7, %al
    je ib_replace_apps_go__memo
    cmpb $8, %al
    je ib_replace_apps_go__memo
    cmpb $11, %al
    je ib_replace_apps_go__memo
    movl %edi, %eax
    retq
ib_replace_apps_go__const:
    pushq %rdi
    callq ib_ph_app
    testq %rax, %rax
    je ib_replace_apps_go__keep
    movq %rax, %rdi
    callq ib_canon_sub
    testl %eax, %eax
    jne ib_replace_apps_go__cret
ib_replace_apps_go__keep:
    movl (%rsp), %eax
ib_replace_apps_go__cret:
    addq $8, %rsp
    retq
ib_replace_apps_go__memo:
    movabsq $11400714819323198485, %rcx
    imulq %rdi, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq 928(%r14), %rcx
    addq $11534336, %rcx
    cmpq %rdi, 0(%rcx)
    jne ib_replace_apps_go__miss
    movl 532(%r14), %edx
    cmpl %edx, 8(%rcx)
    jne ib_replace_apps_go__miss
    movl 12(%rcx), %eax
    retq
ib_replace_apps_go__miss:
    pushq %rdi
    pushq %rcx
    subq $8, %rsp
    cmpb $5, %al
    je ib_replace_apps_go__app
    cmpb $8, %al
    je ib_replace_apps_go__let
    cmpb $11, %al
    je ib_replace_apps_go__proj
    jmp ib_replace_apps_go__bin
ib_replace_apps_go__app:
    callq ib_ph_app
    testq %rax, %rax
    je ib_replace_apps_go__appdesc
    movq %rax, %rdi
    callq ib_canon_sub
    testl %eax, %eax
    jne ib_replace_apps_go__put
ib_replace_apps_go__appdesc:
    movq 16(%rsp), %rdi
ib_replace_apps_go__bin:
    movl 4(%r15,%rdi,4), %edi
    callq ib_replace_apps_go
    movl %eax, (%rsp)
    movq 16(%rsp), %rdi
    movl 8(%r15,%rdi,4), %edi
    callq ib_replace_apps_go
    movl %eax, %esi
    movl (%rsp), %edi
    movq 16(%rsp), %rax
    movl 0(%r15,%rax,4), %eax
    cmpb $5, %al
    je ib_replace_apps_go__mkapp
    cmpb $6, %al
    je ib_replace_apps_go__mklam
    callq st_mk_pi
    jmp ib_replace_apps_go__put
ib_replace_apps_go__mkapp:
    callq st_mk_app
    jmp ib_replace_apps_go__put
ib_replace_apps_go__mklam:
    callq st_mk_lam
    jmp ib_replace_apps_go__put
ib_replace_apps_go__let:
    movl 8(%r15,%rdi,4), %edi
    callq ib_replace_apps_go
    movl %eax, (%rsp)
    movq 16(%rsp), %rdi
    movl 12(%r15,%rdi,4), %edi
    callq ib_replace_apps_go
    movl %eax, 4(%rsp)
    movq 16(%rsp), %rdi
    movl 24(%r15,%rdi,4), %edi
    callq ib_replace_apps_go
    movl %eax, %edx
    movl (%rsp), %edi
    movl 4(%rsp), %esi
    callq st_mk_let
    jmp ib_replace_apps_go__put
ib_replace_apps_go__proj:
    movl 12(%r15,%rdi,4), %edi
    callq ib_replace_apps_go
    movl %eax, %edx
    movq 16(%rsp), %rax
    movl 8(%r15,%rax,4), %edi
    movq 24(%r15,%rax,4), %rsi
    callq st_mk_proj
ib_replace_apps_go__put:
    addq $8, %rsp
    popq %rcx
    popq %rdi
    movq %rdi, 0(%rcx)
    movl 532(%r14), %edx
    movl %edx, 8(%rcx)
    movl %eax, 12(%rcx)
    retq
.size ib_replace_apps_go, .-ib_replace_apps_go
.globl ib_ph_app
.type ib_ph_app, @function
ib_ph_app:
    movq %r13, %rcx
ib_ph_app__loop:
    movl 0(%r15,%rdi,4), %eax
    testq %rcx, %rcx
    je ib_ph_app__head
    cmpb $5, %al
    jne ib_ph_app__none
    movl 8(%r15,%rdi,4), %edx
    cmpb $2, 0(%r15,%rdx,4)
    jne ib_ph_app__none
    movl 8(%r15,%rdx,4), %edx
    leaq -1(%rcx), %rax
    cmpq %rax, %rdx
    jne ib_ph_app__none
    movl 4(%r15,%rdi,4), %edi
    subq $1, %rcx
    jmp ib_ph_app__loop
ib_ph_app__head:
    cmpb $4, %al
    jne ib_ph_app__none
    movq 8(%r15,%rdi,4), %rax
    retq
ib_ph_app__none:
    xorl %eax, %eax
    retq
.size ib_ph_app, .-ib_ph_app
.globl ib_canon_sub
.type ib_canon_sub, @function
ib_canon_sub:
    movq %rdi, %rdx
    shrq $32, %rdx
    cmpl %r12d, %edx
    jne ib_canon_sub__none
    xorl %eax, %eax
ib_canon_sub__find:
    cmpq %rbp, %rax
    jae ib_canon_sub__none
    cmpl (%rbx,%rax,4), %edi
    je ib_canon_sub__hit
    addq $1, %rax
    jmp ib_canon_sub__find
ib_canon_sub__none:
    xorl %eax, %eax
    retq
ib_canon_sub__hit:
    addq %r13, %rax
    pushq %rax
    callq st_mk_lzero
    movl %eax, %edi
    callq st_mk_sort
    movl %eax, %esi
    movq (%rsp), %rdi
    callq st_mk_fvar
    addq $8, %rsp
    retq
.size ib_canon_sub, .-ib_canon_sub
