# @function ib_replace_fvars ib_replace_fvars_go ib_fv_map_at ib_nest_hole_img
.text
.globl ib_replace_fvars
.type ib_replace_fvars, @function
ib_replace_fvars:
    testb $1, 96(%r14)
    jne ib_replace_fvars_b
ib_replace_fvars__door:
    addl $65536, 3640(%r14)
    jb ib_replace_fvars__wrap
ib_replace_fvars__run:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %rdi
    pushq %rsi
    movq %rdi, %rbx
    xorl %r12d, %r12d
    cmpq $0, 0(%rbx)
    jne ib_replace_fvars__go
    movq 24(%rbx), %r12
    cmpq $65534, %r12
    ja cl_exhausted
ib_replace_fvars__go:
    movl %esi, %edi
    movl 3908(%r14), %eax
    pushq %rax
    movl $0, 3908(%r14)
    leaq -8(%rsp), %rax
    movq %rax, 3920(%r14)
    callq ib_replace_fvars_go
    cmpq $0, 3920(%r14)
    je ib_replace_fvars__full
    popq %rcx
    movl %ecx, 3908(%r14)
    addq $16, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
ib_replace_fvars__full:
    popq %rcx
    movl %ecx, 3908(%r14)
    subq $1, 96(%r14)
    popq %rsi
    popq %rdi
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    jmp ib_replace_fvars_b
ib_replace_fvars__wrap:
    subq $8, %rsp
    callq bw_clear
    addq $8, %rsp
    jmp ib_replace_fvars__run
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    retq
.size ib_replace_fvars, .-ib_replace_fvars
.globl ib_replace_fvars_go
.type ib_replace_fvars_go, @function
ib_replace_fvars_go:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 0(%r15,%rdi,4), %eax
    cmpb $2, %al
    je ib_replace_fvars_go__fvar
    cmpb $5, %al
    je ib_replace_fvars_go__memo
    cmpb $6, %al
    je ib_replace_fvars_go__memo
    cmpb $7, %al
    je ib_replace_fvars_go__memo
    cmpb $8, %al
    je ib_replace_fvars_go__memo
    cmpb $11, %al
    je ib_replace_fvars_go__memo
    movl %edi, %eax
    retq
ib_replace_fvars_go__fvar:
    pushq %rdi
    movl 8(%r15,%rdi,4), %edi
    cmpl $536870912, %edi
    jae cl_exhausted
    callq ib_fv_map_at
    popq %rdi
    testl %eax, %eax
    jne ib_replace_fvars_go__ret
    movl %edi, %eax
ib_replace_fvars_go__ret:
    retq
ib_replace_fvars_go__memo:
    movl 3640(%r14), %edx
    leal -65534(%rdx,%r12), %edx
    shlq $32, %rdx
    addq %rdi, %rdx
    imulq $-1640531535, %rdx, %rcx
    shrq $29, %rcx
    andl $262142, %ecx
    cmpq %rdx, 278921216(%r14,%rcx,8)
    jb ib_replace_fvars_go__miss
    ja ib_replace_fvars_go__over
    movl 278921224(%r14,%rcx,8), %eax
    retq
ib_replace_fvars_go__miss:
    pushq %rdi
    pushq %rcx
    pushq %rdx
    pushq %rbp
    pushq %r13
    cmpb $8, %al
    je ib_replace_fvars_go__let
    cmpb $11, %al
    je ib_replace_fvars_go__proj
    movl 4(%r15,%rdi,4), %edi
    callq ib_replace_fvars_go
    movl %eax, %ebp
    movq 32(%rsp), %rdi
    movl 8(%r15,%rdi,4), %edi
    callq ib_replace_fvars_go
    movl %eax, %esi
    movl %ebp, %edi
    movq 32(%rsp), %rax
    movl 0(%r15,%rax,4), %eax
    cmpb $5, %al
    je ib_replace_fvars_go__app
    cmpb $6, %al
    je ib_replace_fvars_go__lam
    callq st_mk_pi
    jmp ib_replace_fvars_go__put
ib_replace_fvars_go__app:
    callq st_mk_app
    jmp ib_replace_fvars_go__put
ib_replace_fvars_go__lam:
    callq st_mk_lam
    jmp ib_replace_fvars_go__put
ib_replace_fvars_go__let:
    movl 8(%r15,%rdi,4), %edi
    callq ib_replace_fvars_go
    movl %eax, %ebp
    movq 32(%rsp), %rdi
    movl 12(%r15,%rdi,4), %edi
    callq ib_replace_fvars_go
    movl %eax, %r13d
    movq 32(%rsp), %rdi
    movl 24(%r15,%rdi,4), %edi
    callq ib_replace_fvars_go
    movl %eax, %edx
    movl %ebp, %edi
    movl %r13d, %esi
    callq st_mk_let
    jmp ib_replace_fvars_go__put
ib_replace_fvars_go__proj:
    movl 12(%r15,%rdi,4), %edi
    callq ib_replace_fvars_go
    movl %eax, %edx
    movq 32(%rsp), %rax
    movl 8(%r15,%rax,4), %edi
    movq 24(%r15,%rax,4), %rsi
    callq st_mk_proj
ib_replace_fvars_go__put:
    popq %r13
    popq %rbp
    popq %rdx
    popq %rcx
    popq %rdi
    movq %rdx, 278921216(%r14,%rcx,8)
    movl %eax, 278921224(%r14,%rcx,8)
    retq
ib_replace_fvars_go__over:
    callq wk_look
    testl %eax, %eax
    je ib_replace_fvars_go__again
    retq
ib_replace_fvars_go__again:
    cmpl $-1, 3908(%r14)
    jae wk_own_full
    movl 0(%r15,%rdi,4), %eax
    jmp ib_replace_fvars_go__miss
.size ib_replace_fvars_go, .-ib_replace_fvars_go
.globl ib_fv_map_at
.type ib_fv_map_at, @function
ib_fv_map_at:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movq 0(%rbx), %rax
    cmpq $1, %rax
    je ib_fv_map_at__key
    cmpq $2, %rax
    je ib_fv_map_at__erase
    cmpq $3, %rax
    je ib_fv_map_at__canon
    jmp ib_nest_hole_img
ib_fv_map_at__key:
    movq 16(%rbx), %rcx
    cmpq %rcx, %rdi
    jae ib_fv_map_at__hole
    movq 8(%rbx), %rax
    movl (%rax,%rdi,4), %eax
    retq
ib_fv_map_at__hole:
    subq %rcx, %rdi
    cmpq 32(%rbx), %rdi
    jae ib_fv_map_at__none
    movq 24(%rbx), %rax
    movl (%rax,%rdi,4), %eax
    retq
ib_fv_map_at__canon:
    cmpq 16(%rbx), %rdi
    jae ib_fv_map_at__none
    movq 8(%rbx), %rax
    movl (%rax,%rdi,4), %eax
    retq
ib_fv_map_at__none:
    xorl %eax, %eax
    retq
ib_fv_map_at__erase:
    pushq %rdi
    callq st_mk_lzero
    movl %eax, %edi
    callq st_mk_sort
    movl %eax, %esi
    movq (%rsp), %rdi
    callq st_mk_fvar
    addq $8, %rsp
    retq
.size ib_fv_map_at, .-ib_fv_map_at
.globl ib_nest_hole_img
.type ib_nest_hole_img, @function
ib_nest_hole_img:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbp
    pushq %r13
    pushq %r12
    movq %rdi, %rbp
    movq %r12, %r13
ib_nest_hole_img__loop:
    movq 8(%rbx), %rcx
    movl 4(%rcx), %eax
    movl 0(%rcx), %edx
    addq %rdx, %rax
    testq %r13, %r13
    je ib_nest_hole_img__root
    leaq -1(%rax,%r13), %rax
    cmpq %rax, %rbp
    je ib_nest_hole_img__frame
    subq $1, %r13
    jmp ib_nest_hole_img__loop
ib_nest_hole_img__root:
    movl 4(%rcx), %edx
    movq %rbp, %rax
    subq %rdx, %rax
    jb ib_nest_hole_img__none
    movl 0(%rcx), %edx
    cmpq %rdx, %rax
    jae ib_nest_hole_img__none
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
    jmp ib_nest_hole_img__out
ib_nest_hole_img__none:
    xorl %eax, %eax
    jmp ib_nest_hole_img__out
ib_nest_hole_img__frame:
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
ib_nest_hole_img__ds:
    cmpq 16(%rbp), %r13
    jae ib_nest_hole_img__dsdone
    movq 8(%rbp), %rax
    movl (%rax,%r13,4), %edi
    callq ib_replace_fvars_go
    movl %eax, (%rsp,%r13,4)
    addq $1, %r13
    jmp ib_nest_hole_img__ds
ib_nest_hole_img__dsdone:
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
ib_nest_hole_img__out:
    popq %r12
    popq %r13
    popq %rbp
    retq
.size ib_nest_hole_img, .-ib_nest_hole_img
