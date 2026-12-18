# @function ib_class_minor_ty

.text
.globl ib_class_minor_ty
.type ib_class_minor_ty, @function
ib_class_minor_ty:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $104, %rsp
    movq %rdi, %rbx
    movq %rsi, 0(%rsp)
    movq %rdx, %r12
    movq %rcx, 8(%rsp)
    movq 16(%rbx), %rdi
    movl 4(%rbx), %esi
    movq 0(%rsp), %rdx
    callq ib_tmaj_at
    movq %rax, 16(%rsp)
    movl 4(%r12), %edi
    movl 8(%r12), %esi
    movq 8(%rsp), %rdx
    callq ib_open_pis
    testl %eax, %eax
    je ib_class_minor_ty__none
    movq %rax, 32(%rsp)
    movq %rdx, 24(%rsp)
    movq %rdx, %rdi
    movl 4(%r12), %esi
    movl 12(%r12), %edx
    callq ib_target_pi_doms_with
    testl %eax, %eax
    je ib_class_minor_ty__none
    movq %rdx, 40(%rsp)
    movl 4(%r12), %edi
    shlq $2, %rdi
    callq ib_alloc
    movq %rax, 48(%rsp)
    xorl %r13d, %r13d
    xorl %ebp, %ebp
ib_class_minor_ty__loop:
    movl 4(%r12), %eax
    cmpq %rax, %r13
    je ib_class_minor_ty__concl
    imulq $8, %r13, %rax
    addq 16(%r12), %rax
    movl 0(%rax), %esi
    testl %esi, %esi
    je ib_class_minor_ty__next
    subl $1, %esi
    movq %rsi, 88(%rsp)
    movl 4(%rax), %edx
    movq %rdx, 96(%rsp)
    movq 8(%rsp), %r8
    movl 4(%r12), %eax
    addq %rax, %r8
    addq %rbp, %r8
    movq %r8, 64(%rsp)
    movq 40(%rsp), %rcx
    movl 0(%rcx,%r13,4), %ecx
    movq %rbx, %rdi
    callq ib_gen_ih_parts
    testq %rax, %rax
    je ib_class_minor_ty__none
    movq %rax, 56(%rsp)
    movq 24(%rsp), %rcx
    movl 0(%rcx,%r13,4), %edi
    movq 0(%rax), %rsi
    xorl %edx, %edx
    movq 96(%rsp), %rcx
    callq mk_app_n
    movl %eax, 72(%rsp)
    movq %rbx, %rdi
    movq 88(%rsp), %rsi
    callq ib_gen_mot_var
    movl %eax, %edi
    movq 56(%rsp), %rax
    movq 8(%rax), %rsi
    xorl %edx, %edx
    movq 16(%rax), %rcx
    callq mk_app_n
    movl %eax, %edi
    movl 72(%rsp), %esi
    callq st_mk_app
    movl %eax, 80(%rsp)
    movq 56(%rsp), %rax
    movq 0(%rax), %rdi
    movq 96(%rsp), %rsi
    callq ib_gen_binders
    movq %rax, %rdi
    movq 96(%rsp), %rsi
    movq 64(%rsp), %rdx
    movl 80(%rsp), %ecx
    callq ib_close_tele
    movq 48(%rsp), %rcx
    movl %eax, 0(%rcx,%rbp,4)
    addq $1, %rbp
ib_class_minor_ty__next:
    addq $1, %r13
    jmp ib_class_minor_ty__loop
ib_class_minor_ty__concl:
    movl 32(%rsp), %edi
    callq spine_len
    movq %rax, 88(%rsp)
    leaq 0(,%rax,4), %rdi
    callq ib_alloc
    movq %rax, 96(%rsp)
    movl 32(%rsp), %edi
    movq %rax, %rsi
    movq 88(%rsp), %rdx
    callq spine_fill
    movq 16(%rsp), %rax
    movl 0(%r12), %edi
    movl 4(%rax), %esi
    callq st_mk_const
    movl %eax, %edi
    movq 16(%rsp), %rax
    movq 24(%rax), %rsi
    xorl %edx, %edx
    movl 8(%rax), %ecx
    callq mk_app_n
    movl %eax, %edi
    movq 24(%rsp), %rsi
    xorl %edx, %edx
    movl 4(%r12), %ecx
    callq mk_app_n
    movl %eax, 72(%rsp)
    movq %rbx, %rdi
    movq 0(%rsp), %rsi
    callq ib_gen_mot_var
    movl %eax, %edi
    movq 96(%rsp), %rsi
    movq 16(%rsp), %rax
    movl 8(%rax), %edx
    movq 88(%rsp), %rcx
    callq mk_app_n
    movl %eax, %edi
    movl 72(%rsp), %esi
    callq st_mk_app
    movl %eax, 80(%rsp)
    movl 4(%r12), %edi
    addq %rbp, %rdi
    shlq $2, %rdi
    callq ib_alloc
    movq %rax, 56(%rsp)
    xorl %ecx, %ecx
ib_class_minor_ty__cp1:
    movl 4(%r12), %edx
    cmpq %rdx, %rcx
    je ib_class_minor_ty__cp1d
    movq 24(%rsp), %rdx
    movl 0(%rdx,%rcx,4), %edx
    movzbl 0(%r15,%rdx,4), %esi
    cmpl $2, %esi
    jne ib_class_minor_ty__cp1k
    movl 12(%r15,%rdx,4), %edx
ib_class_minor_ty__cp1k:
    movl %edx, 0(%rax,%rcx,4)
    addq $1, %rcx
    jmp ib_class_minor_ty__cp1
ib_class_minor_ty__cp1d:
    leaq 0(%rax,%rcx,4), %r8
    xorl %ecx, %ecx
ib_class_minor_ty__cp2:
    cmpq %rbp, %rcx
    je ib_class_minor_ty__cp2d
    movq 48(%rsp), %rdx
    movl 0(%rdx,%rcx,4), %edx
    movl %edx, 0(%r8,%rcx,4)
    addq $1, %rcx
    jmp ib_class_minor_ty__cp2
ib_class_minor_ty__cp2d:
    movq %rax, %rdi
    movl 4(%r12), %esi
    addq %rbp, %rsi
    movq 8(%rsp), %rdx
    movl 80(%rsp), %ecx
    callq ib_close_tele
    movl %eax, %eax
    jmp ib_class_minor_ty__ret
ib_class_minor_ty__none:
    xorl %eax, %eax
ib_class_minor_ty__ret:
    addq $104, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_class_minor_ty, .-ib_class_minor_ty
