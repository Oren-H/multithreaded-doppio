# @function decl_kind
.text
.globl decl_kind
.type decl_kind, @function
decl_kind:
    movl %edi, %eax
    shlq $5, %rax
    addq 1080(%r14), %rax
    movq %rax, %rcx
    movzbl (%rax), %eax
    cmpq $0, 2560(%r14)
    jne decl_kind__before
decl_kind__check:
    cmpl $3, %eax
    je check_thm_val
    cmpl $2, %eax
    je check_defn_val
    cmpl $6, %eax
    je ib_check_ind_decl
    cmpl $1, %eax
    je check_axiom
    cmpl $4, %eax
    je check_opaque_val
    cmpl $5, %eax
    je check_quot
    jmp cl_exhausted
decl_kind__before:
    subq $1, 2560(%r14)
    movl %eax, %edx
    subl $2, %edx
    cmpl $2, %edx
    ja decl_kind__check
    movl 8(%rcx), %edx
    cmpl $0, 16(%r15,%rdx,4)
    jne decl_kind__check
    cmpl $3, %eax
    je decl_kind__thm
    cmpl $2, %eax
    je decl_kind__defn
    cmpl 8420(%r14), %edx
    je decl_kind__check
    cmpl 8424(%r14), %edx
    je decl_kind__check
    movq %rcx, %rdi
    jmp env_install_opaque
decl_kind__defn:
    movzbl 20(%r15,%rdx,4), %edx
    andl $31, %edx
    cmpl $8, %edx
    jae decl_kind__check
    movq %rcx, %rdi
    jmp env_install_defn
decl_kind__thm:
    movq %rcx, %rdi
    jmp env_install_thm
.size decl_kind, .-decl_kind
