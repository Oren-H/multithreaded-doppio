# @function decl_kind

.text
.globl decl_kind
.type decl_kind, @function
decl_kind:
    movl %edi, %eax
    shlq $5, %rax
    addq 1080(%r14), %rax
    movzbl (%rax), %eax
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
.size decl_kind, .-decl_kind
