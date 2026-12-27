# @function rg_decl_step
.text
.globl rg_decl_step
.type rg_decl_step, @function
rg_decl_step:
    pushq %rbx
    pushq %r12
    subq $8, %rsp
    movl %edi, %ebx
    movq 1256(%r14), %r12
    callq rg_decl_gate
    movl %ebx, %edi
    callq basis_names_ok
    testl %eax, %eax
    je cl_reject
    movq %r12, %rdi
    callq env_facts_ok
    testl %eax, %eax
    je cl_exhausted
    addq $8, %rsp
    popq %r12
    popq %rbx
    retq
.size rg_decl_step, .-rg_decl_step
