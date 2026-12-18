# @function decl_step

.text
.globl decl_step
.type decl_step, @function
decl_step:
    pushq %rbx
    pushq %r12
    subq $8, %rsp
    movl %edi, %ebx
    movq 1256(%r14), %r12
    callq b3_and_pin_ok
    testl %eax, %eax
    je cl_reject
    movl %ebx, %edi
    callq decl_kind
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
.size decl_step, .-decl_step
