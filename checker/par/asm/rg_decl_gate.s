# @function rg_decl_gate
.text
.globl rg_decl_gate
.type rg_decl_gate, @function
rg_decl_gate:
    pushq %rbx
    movq %rdi, %rbx
    movl %edi, %edi
    callq decl_stores_string
    testl %eax, %eax
    jne rg_decl_gate__str
    movq %rbx, %rdi
    popq %rbx
    jmp rg_decl_kind
rg_decl_gate__str:
    callq str_cert_pin
    movq %rbx, %rdi
    callq rg_decl_kind
    callq str_table_ok
    testl %eax, %eax
    je cl_decline
    testb $4, 704(%r14)
    je cl_decline
    movl 8256(%r14), %edi
    callq env_find
    testq %rax, %rax
    je cl_decline
    movl 8592(%r14), %edi
    callq env_find
    testq %rax, %rax
    je cl_decline
    popq %rbx
    retq
.size rg_decl_gate, .-rg_decl_gate
