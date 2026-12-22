# @function lit_stored lit_type lit_proj byte_lit_data
.text
.globl lit_stored
.type lit_stored, @function
lit_stored:
    cmpl $0, 12(%r15,%rdi,4)
    jne lit_stored__byte
    movl $2, %edi
    jmp lit_ok
lit_stored__byte:
    movl $4, %edi
    jmp lit_ok
.size lit_stored, .-lit_stored
.globl lit_type
.type lit_type, @function
lit_type:
    pushq %rbx
    movl %edi, %ebx
    movl %edi, %edi
    callq lit_stored
    testl %eax, %eax
    je cl_decline
    cmpl $0, 12(%r15,%rbx,4)
    jne lit_type__byte
    callq str_table_ok
    testl %eax, %eax
    je cl_decline
    movl 8520(%r14), %eax
    popq %rbx
    retq
lit_type__byte:
    callq byte_table_ok
    testl %eax, %eax
    je cl_decline
    movl 8604(%r14), %eax
    popq %rbx
    retq
.size lit_type, .-lit_type
.globl lit_proj
.type lit_proj, @function
lit_proj:
    pushq %rbx
    movl %edx, %ebx
    testq %rsi, %rsi
    jne lit_proj__no
    cmpl $0, 12(%r15,%rbx,4)
    jne lit_proj__byte
    cmpl 8256(%r14), %edi
    jne lit_proj__no
    movq %rbx, %rdi
    callq lit_stored
    testl %eax, %eax
    je cl_decline
    callq str_table_ok
    testl %eax, %eax
    je lit_proj__no
    movl 8(%r15,%rbx,4), %edi
    popq %rbx
    jmp st_mk_bytelit
lit_proj__byte:
    cmpl 8568(%r14), %edi
    jne lit_proj__no
    movq %rbx, %rdi
    callq lit_stored
    testl %eax, %eax
    je lit_proj__no
    callq byte_table_ok
    testl %eax, %eax
    je lit_proj__no
    movl 8(%r15,%rbx,4), %edi
    popq %rbx
    jmp byte_lit_data
lit_proj__no:
    xorl %eax, %eax
    popq %rbx
    retq
.size lit_proj, .-lit_proj
.globl byte_lit_data
.type byte_lit_data, @function
byte_lit_data:
    pushq %rbx
    pushq %r12
    pushq %r13
    movl %edi, %edi
    movq 8(%r15,%rdi,4), %r12
    leaq 16(%r15,%rdi,4), %rbx
    movl 8612(%r14), %r13d
byte_lit_data__loop:
    testq %r12, %r12
    je byte_lit_data__done
    movzbl -1(%rbx,%r12), %edi
    subq $1, %r12
    callq st_mk_natlit
    movl 8608(%r14), %edi
    movl %eax, %esi
    callq st_mk_app
    movl 8616(%r14), %edi
    movl %eax, %esi
    callq st_mk_app
    movl %eax, %edi
    movl %r13d, %esi
    callq st_mk_app
    movl %eax, %r13d
    jmp byte_lit_data__loop
byte_lit_data__done:
    movl 8620(%r14), %edi
    movl %r13d, %esi
    callq st_mk_app
    popq %r13
    popq %r12
    popq %rbx
    retq
.size byte_lit_data, .-byte_lit_data
