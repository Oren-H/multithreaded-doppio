# @function lit_ok
.text
.globl lit_ok
.type lit_ok, @function
lit_ok:
    movl 704(%r14), %eax
    testl %edi, %eax
    jne lit_ok__yes
    cmpq $0, 536(%r14)
    jne lit_ok__ovl
    xorl %eax, %eax
    retq
lit_ok__yes:
    movl $1, %eax
    retq
lit_ok__ovl:
    pushq %rbx
    movl %edi, %ebx
    movl 8204(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    movl 8208(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    movl 8212(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    testl $1, %ebx
    jne lit_ok__found
    movl 8568(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    movl 8572(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    movl 8576(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    movl 8580(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    movl 8584(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    movl 8588(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    movl 8264(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    movl 8268(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    movl 8272(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    testl $2, %ebx
    je lit_ok__found
    movl 8256(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    movl 8592(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
    movl 8280(%r14), %edi
    callq env_find
    testq %rax, %rax
    je lit_ok__no
lit_ok__found:
    movl $1, %eax
    popq %rbx
    retq
lit_ok__no:
    xorl %eax, %eax
    popq %rbx
    retq
.size lit_ok, .-lit_ok
