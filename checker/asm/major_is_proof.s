# @function major_is_proof
.text
.globl major_is_proof
.type major_is_proof, @function
major_is_proof:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    subq $8, %rsp
    movl %edi, %ebx
    movq %rcx, %rbp
    movl 32(%rsi), %eax
    testl %eax, %eax
    je major_is_proof__fast
    movl 36(%rsi), %eax
    leaq (%rdx,%rax,8), %rax
    movl 0(%rax), %edi
    callq env_find
    testq %rax, %rax
    je major_is_proof__fast
    cmpb $5, 0(%rax)
    jne major_is_proof__fast
    movl 20(%rax), %edi
    callq env_find
    testq %rax, %rax
    je major_is_proof__fast
    cmpb $4, 0(%rax)
    jne major_is_proof__fast
    testl $131072, 0(%rax)
    jne major_is_proof__false
major_is_proof__fast:
    movl %ebx, %edi
    callq prop_pw
    cmpl $1, %eax
    je major_is_proof__false
    cmpl $2, %eax
    je major_is_proof__true
    movl %ebx, %edi
    movl $1, %esi
    movq %rbp, %rdx
    callq asks_infer
    movl %eax, %edi
    movq %rbp, %rsi
    callq is_prop_type
    jmp major_is_proof__out
major_is_proof__true:
    movl $1, %eax
    jmp major_is_proof__out
major_is_proof__false:
    xorl %eax, %eax
major_is_proof__out:
    addq $8, %rsp
    popq %rbp
    popq %rbx
    retq
.size major_is_proof, .-major_is_proof
