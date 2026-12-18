# @function ib_rec_target

.text
.globl ib_rec_target
.type ib_rec_target, @function
ib_rec_target:
    pushq %rbx
    pushq %rbp
    subq $8, %rsp
    movq %rdi, %rbx
    movq %rsi, %rbp
    movq %rdx, %rdi
    movl %ecx, %esi
    callq ib_strip_pis_body
    testq %rax, %rax
    je ib_rec_target__none
    cmpb $7, (%r15,%rax,4)
    jne ib_rec_target__none
    movl 4(%r15,%rax,4), %eax
ib_rec_target__head:
    cmpb $5, (%r15,%rax,4)
    jne ib_rec_target__headed
    movl 4(%r15,%rax,4), %eax
    jmp ib_rec_target__head
ib_rec_target__headed:
    cmpb $4, (%r15,%rax,4)
    jne ib_rec_target__none
    movl 8(%r15,%rax,4), %ecx
    xorl %eax, %eax
ib_rec_target__scan:
    cmpq %rbp, %rax
    jae ib_rec_target__none
    cmpl %ecx, (%rbx,%rax,4)
    je ib_rec_target__done
    addq $1, %rax
    jmp ib_rec_target__scan
ib_rec_target__none:
    movq %rbp, %rax
ib_rec_target__done:
    addq $8, %rsp
    popq %rbp
    popq %rbx
    retq
.size ib_rec_target, .-ib_rec_target
