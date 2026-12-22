# @function defeq_spine
.text
.globl defeq_spine
.type defeq_spine, @function
defeq_spine:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq %rdi, %rbx
    movq %rsi, %rbp
    movq %rdx, %r13
    movq %rdi, %rax
    movq %rsi, %r9
defeq_spine__hw:
    cmpb $5, 0(%r15,%rax,4)
    jne defeq_spine__hw_done
    cmpb $5, 0(%r15,%r9,4)
    jne defeq_spine__false
    movl 4(%r15,%rax,4), %eax
    movl 4(%r15,%r9,4), %r9d
    jmp defeq_spine__hw
defeq_spine__hw_done:
    cmpb $4, 0(%r15,%rax,4)
    jne defeq_spine__false
    cmpb $4, 0(%r15,%r9,4)
    jne defeq_spine__false
    movl 8(%r15,%rax,4), %ecx
    cmpl 8(%r15,%r9,4), %ecx
    jne defeq_spine__false
    movq %rax, %r12
    movl 12(%r15,%rax,4), %edi
    movl 12(%r15,%r9,4), %esi
    callq lvl_equiv_list
    cmpl $1, %eax
    jne defeq_spine__false
    cmpq %r12, %rbx
    je defeq_spine__true
defeq_spine__loop:
    movl 8(%r15,%rbx,4), %edi
    movl 8(%r15,%rbp,4), %esi
    cmpl %esi, %edi
    jne defeq_spine__call
    subq $1, 64(%r14)
    jb cl_exhausted
defeq_spine__next:
    movl 4(%r15,%rbx,4), %ebx
    movl 4(%r15,%rbp,4), %ebp
    cmpq %r12, %rbx
    jne defeq_spine__loop
defeq_spine__true:
    movl $1, %eax
    jmp defeq_spine__out
defeq_spine__false:
    xorl %eax, %eax
defeq_spine__out:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
defeq_spine__call:
    movq %r13, %rdx
    callq defeq
    testl %eax, %eax
    jne defeq_spine__next
    jmp defeq_spine__false
.size defeq_spine, .-defeq_spine
