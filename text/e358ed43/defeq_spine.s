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
    xorl %r12d, %r12d
defeq_spine__ha:
    movzbl 0(%r15,%rax,4), %ecx
    cmpl $5, %ecx
    jne defeq_spine__ha_done
    movl 4(%r15,%rax,4), %eax
    addq $1, %r12
    jmp defeq_spine__ha
defeq_spine__ha_done:
    cmpl $4, %ecx
    jne defeq_spine__false
    movq %rax, %r8
    movq %rbp, %rax
    xorl %r9d, %r9d
defeq_spine__hb:
    movzbl 0(%r15,%rax,4), %ecx
    cmpl $5, %ecx
    jne defeq_spine__hb_done
    movl 4(%r15,%rax,4), %eax
    addq $1, %r9
    jmp defeq_spine__hb
defeq_spine__hb_done:
    cmpl $4, %ecx
    jne defeq_spine__false
    movl 8(%r15,%r8,4), %ecx
    cmpl 8(%r15,%rax,4), %ecx
    jne defeq_spine__false
    cmpq %r9, %r12
    jne defeq_spine__false
    movl 12(%r15,%r8,4), %edi
    movl 12(%r15,%rax,4), %esi
    callq lvl_equiv_list
    cmpl $1, %eax
    jne defeq_spine__false
defeq_spine__loop:
    testq %r12, %r12
    je defeq_spine__true
    movl 8(%r15,%rbx,4), %edi
    movl 8(%r15,%rbp,4), %esi
    movq %r13, %rdx
    callq defeq
    testl %eax, %eax
    je defeq_spine__false
    movl 4(%r15,%rbx,4), %ebx
    movl 4(%r15,%rbp,4), %ebp
    subq $1, %r12
    jmp defeq_spine__loop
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
.size defeq_spine, .-defeq_spine
