# @function defeq_offset

.text
.globl defeq_offset
.type defeq_offset, @function
defeq_offset:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movzbl 0(%r15,%rdi,4), %eax
    cmpl $5, %eax
    jne defeq_offset__fa
    movl 4(%r15,%rdi,4), %eax
    cmpl 8476(%r14), %eax
    je defeq_offset__full
defeq_offset__fb:
    movzbl 0(%r15,%rsi,4), %eax
    cmpl $5, %eax
    jne defeq_offset__fb2
    movl 4(%r15,%rsi,4), %eax
    cmpl 8476(%r14), %eax
    je defeq_offset__full
defeq_offset__fnone:
    movl $2, %eax
    retq
defeq_offset__fa:
    cmpl $9, %eax
    je defeq_offset__full
    cmpl 8472(%r14), %edi
    jne defeq_offset__fb
    jmp defeq_offset__full
defeq_offset__fb2:
    cmpl $9, %eax
    je defeq_offset__full
    cmpl 8472(%r14), %esi
    jne defeq_offset__fnone
defeq_offset__full:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %r12
    movq %rsi, %rbx
    movq %rdx, %rbp
    cmpl 8472(%r14), %edi
    je defeq_offset__za
    movzbl 0(%r15,%rdi,4), %eax
    cmpl $9, %eax
    jne defeq_offset__lits
    testl $2048, 0(%r15,%rdi,4)
    jne defeq_offset__lits
    cmpq $0, 8(%r15,%rdi,4)
    jne defeq_offset__lits
defeq_offset__za:
    cmpl 8472(%r14), %esi
    je defeq_offset__true
    movzbl 0(%r15,%rsi,4), %eax
    cmpl $9, %eax
    jne defeq_offset__lits
    testl $2048, 0(%r15,%rsi,4)
    jne defeq_offset__lits
    cmpq $0, 8(%r15,%rsi,4)
    je defeq_offset__true
defeq_offset__lits:
    movzbl 0(%r15,%r12,4), %eax
    movzbl 0(%r15,%rbx,4), %ecx
    cmpl $9, %eax
    je defeq_offset__lit_a
    cmpl $10, %eax
    jne defeq_offset__pred_a
defeq_offset__lit_a:
    cmpl $9, %ecx
    je defeq_offset__none
    cmpl $10, %ecx
    je defeq_offset__none
defeq_offset__pred_a:
    movq %r12, %rdi
    cmpl $9, %eax
    je defeq_offset__pred_a_lit
    cmpl $5, %eax
    jne defeq_offset__pred_a_none
    movl 4(%r15,%rdi,4), %eax
    cmpl 8476(%r14), %eax
    jne defeq_offset__pred_a_none
    movl 8(%r15,%rdi,4), %r12d
    jmp defeq_offset__pred_b
defeq_offset__pred_a_lit:
    testl $2048, 0(%r15,%rdi,4)
    jne defeq_offset__pred_a_call
    cmpq $0, 8(%r15,%rdi,4)
    je defeq_offset__pred_a_none
defeq_offset__pred_a_call:
    callq nat_pred
    movq %rax, %r12
    jmp defeq_offset__pred_b
defeq_offset__pred_a_none:
    xorl %r12d, %r12d
defeq_offset__pred_b:
    movq %rbx, %rdi
    movzbl 0(%r15,%rdi,4), %eax
    cmpl $9, %eax
    je defeq_offset__pred_b_lit
    cmpl $5, %eax
    jne defeq_offset__none
    movl 4(%r15,%rdi,4), %eax
    cmpl 8476(%r14), %eax
    jne defeq_offset__none
    movl 8(%r15,%rdi,4), %esi
    jmp defeq_offset__both
defeq_offset__pred_b_lit:
    testl $2048, 0(%r15,%rdi,4)
    jne defeq_offset__pred_b_call
    cmpq $0, 8(%r15,%rdi,4)
    je defeq_offset__none
defeq_offset__pred_b_call:
    callq nat_pred
    movq %rax, %rsi
defeq_offset__both:
    testq %r12, %r12
    je defeq_offset__none
    movq %r12, %rdi
    movq %rbp, %rdx
    callq defeq
    jmp defeq_offset__out
defeq_offset__true:
    movl $1, %eax
    jmp defeq_offset__out
defeq_offset__none:
    movl $2, %eax
defeq_offset__out:
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size defeq_offset, .-defeq_offset
