# @function pr_prepare

.text
.globl pr_prepare
.type pr_prepare, @function
pr_prepare:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq 1088(%r14), %r10
    cmpq $6, %r10
    jb cl_exhausted
    movq 1096(%r14), %rax
    cmpq %rax, %r10
    ja cl_exhausted
pr_prepare__n_ok:
    movq 1120(%r14), %r13
    movq 1128(%r14), %rax
    cmpq %rax, %r13
    ja cl_exhausted
    movq 1080(%r14), %r9
    movq 1192(%r14), %r11
    movq 1112(%r14), %r12
    movq $0, (%r11)
    movq $0, 8(%r11)
    movq $0, 16(%r11)
    movl $6, %ebx
pr_prepare__a_rec:
    cmpq %r10, %rbx
    je pr_prepare__a_done
    movq %rbx, %rax
    shlq $5, %rax
    addq %r9, %rax
    movzbl (%rax), %ecx
    cmpl $6, %ecx
    je pr_prepare__a_ind
    movl 8(%rax), %edx
    movzbl 20(%r15,%rdx,4), %ecx
    andl $31, %ecx
    subl $1, %ecx
    cmpl $5, %ecx
    ja pr_prepare__a_next
    cmpl $0, (%r11,%rcx,4)
    jne pr_prepare__a_next
    leal 1(%rbx), %edx
    movl %edx, (%r11,%rcx,4)
    jmp pr_prepare__a_next
pr_prepare__a_ind:
    movq 24(%rax), %rcx
    cmpq %r13, %rcx
    jae cl_exhausted
    movq %r13, %r8
    subq %rcx, %r8
    subq $1, %r8
    leaq (%r12,%rcx,8), %rsi
    movq (%rsi), %rdx
    movzwl %dx, %edi
    movq %rdx, %rax
    shrq $16, %rax
    movzwl %ax, %eax
    addq %rax, %rdi
    shrq $32, %rdx
    movzwl %dx, %edx
    addq %rdx, %rdi
    addq $8, %rsi
pr_prepare__a_mem:
    testq %rdi, %rdi
    je pr_prepare__a_next
    cmpq $4, %r8
    jb cl_exhausted
    movl 8(%rsi), %edx
    movzbl 20(%r15,%rdx,4), %ecx
    andl $31, %ecx
    subl $1, %ecx
    cmpl $5, %ecx
    ja pr_prepare__a_step
    cmpl $0, (%r11,%rcx,4)
    jne pr_prepare__a_step
    leal 1(%rbx), %edx
    movl %edx, (%r11,%rcx,4)
pr_prepare__a_step:
    movl $4, %eax
    cmpb $3, (%rsi)
    jne pr_prepare__a_adv
    movl 20(%rsi), %ecx
    leaq (%rax,%rcx,2), %rax
pr_prepare__a_adv:
    cmpq %rax, %r8
    jb cl_exhausted
    subq %rax, %r8
    leaq (%rsi,%rax,8), %rsi
    subq $1, %rdi
    jmp pr_prepare__a_mem
pr_prepare__a_next:
    addq $1, %rbx
    jmp pr_prepare__a_rec
pr_prepare__a_done:
    xorl %ecx, %ecx
pr_prepare__c_k:
    cmpl $5, %ecx
    je pr_prepare__c_done
    movl (%r11,%rcx,4), %eax
    leal 1(%rcx), %edx
    testl %eax, %eax
    je pr_prepare__c_knext
pr_prepare__c_j:
    cmpl $6, %edx
    je pr_prepare__c_knext
    cmpl (%r11,%rdx,4), %eax
    je cl_decline
    addl $1, %edx
    jmp pr_prepare__c_j
pr_prepare__c_knext:
    addl $1, %ecx
    jmp pr_prepare__c_k
pr_prepare__c_done:
    movl (%r11), %ebx
    movl 4(%r11), %ebp
    movl 8(%r11), %r12d
    movl 12(%r11), %r13d
    movl 16(%r11), %esi
    movl 20(%r11), %edi
    movq %r10, %r8
    movl $6, %eax
    movl $6, %edx
pr_prepare__b_rec:
    cmpq %r8, %rax
    je pr_prepare__b_done
    leal 1(%rax), %ecx
    cmpl %ecx, %ebx
    je pr_prepare__b_next
    cmpl %ecx, %ebp
    je pr_prepare__b_next
    cmpl %ecx, %r12d
    je pr_prepare__b_next
    cmpl %ecx, %r13d
    je pr_prepare__b_next
    cmpl %ecx, %esi
    je pr_prepare__b_next
    cmpl %ecx, %edi
    je pr_prepare__b_next
    movl %eax, (%r11,%rdx,4)
    addq $1, %rdx
pr_prepare__b_next:
    addq $1, %rax
    jmp pr_prepare__b_rec
pr_prepare__b_done:
    movq %rdx, 1200(%r14)
    xorl %ecx, %ecx
pr_prepare__f_k:
    cmpl $6, %ecx
    je pr_prepare__f_done
    movl (%r11,%rcx,4), %eax
    testl %eax, %eax
    je pr_prepare__f_prelude
    subl $1, %eax
    movl %eax, (%r11,%rcx,4)
    addl $1, %ecx
    jmp pr_prepare__f_k
pr_prepare__f_prelude:
    movl %ecx, (%r11,%rcx,4)
    addl $1, %ecx
    jmp pr_prepare__f_k
pr_prepare__f_done:
    callq pr_hoist
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size pr_prepare, .-pr_prepare
