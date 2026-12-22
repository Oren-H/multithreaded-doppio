# @function dom_match_go0
.text
.globl dom_match_go0
.type dom_match_go0, @function
dom_match_go0:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    cmpw $0, 2(%r15,%rdi,4)
    je dom_match_go0__same
    cmpb $5, 0(%r15,%rdi,4)
    jne dom_match_go
    cmpb $5, 0(%r15,%rsi,4)
    jne dom_match_go0__no
dom_match_go0__app:
    movl 8(%r15,%rdi,4), %ecx
    movl 8(%r15,%rsi,4), %r8d
    cmpb $1, 0(%r15,%rcx,4)
    jne dom_match_go0__app_nb
    movq 8(%r15,%rcx,4), %rax
    cmpq %r11, %rax
    jae dom_match_go0__no
    negq %rax
    movl -4(%r10,%rax,4), %r9d
    je dom_match_go0__app_w
    cmpw $0, 2(%r15,%r9,4)
    jne dom_match_go0__no
dom_match_go0__app_w:
    cmpl %r8d, %r9d
    jne dom_match_go0__no
dom_match_go0__app_f:
    movl 4(%r15,%rdi,4), %edi
    movl 4(%r15,%rsi,4), %esi
    cmpw $0, 2(%r15,%rdi,4)
    je dom_match_go0__same
    cmpb $5, 0(%r15,%rdi,4)
    jne dom_match_go
    cmpb $5, 0(%r15,%rsi,4)
    je dom_match_go0__app
dom_match_go0__no:
    xorl %eax, %eax
    retq
dom_match_go0__same:
    xorl %eax, %eax
    cmpl %esi, %edi
    sete %al
    retq
dom_match_go0__app_cut:
    cmpl %r8d, %ecx
    je dom_match_go0__app_f
    xorl %eax, %eax
    retq
dom_match_go0__app_nb:
    cmpw $0, 2(%r15,%rcx,4)
    je dom_match_go0__app_cut
dom_match_go0__app_call:
    pushq %rdi
    pushq %rsi
    pushq %rdx
    movl %ecx, %edi
    movl %r8d, %esi
    callq dom_match_go0
    popq %rdx
    popq %rsi
    popq %rdi
    testl %eax, %eax
    jne dom_match_go0__app_f
    retq
.size dom_match_go0, .-dom_match_go0
