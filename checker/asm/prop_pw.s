# @function prop_pw prop_pw_lsub
.text
.globl prop_pw
.type prop_pw, @function
prop_pw:
prop_pw__walk:
    cmpb $5, 0(%r15,%rdi,4)
    jne prop_pw__head
prop_pw__app:
    movl 4(%r15,%rdi,4), %edi
    cmpb $5, 0(%r15,%rdi,4)
    je prop_pw__app
prop_pw__head:
    cmpb $4, 0(%r15,%rdi,4)
    je prop_pw__const
    movzbl 0(%r15,%rdi,4), %eax
    cmpl $2, %eax
    je prop_pw__fvar
    cmpl $6, %eax
    je prop_pw__lam
    cmpl $1, %eax
    je prop_pw__ret0
    cmpl $8, %eax
    je prop_pw__let
    cmpl $11, %eax
    je prop_pw__proj
prop_pw__ret1:
    movl $1, %eax
    retq
prop_pw__lam:
    movl 8(%r15,%rdi,4), %edi
    jmp prop_pw__walk
prop_pw__let:
    movl 24(%r15,%rdi,4), %edi
    jmp prop_pw__walk
prop_pw__fvar:
    movl 12(%r15,%rdi,4), %edi
    xorl %r8d, %r8d
    jmp prop_pw__tsp
prop_pw__proj:
    pushq %rdi
    movl 8(%r15,%rdi,4), %edi
    callq env_find_table
    popq %rdi
    testq %rax, %rax
    je prop_pw__ret0
    movl 4(%rax), %ecx
    movq 24(%r15,%rdi,4), %rdx
    cmpq %rcx, %rdx
    jae prop_pw__ret0
    movl 16(%rax,%rdx,4), %edi
    movabsq $4294967296, %r8
    jmp prop_pw__tsp
prop_pw__const_slow:
    pushq %rdi
    movl %ecx, %edi
    callq env_find
    popq %rdi
    testq %rax, %rax
    jne prop_pw__const_found
prop_pw__ret0:
    xorl %eax, %eax
    retq
prop_pw__const:
    movabsq $11400714819323198485, %rax
    imulq %rdi, %rax
    shrq $40, %rax
    andq $-8, %rax
    movq 1576(%r14), %rcx
prop_pw__pwm_probe:
    movq (%rcx,%rax), %rdx
    testq %rdx, %rdx
    je prop_pw__pwm_miss
    cmpl %edi, %edx
    je prop_pw__pwm_hit
    addq $8, %rax
    andq $16777208, %rax
    jmp prop_pw__pwm_probe
prop_pw__pwm_hit:
    shrq $32, %rdx
    movl %edx, %eax
    retq
prop_pw__pwm_miss:
    movl 8(%r15,%rdi,4), %ecx
    movl 16(%r15,%rcx,4), %eax
    testl %eax, %eax
    je prop_pw__const_slow
    movq 1248(%r14), %rdx
    leaq (%rdx,%rax,8), %rax
prop_pw__const_found:
    movl 12(%rax), %ecx
    movl (%rdx,%rcx,8), %ecx
    movl 12(%r15,%rdi,4), %esi
    movl %edi, %r8d
    cmpq 8(%r15,%rsi,4), %rcx
    jne prop_pw__r0
    movl 16(%rax), %edi
prop_pw__tsp:
    movl %edi, %esi
    xorl %r11d, %r11d
    cmpb $7, 0(%r15,%rdi,4)
    jne prop_pw__tsp_npi
prop_pw__tsp_pi:
    movl 8(%r15,%rdi,4), %edi
    cmpb $7, 0(%r15,%rdi,4)
    jne prop_pw__tsp_pio
    movl 8(%r15,%rdi,4), %edi
    addq $2, %r11
    cmpb $7, 0(%r15,%rdi,4)
    je prop_pw__tsp_pi
    jmp prop_pw__tsp_npi
prop_pw__tsp_pio:
    addq $1, %r11
prop_pw__tsp_npi:
    movzbl 0(%r15,%rdi,4), %eax
    cmpl $3, %eax
    je prop_pw__r1
    xorl %r10d, %r10d
    cmpl $5, %eax
    jne prop_pw__htp
prop_pw__tsp_app:
    movl 4(%r15,%rdi,4), %edi
    addq $1, %r10
    cmpb $5, 0(%r15,%rdi,4)
    je prop_pw__tsp_app
    movzbl 0(%r15,%rdi,4), %eax
prop_pw__htp:
    cmpl $4, %eax
    je prop_pw__htp_const
    cmpl $1, %eax
    je prop_pw__htp_bvar
    cmpl $2, %eax
    jne prop_pw__r0
    movl 12(%r15,%rdi,4), %esi
    xorl %r9d, %r9d
    jmp prop_pw__peel
prop_pw__htp_bvar:
    movq 8(%r15,%rdi,4), %rax
    cmpq %r11, %rax
    jae prop_pw__r0
    movq %r11, %rcx
    subq %rax, %rcx
    subq $1, %rcx
prop_pw__bd:
    cmpb $7, 0(%r15,%rsi,4)
    jne prop_pw__r0
    subq $1, %rcx
    jb prop_pw__bd_dom
    movl 8(%r15,%rsi,4), %esi
    jmp prop_pw__bd
prop_pw__bd_dom:
    movl 4(%r15,%rsi,4), %esi
    xorl %r9d, %r9d
    jmp prop_pw__peel
prop_pw__htp_slow:
    pushq %rdi
    pushq %r8
    pushq %r10
    movl %ecx, %edi
    callq env_find
    popq %r10
    popq %r8
    popq %rdi
    testq %rax, %rax
    je prop_pw__r0
    jmp prop_pw__htp_found
prop_pw__htp_const:
    movl 8(%r15,%rdi,4), %ecx
    movl 16(%r15,%rcx,4), %eax
    testl %eax, %eax
    je prop_pw__htp_slow
    movq 1248(%r14), %rdx
    leaq (%rdx,%rax,8), %rax
prop_pw__htp_found:
    movl 12(%rax), %ecx
    movl (%rdx,%rcx,8), %ecx
    movl 12(%r15,%rdi,4), %esi
    cmpq 8(%r15,%rsi,4), %rcx
    jne prop_pw__r0
    movl %edi, %r9d
    movl 16(%rax), %esi
prop_pw__peel:
    testq %r10, %r10
    je prop_pw__peel0
prop_pw__peel_k:
    cmpb $7, 0(%r15,%rsi,4)
    jne prop_pw__uw0
    movl 8(%r15,%rsi,4), %esi
    subq $1, %r10
    jne prop_pw__peel_k
prop_pw__peel0:
    cmpb $3, 0(%r15,%rsi,4)
    je prop_pw__res_sort
prop_pw__uw0:
    movl $4, %r11d
prop_pw__uw:
    movl %esi, %edi
    xorl %ecx, %ecx
    movzbl 0(%r15,%rdi,4), %eax
    cmpl $5, %eax
    jne prop_pw__uw_hd
prop_pw__uw_app:
    movl 4(%r15,%rdi,4), %edi
    addq $1, %rcx
    movzbl 0(%r15,%rdi,4), %eax
    cmpl $5, %eax
    je prop_pw__uw_app
prop_pw__uw_hd:
    cmpl $4, %eax
    jne prop_pw__uw_done
    movl 8(%r15,%rdi,4), %edi
    movl 16(%r15,%rdi,4), %eax
    testl %eax, %eax
    je prop_pw__uw_slow
    movq 1248(%r14), %rdx
    leaq (%rdx,%rax,8), %rax
prop_pw__uw_found:
    cmpb $2, 0(%rax)
    jne prop_pw__uw_done
    movl 20(%rax), %edi
    xorl %edx, %edx
    movzbl 0(%r15,%rdi,4), %eax
    cmpl $6, %eax
    jne prop_pw__uw_lpe
prop_pw__uw_lp:
    movl 8(%r15,%rdi,4), %edi
    addq $1, %rdx
    movzbl 0(%r15,%rdi,4), %eax
    cmpl $6, %eax
    je prop_pw__uw_lp
prop_pw__uw_lpe:
    cmpl $1, %eax
    jne prop_pw__uw_done
    movq 8(%r15,%rdi,4), %rax
    cmpq %rdx, %rax
    jae prop_pw__uw_done
    cmpq %rdx, %rcx
    jne prop_pw__uw_done
    movl %esi, %edi
    testq %rax, %rax
    je prop_pw__uw_take
prop_pw__uw_j:
    movl 4(%r15,%rdi,4), %edi
    subq $1, %rax
    jne prop_pw__uw_j
prop_pw__uw_take:
    movl 8(%r15,%rdi,4), %esi
    subl $1, %r11d
    jne prop_pw__uw
prop_pw__uw_done:
    testq %r10, %r10
    je prop_pw__res
    cmpb $7, 0(%r15,%rsi,4)
    jne prop_pw__r0
    movl 8(%r15,%rsi,4), %esi
    subq $1, %r10
    jne prop_pw__peel_k
    jmp prop_pw__peel0
prop_pw__uw_slow:
    pushq %rsi
    pushq %r8
    pushq %r9
    pushq %r10
    pushq %r11
    pushq %rcx
    subq $8, %rsp
    callq env_find
    addq $8, %rsp
    popq %rcx
    popq %r11
    popq %r10
    popq %r9
    popq %r8
    popq %rsi
    testq %rax, %rax
    jne prop_pw__uw_found
    jmp prop_pw__uw_done
prop_pw__res:
    cmpb $3, 0(%r15,%rsi,4)
    jne prop_pw__r0
prop_pw__res_sort:
    movl 8(%r15,%rsi,4), %edi
    movzbl 0(%r15,%rdi,4), %eax
    cmpl $17, %eax
    je prop_pw__r1
    cmpl $16, %eax
    je prop_pw__c1
    cmpl $20, %eax
    je prop_pw__c2
    pushq %rdi
    pushq %r8
    pushq %r9
    callq lvl_zeroness
    popq %r9
    popq %r8
    popq %rdi
    testl %eax, %eax
    je prop_pw__r1
    cmpl $1, %eax
    jne prop_pw__c2
prop_pw__c1:
    movq %r8, %rcx
    shrq $32, %rcx
    jne prop_pw__r0
    movl $2, %eax
    jmp prop_pw__out
prop_pw__c2:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movl %edi, %ebx
    movq %r8, %rbp
    movl %r9d, %r12d
    testl %r12d, %r12d
    je prop_pw__c2_out
    movl %r12d, %edi
    movl %ebx, %esi
    callq prop_pw_lsub
    movl %eax, %ebx
prop_pw__c2_out:
    testl %ebp, %ebp
    je prop_pw__c2_cls
    movl %ebp, %edi
    movl %ebx, %esi
    callq prop_pw_lsub
    movl %eax, %ebx
prop_pw__c2_cls:
    movl %ebx, %edi
    callq lvl_zeroness
    movq %rbp, %rcx
    shrq $32, %rcx
    testl %eax, %eax
    je prop_pw__c2_one
    testq %rcx, %rcx
    jne prop_pw__c2_zero
    cmpl $1, %eax
    jne prop_pw__c2_one
    movl $2, %eax
    jmp prop_pw__c2_ret
prop_pw__c2_zero:
    xorl %eax, %eax
    jmp prop_pw__c2_ret
prop_pw__c2_one:
    movl $1, %eax
prop_pw__c2_ret:
    movq %rbp, %r8
    popq %r12
    popq %rbp
    popq %rbx
    jmp prop_pw__out
prop_pw__r0:
    xorl %eax, %eax
    jmp prop_pw__out
prop_pw__r1:
    movl $1, %eax
prop_pw__out:
    testl %r8d, %r8d
    je prop_pw__out_ret
    movl %r8d, %edi
    movl 8(%r15,%rdi,4), %ecx
    movl 16(%r15,%rcx,4), %edx
    testl %edx, %edx
    je prop_pw__out_ret
    movq 1248(%r14), %rcx
    leaq (%rcx,%rdx,8), %rdx
    movl 16(%rdx), %esi
    testl $1024, 0(%r15,%rsi,4)
    jne prop_pw__out_ret
    cmpb $7, 0(%r15,%rsi,4)
    jne prop_pw__out_app
prop_pw__out_pi:
    movl 8(%r15,%rsi,4), %esi
    cmpb $7, 0(%r15,%rsi,4)
    je prop_pw__out_pi
prop_pw__out_app:
    cmpb $5, 0(%r15,%rsi,4)
    jne prop_pw__out_hd
prop_pw__out_app_l:
    movl 4(%r15,%rsi,4), %esi
    cmpb $5, 0(%r15,%rsi,4)
    je prop_pw__out_app_l
prop_pw__out_hd:
    cmpb $4, 0(%r15,%rsi,4)
    jne prop_pw__out_put
    movl 8(%r15,%rsi,4), %ecx
    movl 16(%r15,%rcx,4), %edx
    testl %edx, %edx
    je prop_pw__out_ret
    movq 1248(%r14), %rcx
    leaq (%rcx,%rdx,8), %rdx
    movl 16(%rdx), %esi
    testl $1024, 0(%r15,%rsi,4)
    jne prop_pw__out_ret
prop_pw__out_put:
    movl %eax, %esi
    jmp pwm_put
prop_pw__out_ret:
    retq
.size prop_pw, .-prop_pw
.type prop_pw_lsub, @function
prop_pw_lsub:
    pushq %rbx
    pushq %rbp
    subq $8, %rsp
    movl %edi, %ebx
    movl %esi, %ebp
    movl 8(%r15,%rbx,4), %edi
    callq env_find
    testq %rax, %rax
    je cl_exhausted
    movl 12(%rax), %ecx
    leaq (%rdx,%rcx,8), %rdi
    movl (%rdi), %edx
    addq $4, %rdi
    movl 12(%r15,%rbx,4), %esi
    leaq 16(%r15,%rsi,4), %rsi
    movl %ebp, %ecx
    callq lvl_subst
    addq $8, %rsp
    popq %rbp
    popq %rbx
    retq
.size prop_pw_lsub, .-prop_pw_lsub
