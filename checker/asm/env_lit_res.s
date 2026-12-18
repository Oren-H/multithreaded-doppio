# @function env_lit_res

.text
.globl env_lit_res
.type env_lit_res, @function
env_lit_res:
    cmpl 8204(%r14), %edi
    je env_lit_res__set
    cmpl 8208(%r14), %edi
    je env_lit_res__set
    cmpl 8212(%r14), %edi
    je env_lit_res__set
    cmpl 8256(%r14), %edi
    je env_lit_res__set
    cmpl 8260(%r14), %edi
    je env_lit_res__set
    cmpl 8264(%r14), %edi
    je env_lit_res__set
    cmpl 8268(%r14), %edi
    je env_lit_res__set
    cmpl 8272(%r14), %edi
    je env_lit_res__set
    cmpl 8276(%r14), %edi
    je env_lit_res__set
    cmpl 8280(%r14), %edi
    je env_lit_res__set
    retq
env_lit_res__set:
    xorl %edx, %edx
    movl 8204(%r14), %ecx
    cmpl $0, 16(%r15,%rcx,4)
    je env_lit_res__store
    movl 8208(%r14), %ecx
    cmpl $0, 16(%r15,%rcx,4)
    je env_lit_res__store
    movl 8212(%r14), %ecx
    cmpl $0, 16(%r15,%rcx,4)
    je env_lit_res__store
    movl $1, %edx
    movl 8256(%r14), %ecx
    cmpl $0, 16(%r15,%rcx,4)
    je env_lit_res__store
    movl 8260(%r14), %ecx
    cmpl $0, 16(%r15,%rcx,4)
    je env_lit_res__store
    movl 8264(%r14), %ecx
    cmpl $0, 16(%r15,%rcx,4)
    je env_lit_res__store
    movl 8268(%r14), %ecx
    cmpl $0, 16(%r15,%rcx,4)
    je env_lit_res__store
    movl 8272(%r14), %ecx
    cmpl $0, 16(%r15,%rcx,4)
    je env_lit_res__store
    movl 8276(%r14), %ecx
    cmpl $0, 16(%r15,%rcx,4)
    je env_lit_res__store
    movl 8280(%r14), %ecx
    cmpl $0, 16(%r15,%rcx,4)
    je env_lit_res__store
    orl $2, %edx
env_lit_res__store:
    movb %dl, 704(%r14)
    retq
.size env_lit_res, .-env_lit_res
