# @function ib_params_ok

.text
.globl ib_params_ok
.type ib_params_ok, @function
ib_params_ok:
    movl %edi, %edi
    movl %esi, %esi
    movq 1112(%r14), %r8
    leaq (%r8,%rdi,8), %r8
    movq (%r8), %r9
    addq $8, %r8
    movzwl %r9w, %ecx
ib_params_ok__types:
    testl %ecx, %ecx
    je ib_params_ok__ctors0
    movl 16(%r8), %eax
    xorl %edx, %edx
ib_params_ok__tele:
    cmpb $7, (%r15,%rax,4)
    jne ib_params_ok__teled
    addq $1, %rdx
    movl 8(%r15,%rax,4), %eax
    jmp ib_params_ok__tele
ib_params_ok__teled:
    cmpb $3, (%r15,%rax,4)
    jne ib_params_ok__type_next
    cmpq %rdx, %rsi
    ja ib_params_ok__no
ib_params_ok__type_next:
    addq $32, %r8
    subl $1, %ecx
    jmp ib_params_ok__types
ib_params_ok__ctors0:
    shrq $16, %r9
    movzwl %r9w, %ecx
ib_params_ok__ctors:
    testl %ecx, %ecx
    je ib_params_ok__yes
    movl 24(%r8), %eax
    cmpq %rsi, %rax
    jne ib_params_ok__no
    addq $32, %r8
    subl $1, %ecx
    jmp ib_params_ok__ctors
ib_params_ok__yes:
    movl $1, %eax
    retq
ib_params_ok__no:
    xorl %eax, %eax
    retq
.size ib_params_ok, .-ib_params_ok
