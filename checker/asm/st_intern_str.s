# @function st_intern_str
.text
.globl st_intern_str
.type st_intern_str, @function
st_intern_str:
    movq %rsi, %rax
    shrq $32, %rax
    jne cl_exhausted
    leaq 7(%rsi), %rcx
    shrq $3, %rcx
    leaq 2(%rcx), %rdx
    movq 72(%r14), %rcx
    leaq 1(%rcx), %r8
    andq $-2, %r8
    leaq (%r8,%rdx,2), %r9
    cmpq 80(%r14), %r9
    ja cl_exhausted
    movl $0, (%r15,%rcx,4)
    movq %r8, 72(%r14)
    leaq (%r15,%r8,4), %r8
    movq $0, -8(%r8,%rdx,8)
    movq $1052, 0(%r8)
    movq %rsi, 8(%r8)
    movq %rsi, %r9
    shrq $3, %r9
    xorl %eax, %eax
    testq %r9, %r9
    je st_intern_str__short
st_intern_str__words:
    movq (%rdi,%rax,8), %r10
    movq %r10, 16(%r8,%rax,8)
    addq $1, %rax
    cmpq %r9, %rax
    jb st_intern_str__words
st_intern_str__tail:
    movl %esi, %ecx
    andl $7, %ecx
    je st_intern_str__done
    movq -8(%rdi,%rsi), %r10
    negl %ecx
    shll $3, %ecx
    shrq %cl, %r10
    movq %r10, 16(%r8,%rax,8)
    jmp st_intern_str__done
st_intern_str__short:
    cmpl $4, %esi
    jb st_intern_str__two
    movl (%rdi), %r10d
    movl -4(%rdi,%rsi), %ecx
    movl %r10d, 16(%r8)
    movl %ecx, 12(%r8,%rsi)
    jmp st_intern_str__done
st_intern_str__two:
    cmpl $2, %esi
    jb st_intern_str__one
    movzwl (%rdi), %r10d
    movzbl -1(%rdi,%rsi), %ecx
    movw %r10w, 16(%r8)
    movb %cl, 15(%r8,%rsi)
    jmp st_intern_str__done
st_intern_str__one:
    testl %esi, %esi
    je st_intern_str__done
    movzbl (%rdi), %r10d
    movb %r10b, 16(%r8)
st_intern_str__done:
    movq %rdx, %rdi
    xorl %esi, %esi
    jmp st_gen_var
.size st_intern_str, .-st_intern_str
