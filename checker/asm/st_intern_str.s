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
    je st_intern_str__tail
st_intern_str__words:
    movq (%rdi,%rax,8), %r10
    movq %r10, 16(%r8,%rax,8)
    addq $1, %rax
    cmpq %r9, %rax
    jb st_intern_str__words
st_intern_str__tail:
    shlq $3, %rax
    cmpq %rsi, %rax
    jae st_intern_str__done
st_intern_str__bytes:
    movzbl (%rdi,%rax), %r10d
    movb %r10b, 16(%r8,%rax)
    addq $1, %rax
    cmpq %rsi, %rax
    jb st_intern_str__bytes
st_intern_str__done:
    movq %rdx, %rdi
    xorl %esi, %esi
    jmp st_gen_var
.size st_intern_str, .-st_intern_str
