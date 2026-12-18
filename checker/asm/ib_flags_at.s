# @function ib_flags_at

.text
.globl ib_flags_at
.type ib_flags_at, @function
ib_flags_at:
    movl %esi, %esi
    movl 24(%rdi), %r8d
    xorl %eax, %eax
    xorl %edx, %edx
    testl $4, %r8d
    je ib_flags_at__derived
    cmpl 0(%rdi), %esi
    jae ib_flags_at__decl_n
    movq 48(%rdi), %rcx
    leaq (%rsi,%rsi,4), %r9
    movl 32(%rcx,%r9,8), %eax
    movl %eax, %r10d
    andl $16128, %eax
    andl $256, %r10d
    subl %r10d, %eax
ib_flags_at__decl_n:
    testl $1, %r8d
    jne ib_flags_at__done
    movl $1, %edx
    testl $2, %r8d
    je ib_flags_at__done
    cmpl $0, 0(%rdi)
    je ib_flags_at__bounded
    movq 48(%rdi), %rcx
    testl $512, 32(%rcx)
    jne ib_flags_at__done
ib_flags_at__bounded:
    movl $3, %edx
    retq
ib_flags_at__derived:
    testl $2, %r8d
    je ib_flags_at__d_large
    orl $512, %eax
ib_flags_at__d_large:
    testl $1, %r8d
    je ib_flags_at__d_member
    orl $8192, %eax
ib_flags_at__d_member:
    cmpl 0(%rdi), %esi
    jae ib_flags_at__done
    movq 48(%rdi), %rcx
    leaq (%rsi,%rsi,4), %r9
    leaq (%rcx,%r9,8), %rcx
    cmpl $1, 20(%rcx)
    jne ib_flags_at__done
    cmpl $0, 12(%rcx)
    jne ib_flags_at__d_k
    orl $2048, %eax
    orl $4096, %eax
ib_flags_at__d_k:
    cmpl $1, 0(%rdi)
    jne ib_flags_at__done
    testl $2, %r8d
    je ib_flags_at__done
    movl 16(%rcx), %r9d
    leaq (%r9,%r9,2), %r9
    movq 56(%rdi), %r10
    cmpl $0, 8(%r10,%r9,8)
    jne ib_flags_at__done
    orl $1024, %eax
ib_flags_at__done:
    retq
.size ib_flags_at, .-ib_flags_at
