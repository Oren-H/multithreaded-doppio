# @function cap_rehash
.text
.globl cap_rehash
.type cap_rehash, @function
cap_rehash:
    subq $8, %rsp
    movq 128(%r14), %rdi
    movq 136(%r14), %rsi
    addq $4, %rsi
    callq cap_zero_words
    movq 192(%r14), %rdi
    movq 200(%r14), %rsi
    addq $4, %rsi
    callq cap_zero_words
    movq 256(%r14), %rdi
    movq 264(%r14), %rsi
    addq $4, %rsi
    callq cap_zero_words
    movq 320(%r14), %rdi
    movq 328(%r14), %rsi
    addq $8, %rsi
    callq cap_zero_words
    movq 160(%r14), %rax
    movq %rax, 152(%r14)
    movq 224(%r14), %rax
    movq %rax, 216(%r14)
    movq 288(%r14), %rax
    movq %rax, 280(%r14)
    movq $0, 344(%r14)
    movq 2104(%r14), %r8
    movq 2048(%r14), %r9
    movl $2, %edi
    jmp cap_rehash__test
cap_rehash__node:
    movl 0(%r15,%rdi,4), %eax
    movzbl %al, %ecx
    testl %ecx, %ecx
    je cap_rehash__pad
    cmpl $1, %ecx
    jb cl_exhausted
    cmpl $11, %ecx
    ja cap_rehash__notexpr
    movl %ecx, %edx
    subl $5, %edx
    cmpl $2, %edx
    jbe cap_rehash__bin
    movl 16(%r15,%rdi,4), %edx
    cmpq %r9, %rdx
    jb cap_rehash__e2hi
    movl $0, 16(%r15,%rdi,4)
cap_rehash__e2hi:
    movl 20(%r15,%rdi,4), %edx
    cmpq %r9, %rdx
    jb cap_rehash__edisp
    movl $0, 20(%r15,%rdi,4)
cap_rehash__edisp:
    movl $6, %esi
    cmpl $1, %ecx
    je cap_rehash__next
    xorl %edx, %edx
    cmpl $9, %ecx
    je cap_rehash__natlit
    cmpl $4, %ecx
    je cap_rehash__const
    cmpl $8, %ecx
    je cap_rehash__let
    cmpl $11, %ecx
    je cap_rehash__w3key
    jmp cap_rehash__fix
cap_rehash__natlit:
    testl $2048, %eax
    je cap_rehash__fix
    movq 32(%r15,%rdi,4), %rsi
    leaq 10(%rsi,%rsi), %rsi
    leaq 6(%rdi), %rdx
    jmp cap_rehash__var
cap_rehash__const:
    movl 24(%r15,%rdi,4), %edx
    cmpq %r9, %rdx
    jb cap_rehash__c3hi
    movl $0, 24(%r15,%rdi,4)
cap_rehash__c3hi:
    movl 28(%r15,%rdi,4), %edx
    cmpq %r9, %rdx
    jb cap_rehash__c4
    movl $0, 28(%r15,%rdi,4)
cap_rehash__c4:
    movl $8, %esi
    xorl %edx, %edx
    jmp cap_rehash__fix
cap_rehash__w3key:
    movl $8, %esi
    movq 24(%r15,%rdi,4), %rdx
    jmp cap_rehash__fix
cap_rehash__let:
    movl $8, %esi
    movq 24(%r15,%rdi,4), %rdx
    movl 8(%r15,%rdi,4), %eax
    movl 12(%r15,%rdi,4), %r10d
    cmpl %r10d, %eax
    cmovbl %r10d, %eax
    cmpl %edx, %eax
    cmovbl %edx, %eax
    movzbl 0(%r15,%rax,4), %r10d
    addl $8, %eax
    cmpl $8, %r10d
    je cap_rehash__letp
    subl $5, %r10d
    cmpl $2, %r10d
    ja cap_rehash__fix
    subl $4, %eax
    andl $-2, %eax
cap_rehash__letp:
    cmpl %edi, %eax
    je cap_rehash__next
    jmp cap_rehash__fix
cap_rehash__notexpr:
    cmpl $16, %ecx
    jb cl_exhausted
    cmpl $20, %ecx
    ja cap_rehash__notlevel
    movl 16(%r15,%rdi,4), %edx
    cmpq %r9, %rdx
    jb cap_rehash__l3
    movl $0, 16(%r15,%rdi,4)
cap_rehash__l3:
    movl $6, %esi
    xorl %edx, %edx
    jmp cap_rehash__fix
cap_rehash__notlevel:
    cmpl $21, %ecx
    je cap_rehash__llist
    cmpl $28, %ecx
    je cap_rehash__tstr
    cmpl $26, %ecx
    je cap_rehash__w3key
    movl $6, %esi
    xorl %edx, %edx
    cmpl $24, %ecx
    je cap_rehash__fix
    cmpl $25, %ecx
    je cap_rehash__fix
    jmp cl_exhausted
cap_rehash__pad:
    movl $1, %esi
    jmp cap_rehash__next
cap_rehash__llist:
    movq 8(%r15,%rdi,4), %rsi
    addq $1, %rsi
    shrq %rsi
    leaq 4(%rsi,%rsi), %rsi
    movq %rdi, %rdx
    jmp cap_rehash__var
cap_rehash__tstr:
    movq 8(%r15,%rdi,4), %rsi
    addq $7, %rsi
    shrq $3, %rsi
    leaq 4(%rsi,%rsi), %rsi
    movq %rdi, %rdx
    jmp cap_rehash__var
cap_rehash__fix:
    movabsq $11400714819323198485, %r10
    movq %rdx, %rax
    imulq %r10, %rax
    xorq 8(%r15,%rdi,4), %rax
    xorq %rcx, %rax
    imulq %r10, %rax
    movq %rax, %rdx
    shrq $32, %rdx
    andl $2147483647, %edx
    jmp cap_rehash__gen
cap_rehash__var:
    leaq (%rdi,%rsi), %r11
    movabsq $11400714819323198485, %r10
    movzbl 0(%r15,%rdx,4), %eax
    imulq %r10, %rax
    addq $2, %rdx
cap_rehash__vhash:
    xorq 0(%r15,%rdx,4), %rax
    imulq %r10, %rax
    addq $2, %rdx
    cmpq %r11, %rdx
    jne cap_rehash__vhash
    movq %rax, %rdx
    shrq $32, %rdx
    orl $-2147483648, %edx
cap_rehash__gen:
    movzbl 336(%r14), %ecx
    shrq %cl, %rax
    andq $-8, %rax
    movq 320(%r14), %r11
cap_rehash__gprobe:
    movq (%r11,%rax), %r10
    testq %r10, %r10
    je cap_rehash__gput
    addq $8, %rax
    andq 328(%r14), %rax
    jmp cap_rehash__gprobe
cap_rehash__gput:
    movq %rdi, %r10
    shlq $32, %r10
    orq %rdx, %r10
    movq %r10, (%r11,%rax)
    addq $1, 344(%r14)
    jmp cap_rehash__next
cap_rehash__bin:
cap_rehash__bdisp:
    movl $3, %esi
    movl 4(%r15,%rdi,4), %eax
    movl 8(%r15,%rdi,4), %edx
    cmpl %eax, %edx
    cmovbl %eax, %edx
    leal 3(%rdx), %edx
    cmpl %edi, %edx
    je cap_rehash__next
    cmpl $6, %ecx
    je cap_rehash__lam
    cmpl $7, %ecx
    je cap_rehash__pi
cap_rehash__app:
    movl 8(%r15,%rdi,4), %edx
    shlq $32, %rdx
    movl 4(%r15,%rdi,4), %eax
    orq %rax, %rdx
    movabsq $11400714819323198485, %rax
    imulq %rdx, %rax
    mulq 2320(%r14)
    leaq 0(,%rdx,4), %rax
    movq 128(%r14), %r11
cap_rehash__aprobe:
    movl (%r11,%rax), %edx
    testl %edx, %edx
    je cap_rehash__aput
    addq $4, %rax
    andq 136(%r14), %rax
    jmp cap_rehash__aprobe
cap_rehash__aput:
    movl %edi, (%r11,%rax)
    subq $1, 152(%r14)
    jmp cap_rehash__next
cap_rehash__lam:
    movl 8(%r15,%rdi,4), %edx
    shlq $32, %rdx
    movl 4(%r15,%rdi,4), %eax
    orq %rax, %rdx
    movabsq $11400714819323198485, %rax
    imulq %rdx, %rax
    movzbl 208(%r14), %ecx
    shrq %cl, %rax
    andq $-4, %rax
    movq 192(%r14), %r11
cap_rehash__lprobe:
    movl (%r11,%rax), %edx
    testl %edx, %edx
    je cap_rehash__lput
    addq $4, %rax
    andq 200(%r14), %rax
    jmp cap_rehash__lprobe
cap_rehash__lput:
    movl %edi, (%r11,%rax)
    subq $1, 216(%r14)
    jmp cap_rehash__next
cap_rehash__pi:
    movl 8(%r15,%rdi,4), %edx
    shlq $32, %rdx
    movl 4(%r15,%rdi,4), %eax
    orq %rax, %rdx
    movabsq $11400714819323198485, %rax
    imulq %rdx, %rax
    movzbl 272(%r14), %ecx
    shrq %cl, %rax
    andq $-4, %rax
    movq 256(%r14), %r11
cap_rehash__pprobe:
    movl (%r11,%rax), %edx
    testl %edx, %edx
    je cap_rehash__pput
    addq $4, %rax
    andq 264(%r14), %rax
    jmp cap_rehash__pprobe
cap_rehash__pput:
    movl %edi, (%r11,%rax)
    subq $1, 280(%r14)
cap_rehash__next:
    addq %rsi, %rdi
cap_rehash__test:
    cmpq %r8, %rdi
    jb cap_rehash__node
    addq $8, %rsp
    retq
.size cap_rehash, .-cap_rehash
