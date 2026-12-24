# @function cap_zero_words cap_zero_side
.text
.globl cap_zero_words
.type cap_zero_words, @function
cap_zero_words:
    xorl %ecx, %ecx
    xorl %eax, %eax
cap_zero_words__loop:
    movq %rcx, (%rdi,%rax)
    movq %rcx, 8(%rdi,%rax)
    movq %rcx, 16(%rdi,%rax)
    movq %rcx, 24(%rdi,%rax)
    movq %rcx, 32(%rdi,%rax)
    movq %rcx, 40(%rdi,%rax)
    movq %rcx, 48(%rdi,%rax)
    movq %rcx, 56(%rdi,%rax)
    addq $64, %rax
    cmpq %rsi, %rax
    jne cap_zero_words__loop
    retq
.size cap_zero_words, .-cap_zero_words
.globl cap_zero_side
.type cap_zero_side, @function
cap_zero_side:
    subq $8, %rsp
    movq 880(%r14), %rdi
    movq 560(%r14), %rsi
    shrq $3, %rsi
    addq $1, %rsi
    shlq $3, %rsi
    callq cap_zero_seen
    movq 888(%r14), %rdi
    movq 2152(%r14), %rsi
    shlq $5, %rsi
    callq cap_zero_seen
    movq 896(%r14), %rdi
    movq 592(%r14), %rsi
    shrq $5, %rsi
    addq $1, %rsi
    shlq $5, %rsi
    callq cap_zero_seen
    movq 904(%r14), %rdi
    movq 608(%r14), %rsi
    shrq $4, %rsi
    addq $1, %rsi
    shlq $4, %rsi
    callq cap_zero_rules
    movq 912(%r14), %rdi
    movq 624(%r14), %rsi
    shrq $4, %rsi
    addq $1, %rsi
    shlq $4, %rsi
    callq cap_zero_seen
    movq 920(%r14), %rdi
    movq 640(%r14), %rsi
    shrq $4, %rsi
    addq $1, %rsi
    shlq $4, %rsi
    callq cap_zero_seen
    movq 1480(%r14), %rdi
    movq 656(%r14), %rsi
    shrq $5, %rsi
    addq $1, %rsi
    shlq $5, %rsi
    callq cap_zero_seen
    movq 1488(%r14), %rdi
    movl $67108864, %esi
    callq cap_zero_seen
    movq 3632(%r14), %rdi
    movl $33554432, %esi
    callq cap_zero_seen
    movq 1496(%r14), %rdi
    movq 1504(%r14), %rsi
    addq $8, %rsi
    callq cap_zero_seen
    movq 1536(%r14), %rdi
    movq 1544(%r14), %rsi
    addq $8, %rsi
    callq cap_zero_seen
    leaq 276824064(%r14), %rdi
    movq $0, 256(%rdi)
    movq $0, 58265664(%r14)
    movq $0, 58265672(%r14)
    leaq 281018368(%r14), %rdi
    movl $16777216, %esi
    callq cap_zero_seen
    leaq 276824064(%r14), %rdi
    movq $0, 768(%rdi)
    leaq 297795584(%r14), %rdi
    movl $4194304, %esi
    callq cap_zero_seen
    leaq 37748736(%r14), %rdi
    movl $16777216, %esi
    callq cap_zero_seen
    leaq 520093696(%r14), %rdi
    movl $16777216, %esi
    callq cap_zero_seen
    leaq 2490368(%r14), %rdi
    movl $151552, %esi
    callq cap_zero_seen
    leaq 2850816(%r14), %rdi
    movl $262144, %esi
    callq cap_zero_seen
    movq 1576(%r14), %rdi
    movl $16777216, %esi
    callq cap_zero_seen
    leaq 56623104(%r14), %rdi
    movl $1081344, %esi
    callq cap_zero_seen
    movq 3688(%r14), %rdi
    movl $33554432, %esi
    callq cap_zero_seen
    movq $0, 1560(%r14)
    movq $1, 552(%r14)
    movq $0, 576(%r14)
    movq $0, 1520(%r14)
    movq $0, 1584(%r14)
    addl $1, 532(%r14)
    jb cap_zero_side__wrap
cap_zero_side__pins:
    movq $0, 3672(%r14)
    movq $0, 848(%r14)
    movq $0, 856(%r14)
    movq 2048(%r14), %rax
    movq %rax, 72(%r14)
    movq 2192(%r14), %rax
    movq %rax, 80(%r14)
    movq %rax, 88(%r14)
    subq $3, 88(%r14)
    addq $1, 2096(%r14)
    addq $8, %rsp
    retq
cap_zero_side__wrap:
    callq walk_wrap
    jmp cap_zero_side__pins
.size cap_zero_side, .-cap_zero_side
