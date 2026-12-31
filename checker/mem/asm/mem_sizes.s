# @function mem_sizes mem_grow mem_wide mem_log mem_set_type mem_set_core mem_set_x mem_set_pair mem_set_lm mem_full mem_more_type mem_more_core mem_more_x mem_move mem_child mem_feed cl_more
#
# EXPERIMENTAL, not verified. How large the tables of the work region are.
#
# entry_layout gives every table the size that a very large file needs. mem_sizes, called right after it, notes those
# sizes (the release's) and sets smaller ones from the length of the file. Every table stays in the room that the
# release gives it. A table of results that runs full moves to one of twice the size (mem_more_type, mem_more_core,
# mem_more_x). mem_grow, called at the start of a flush, takes the last step to the full size.
# The main table of applications and those of lambdas and pis keep the release's size: a place in the main table follows
# from the numbers of the expressions, so a small file touches a small part of it anyway.
# mem_wide, called when the check starts again after memory ran out, sets the release's sizes.
# Only with the usual layout (2184(%r14) is 1); the layout for 264 GiB and more never flushes and stays as it is.
#
# A size is given as its logarithm, in ecx. The release's logarithms are kept behind the copy of the header
# (57741312(%r14)), in bytes that nothing else uses:
#   57741328 types   57741336 weak head forms   57741344 other results
#   57741352 compared pairs               57741360 lm
# Every setter keeps the ratio of room to slots that entry_layout has, so a table always keeps empty slots.
# All of them change rax, rcx, rdx, rsi, rdi and r8 at most.
.text
.globl mem_sizes
.type mem_sizes, @function
mem_sizes:
    cmpq $0, 2184(%r14)
    je mem_sizes__ret
    bsrq 1544(%r14), %rax
    subq $2, %rax
    movq %rax, 57741328(%r14)
    bsrq 1504(%r14), %rax
    subq $2, %rax
    movq %rax, 57741336(%r14)
    bsrq 560(%r14), %rax
    subq $2, %rax
    movq %rax, 57741344(%r14)
    bsrq 592(%r14), %rax
    subq $4, %rax
    movq %rax, 57741352(%r14)
    bsrq 656(%r14), %rax
    subq $4, %rax
    movq %rax, 57741360(%r14)
# types: length / 64, at least 2^20
    movl $6, %ecx
    movl $20, %edx
    movq 57741328(%r14), %rsi
    callq mem_log
    callq mem_set_type
# weak head forms: length / 256, at least 2^18
    movl $8, %ecx
    movl $18, %edx
    movq 57741336(%r14), %rsi
    callq mem_log
    callq mem_set_core
# other results: length / 256, at least 2^18
    movl $8, %ecx
    movl $18, %edx
    movq 57741344(%r14), %rsi
    callq mem_log
    callq mem_set_x
# pairs: length / 1024, at least 2^16
    movl $10, %ecx
    movl $16, %edx
    movq 57741352(%r14), %rsi
    callq mem_log
    callq mem_set_pair
# lm: length / 1024, at least 2^12
    movl $10, %ecx
    movl $12, %edx
    movq 57741360(%r14), %rsi
    callq mem_log
    callq mem_set_lm
# Where the first try in the table of the other nodes lies: in its first length / 64 slots, at least 2^21 (release:
# length / 32, at least 2^21). The size of this table and of those of lambdas and pis is the release's.
    movq 520(%r14), %rax
    shrq $6, %rax
    movl $2097152, %ecx
    cmpq %rcx, %rax
    cmovbq %rcx, %rax
    bsrq %rax, %rcx
    movl $61, %eax
    subl %ecx, %eax
    movq 336(%r14), %rdi
    cmpq %rdi, %rax
    cmovbq %rdi, %rax
    movq %rax, 3704(%r14)
mem_sizes__ret:
    retq
.size mem_sizes, .-mem_sizes

# ecx := the logarithm of the first power of two above (length of the file) >> ecx, at least edx, then at most rsi.
.globl mem_log
.type mem_log, @function
mem_log:
    movq 520(%r14), %rax
    shrq %cl, %rax
    orq $1, %rax
    bsrq %rax, %rcx
    addq $1, %rcx
    cmpq %rdx, %rcx
    cmovbq %rdx, %rcx
    cmpq %rsi, %rcx
    cmovaq %rsi, %rcx
    retq
.size mem_log, .-mem_log

.globl mem_set_type
.type mem_set_type, @function
mem_set_type:
    movl $1, %edx
    shlq %cl, %rdx
    leaq -1(%rdx), %rsi
    shlq $3, %rsi
    movq %rsi, 1544(%r14)
# n slots lie at slot n of the room; the largest size, all of the room, at its start
    leaq 0(,%rdx,8), %rsi
    xorl %r8d, %r8d
    cmpq $26, %rcx
    cmovaeq %r8, %rsi
    movabsq $9193914368, %r8
    addq %r14, %r8
    addq %r8, %rsi
    movq %rsi, 1536(%r14)
    movq %rdx, %r8
    shrq $2, %r8
    subq %r8, %rdx
    movq %rdx, 1568(%r14)
    retq
.size mem_set_type, .-mem_set_type

.globl mem_set_core
.type mem_set_core, @function
mem_set_core:
    movl $1, %edx
    shlq %cl, %rdx
    leaq -1(%rdx), %rsi
    shlq $3, %rsi
    movq %rsi, 1504(%r14)
# n slots lie at slot n of the room; the largest size, all of the room, at its start
    leaq 0(,%rdx,8), %rsi
    xorl %r8d, %r8d
    cmpq $25, %rcx
    cmovaeq %r8, %rsi
    movabsq $9730785280, %r8
    addq %r14, %r8
    addq %r8, %rsi
    movq %rsi, 1496(%r14)
    movq %rdx, %r8
    shrq $2, %r8
    subq %r8, %rdx
    movq %rdx, 1528(%r14)
    retq
.size mem_set_core, .-mem_set_core

.globl mem_set_x
.type mem_set_x, @function
mem_set_x:
    movl $1, %edx
    shlq %cl, %rdx
    leaq -1(%rdx), %rsi
    shlq $3, %rsi
    movq %rsi, 560(%r14)
# n slots lie at slot n of the room; the largest size, all of the room, at its start
    leaq 0(,%rdx,8), %rsi
    xorl %r8d, %r8d
    cmpq $25, %rcx
    cmovaeq %r8, %rsi
    movabsq $2885681152, %r8
    addq %r14, %r8
    addq %r8, %rsi
    movq %rsi, 880(%r14)
    shrq %rdx
    movq %rdx, 584(%r14)
    retq
.size mem_set_x, .-mem_set_x

.globl mem_set_pair
.type mem_set_pair, @function
mem_set_pair:
    movl $1, %edx
    shlq %cl, %rdx
    subq $1, %rdx
    shlq $5, %rdx
    movq %rdx, 592(%r14)
    retq
.size mem_set_pair, .-mem_set_pair

.globl mem_set_lm
.type mem_set_lm, @function
mem_set_lm:
    movl $1, %edx
    shlq %cl, %rdx
    subq $1, %rdx
    shlq $5, %rdx
    movq %rdx, 656(%r14)
    movl $59, %edx
    subl %ecx, %edx
    movq %rdx, 664(%r14)
    retq
.size mem_set_lm, .-mem_set_lm

# At the start of a flush, before the tables are cleared: a table of results that is nearly full and cannot grow in
# mem_more_* any further gets all of its room. No table gets more than the release's size.
.globl mem_grow
.type mem_grow, @function
mem_grow:
    cmpq $0, 2184(%r14)
    je mem_grow__ret
mem_grow__type:
    movq 1568(%r14), %rax
    movq %rax, %rcx
    shrq $3, %rcx
    subq 1560(%r14), %rax
    cmpq %rcx, %rax
    jae mem_grow__core
    bsrq 1544(%r14), %rcx
    subq $1, %rcx
    cmpq $26, %rcx
    jne mem_grow__core
    cmpq 57741328(%r14), %rcx
    ja mem_grow__core
    callq mem_set_type
mem_grow__core:
    movq 1528(%r14), %rax
    movq %rax, %rcx
    shrq $3, %rcx
    subq 1520(%r14), %rax
    cmpq %rcx, %rax
    jae mem_grow__x
    bsrq 1504(%r14), %rcx
    subq $1, %rcx
    cmpq $25, %rcx
    jne mem_grow__x
    cmpq 57741336(%r14), %rcx
    ja mem_grow__x
    callq mem_set_core
mem_grow__x:
    movq 584(%r14), %rax
    movq %rax, %rcx
    shrq $2, %rcx
    subq 576(%r14), %rax
    cmpq %rcx, %rax
    jae mem_grow__ret
    bsrq 560(%r14), %rcx
    subq $1, %rcx
    cmpq $25, %rcx
    jne mem_grow__ret
    cmpq 57741344(%r14), %rcx
    ja mem_grow__ret
    callq mem_set_x
mem_grow__ret:
    retq
.size mem_grow, .-mem_grow

# Between two declarations: is a table of results nearly full, and too large for mem_more_* to make it larger? Then
# eax := 1, and drv_fold flushes. (Release: fixed numbers of free places, for its one size.)
.globl mem_full
.type mem_full, @function
mem_full:
    cmpq $268435448, 1544(%r14)
    jb mem_full__core
    movq 1568(%r14), %rax
    movq %rax, %rcx
    shrq $3, %rcx
    subq 1560(%r14), %rax
    cmpq %rcx, %rax
    jb mem_full__yes
mem_full__core:
    cmpq $134217720, 1504(%r14)
    jb mem_full__x
    movq 1528(%r14), %rax
    movq %rax, %rcx
    shrq $3, %rcx
    subq 1520(%r14), %rax
    cmpq %rcx, %rax
    jb mem_full__yes
mem_full__x:
    cmpq $134217720, 560(%r14)
    jb mem_full__ret
    movq 584(%r14), %rax
    movq %rax, %rcx
    shrq $2, %rcx
    subq 576(%r14), %rax
    cmpq %rcx, %rax
    jb mem_full__yes
mem_full__ret:
    xorl %eax, %eax
    retq
mem_full__yes:
    movl $1, %eax
    retq
.size mem_full, .-mem_full

# In the middle of a declaration: a table of results is full. The release forgets the new result then; here the table
# moves to one of twice the size, which lies behind it in the same room (n slots at slot n, so the sizes do not
# overlap, and the place of the next size was never written since the tables were last cleared). eax := 1 if it moved
# and 0 if it is as large as it can get this way. Changes rax, rcx and r8 only: no caller holds an address in the table.
.globl mem_more_type
.type mem_more_type, @function
mem_more_type:
    xorl %eax, %eax
    cmpq $0, 2184(%r14)
    je mem_more_type__ret
    bsrq 1544(%r14), %rcx
    subq $1, %rcx
    cmpq $26, %rcx
    jae mem_more_type__ret
    pushq %rdi
    pushq %rsi
    pushq %rdx
    pushq %r9
    pushq %r10
    pushq %r11
    movq 1536(%r14), %r10
    movq 1544(%r14), %r11
    callq mem_set_type
    movq 1536(%r14), %r8
    movq 1544(%r14), %r9
    movl $5120, %esi
    callq mem_move
    popq %r11
    popq %r10
    popq %r9
    popq %rdx
    popq %rsi
    popq %rdi
    movl $1, %eax
mem_more_type__ret:
    retq
.size mem_more_type, .-mem_more_type

.globl mem_more_core
.type mem_more_core, @function
mem_more_core:
    xorl %eax, %eax
    cmpq $0, 2184(%r14)
    je mem_more_core__ret
    bsrq 1504(%r14), %rcx
    subq $1, %rcx
    cmpq $25, %rcx
    jae mem_more_core__ret
    pushq %rdi
    pushq %rsi
    pushq %rdx
    pushq %r9
    pushq %r10
    pushq %r11
    movq 1496(%r14), %r10
    movq 1504(%r14), %r11
    callq mem_set_core
    movq 1496(%r14), %r8
    movq 1504(%r14), %r9
    movl $10240, %esi
    callq mem_move
    popq %r11
    popq %r10
    popq %r9
    popq %rdx
    popq %rsi
    popq %rdi
    movl $1, %eax
mem_more_core__ret:
    retq
.size mem_more_core, .-mem_more_core

.globl mem_more_x
.type mem_more_x, @function
mem_more_x:
    xorl %eax, %eax
    cmpq $0, 2184(%r14)
    je mem_more_x__ret
    bsrq 560(%r14), %rcx
    subq $1, %rcx
    cmpq $25, %rcx
    jae mem_more_x__ret
    pushq %rdi
    pushq %rsi
    pushq %rdx
    pushq %r9
    pushq %r10
    pushq %r11
    movq 880(%r14), %r10
    movq 560(%r14), %r11
    callq mem_set_x
    movq 880(%r14), %r8
    movq 560(%r14), %r9
    movl $15360, %esi
    callq mem_move
    popq %r11
    popq %r10
    popq %r9
    popq %rdx
    popq %rsi
    popq %rdi
    movl $1, %eax
mem_more_x__ret:
    retq
.size mem_more_x, .-mem_more_x

# Copies the entries of the table at r10 (r11: the offset of its last slot) into the empty table at r8 (r9: the same). An
# entry is 8 bytes, the expression in the low half; its first place is esi + 4 * expression, as for the callers.
.globl mem_move
.type mem_move, @function
mem_move:
    movq (%r10,%r11), %rdx
    testq %rdx, %rdx
    je mem_move__next
    movl %edx, %edi
    leaq (%rsi,%rdi,4), %rax
    andq %r9, %rax
mem_move__probe:
    cmpq $0, (%r8,%rax)
    je mem_move__put
    addq $8, %rax
    testb $127, %al
    jne mem_move__probe
    callq kr_far
mem_move__put:
    movq %rdx, (%r8,%rax)
mem_move__next:
    subq $8, %r11
    jae mem_move
    retq
.size mem_move, .-mem_move

# Called in a child of doppio-par-mem before it checks its range, with the tables of results still empty (the work before
# the fork writes nothing into them; if that were wrong for one of them, it keeps its size). A child does a part of
# the work, so they start with half of the slots; those that need more grow. The two tables that forget (pairs, lm) get
# half as well: an entry of theirs in the wrong place is not found, and never wrong.
.globl mem_child
.type mem_child, @function
mem_child:
    cmpq $0, 2184(%r14)
    je mem_child__ret
    bsrq 592(%r14), %rcx
    subq $5, %rcx
    callq mem_set_pair
    bsrq 656(%r14), %rcx
    subq $5, %rcx
    callq mem_set_lm
    cmpq $0, 1560(%r14)
    jne mem_child__core
    bsrq 1544(%r14), %rcx
    subq $3, %rcx
    callq mem_set_type
mem_child__core:
    cmpq $0, 1520(%r14)
    jne mem_child__x
    bsrq 1504(%r14), %rcx
    subq $3, %rcx
    callq mem_set_core
mem_child__x:
    cmpq $0, 576(%r14)
    jne mem_child__ret
    bsrq 560(%r14), %rcx
    subq $3, %rcx
    callq mem_set_x
mem_child__ret:
    retq
.size mem_child, .-mem_child

# The release's sizes, for the second try. Its caller clears all of the release's tables and fills those of the
# expressions again.
.globl mem_wide
.type mem_wide, @function
mem_wide:
    cmpq $0, 2184(%r14)
    je mem_wide__ret
    movq 57741328(%r14), %rcx
    callq mem_set_type
    movq 57741336(%r14), %rcx
    callq mem_set_core
    movq 57741344(%r14), %rcx
    callq mem_set_x
    movq 57741352(%r14), %rcx
    callq mem_set_pair
    movq 57741360(%r14), %rcx
    callq mem_set_lm
mem_wide__ret:
    retq
.size mem_wide, .-mem_wide

# ps_pick for the lines from rdi to rsi, in pieces of at most 64 MiB (a longer line stays in one piece). Behind every piece
# but the last, cl_parse returns to the start code with 5 and rdi, rsi: the address and the length of the part of the
# input that is read and not needed again, in whole blocks of 2 MiB. The start code gives that memory back and calls cl_more,
# which goes on here. So the input and the expressions made from it are not both in memory as a whole.
# fr_parse calls ps_pick for two pieces anyway; a piece ends behind a line feed, and more bytes of the input follow it.
# 57741320(%r14) keeps the stack pointer meanwhile.
.globl mem_feed
.type mem_feed, @function
mem_feed:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq %rdi, %rbx
    movq %rsi, %rbp
    leaq 2097151(%rdi), %r12
    movq %r12, %rax
    andq $2097151, %rax
    subq %rax, %r12
mem_feed__piece:
    movq %rbp, %rax
    subq %rbx, %rax
    cmpq $67108864, %rax
    jbe mem_feed__last
    leaq 67108864(%rbx), %r13
mem_feed__scan:
    cmpb $10, -1(%r13)
    je mem_feed__found
    subq $1, %r13
    cmpq %rbx, %r13
    jne mem_feed__scan
    jmp mem_feed__last
mem_feed__found:
    movq %rbx, %rdi
    movq %r13, %rsi
    callq ps_pick
    movq %r13, %rbx
    leaq -4096(%r13), %rsi
    movq %rsi, %rax
    andq $2097151, %rax
    subq %rax, %rsi
    movq %r12, %rdi
    cmpq %rdi, %rsi
    jbe mem_feed__piece
    movq %rsi, %r12
    subq %rdi, %rsi
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rsp, 57741320(%r14)
    movl $5, %eax
    movq 8(%r14), %rbx
    movq 16(%r14), %rbp
    movq 24(%r14), %r12
    movq 32(%r14), %r13
    movq 48(%r14), %r15
    movq 0(%r14), %rsp
    movq 40(%r14), %r14
    retq
mem_feed__last:
    movq %rbx, %rdi
    movq %rbp, %rsi
    callq ps_pick
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size mem_feed, .-mem_feed

# rdi: the work region, as aligned by the start code. Goes on where cl_parse returned with 5; returns as cl_parse does.
.globl cl_more
.type cl_more, @function
cl_more:
    movq %rsp, 0(%rdi)
    movq %rbx, 8(%rdi)
    movq %rbp, 16(%rdi)
    movq %r12, 24(%rdi)
    movq %r13, 32(%rdi)
    movq %r14, 40(%rdi)
    movq %r15, 48(%rdi)
    movq %rdi, %r14
    movq 2144(%r14), %r15
    movq 57741320(%r14), %rsp
    popq %r12
    popq %rbp
    popq %rbx
    jmp mem_feed__piece
.size cl_more, .-cl_more
