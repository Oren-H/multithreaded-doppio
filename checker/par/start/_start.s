# _start.s: the start code of doppio-par. The kernel enters the process here.
#
# This program is verified in Lean (par/DoppioParTheorem/Headline.lean), as the file with the SHA-256 that stands there.
# README.md in this folder's parent says what that means, and what it takes for granted.
#
# It reads the command line (doppio-par FILE [--work-gib N] [--jobs N]), opens FILE and reads it to its end into fresh
# memory, maps a fresh work region, calls cl_parse and gives the input's memory back, all as checker/start/_start.s.
# Then it forks one child for each of several ranges of the declarations. A child calls rg_cl_fold for its range and
# leaves with the answer as its exit status. The parent waits for the children in the order of the ranges, prints
# "verdict <n>" and exits with <n>: 0 ACCEPT, 1 REJECT, 2 DECLINE, 3 NO_CLAIM. A failure of its own prints a line and
# the usage on the standard error and exits with 125. With one job, or few expressions, there is no child: the program
# then calls cl_fold for the whole list itself, as doppio does.
#
# What a 0 of a run with children rests on:
#   1. The ranges leave nothing out. They are made from the last to the first. HI of the last is 2^64-1. After each
#      fork HI becomes the LO that was just given away. The loop ends only after range 0, whose LO is 0. How LO is
#      chosen in between does not matter (_start__cut to _start__fork: it only reads the work region, whatever
#      is in it, and changes no memory).
#   2. Every range got a yes. The parent reaches the answer 0 only after wait4 returned, for every range, the pid that
#      clone gave for it, with the whole 32-bit status 0: the child ended by itself with the exit status 0.
#   3. All children check the same declarations: the file is read and parsed once, before the first fork.
#
# Every instruction here is in Kraken's syntax and on the list of allowed instructions. The nine system calls are the
# routines of os.s, which this file calls with the kernel's own argument registers (rdi, rsi, rdx, r10, r8, r9). A
# system call changes rax, rcx and r11 only.
#
# At the entry the kernel leaves rsp 16-byte aligned, argc at 0(%rsp), argv[i] at 8(%rsp,i,8). The code does not
# move rsp: each call uses the 8 bytes below it, and nothing else is stored on the stack.
# The answer's line is found with two `leaq 0(%rsi,%rax,8), %rsi` (the lines are 16 bytes apart). An address is
# rounded down to a multiple of 2 MiB by taking away its low 21 bits: `andq $2097151` of a copy, then `subq`.
# Registers up to cl_parse: r14 argc, then the file descriptor; rbp the argument index, then the number of bytes read;
# rbx the name of FILE, then the input's address; r12 the number of GiB, then the work region's address; r13 the
# length of the work region and of the input's memory; r15 the number of jobs.
# Registers while forking: r15 the number of the range that is being made, r14 its LO, r8 its HI, r9 the expression
# number at which it should start, r10 the number of ranges; rbx, rbp, r12, r13 as before.
# Registers while waiting: r15 the number of the range, r12 the number of ranges, r14 the pid.
# The input's memory is free after cl_parse and is used again: the status that wait4 writes is at 0(%rbx), the answer
# of the clone for range i at 8(%rbx,i,8). It is fresh memory of this process, never shared with a child.

.text
.globl _start
.type _start, @function
_start:
    movq 0(%rsp), %r14
    xorl %ebx, %ebx
    movl $21, %r12d
    movl $4, %r15d
    movl $1, %ebp
_start__arg:
    cmpq %r14, %rbp
    jae _start__parsed
    movq 8(%rsp,%rbp,8), %rsi
    cmpb $45, 0(%rsi)
    jne _start__file
    cmpb $45, 1(%rsi)
    jne _start__unknown
    cmpb $106, 2(%rsi)
    je _start__jobs
    cmpb $119, 2(%rsi)
    jne _start__unknown
    cmpb $111, 3(%rsi)
    jne _start__unknown
    cmpb $114, 4(%rsi)
    jne _start__unknown
    cmpb $107, 5(%rsi)
    jne _start__unknown
    cmpb $45, 6(%rsi)
    jne _start__unknown
    cmpb $103, 7(%rsi)
    jne _start__unknown
    cmpb $105, 8(%rsi)
    jne _start__unknown
    cmpb $98, 9(%rsi)
    jne _start__unknown
    cmpb $0, 10(%rsi)
    jne _start__unknown
    xorl %edx, %edx
    jmp _start__value
_start__jobs:
    cmpb $111, 3(%rsi)
    jne _start__unknown
    cmpb $98, 4(%rsi)
    jne _start__unknown
    cmpb $115, 5(%rsi)
    jne _start__unknown
    cmpb $0, 6(%rsi)
    jne _start__unknown
    movl $1, %edx
_start__value:
    incq %rbp
    cmpq %r14, %rbp
    jae _start__unknown
    movq 8(%rsp,%rbp,8), %rsi
    xorl %ecx, %ecx
_start__digit:
    movzbl 0(%rsi), %eax
    testl %eax, %eax
    je _start__number
    subl $48, %eax
    cmpl $9, %eax
    ja _start__bad_number
    cmpq $65536, %rcx
    ja _start__bad_number
    imulq $10, %rcx, %rcx
    addq %rax, %rcx
    incq %rsi
    jmp _start__digit
_start__number:
    testq %rcx, %rcx
    je _start__bad_number
    testl %edx, %edx
    jne _start__set_jobs
    cmpq $65536, %rcx
    ja _start__bad_number
    movq %rcx, %r12
    jmp _start__next
_start__set_jobs:
    cmpq $16, %rcx
    ja _start__bad_number
    movq %rcx, %r15
    jmp _start__next
_start__file:
    testq %rbx, %rbx
    jne _start__unknown
    movq %rsi, %rbx
_start__next:
    incq %rbp
    jmp _start__arg
_start__parsed:
    testq %rbx, %rbx
    je _start__no_file
    movq $-100, %rdi
    movq %rbx, %rsi
    xorl %edx, %edx
    callq os_openat
    testq %rax, %rax
    js _start__no_open
    movq %rax, %r14
    movq %r12, %r13
    shlq $30, %r13
    xorl %edi, %edi
    movq %r13, %rsi
    movl $3, %edx
    movl $16418, %r10d
    movq $-1, %r8
    xorl %r9d, %r9d
    callq os_mmap
    cmpq $-4096, %rax
    ja _start__no_map
    movq %rax, %rbx
    movq %rbx, %rdi
    movq %r13, %rsi
    movl $14, %edx
    callq os_madvise
    xorl %ebp, %ebp
_start__read:
    movq %r14, %rdi
    movq %rbx, %rsi
    addq %rbp, %rsi
    movq %r13, %rdx
    subq %rbp, %rdx
    callq os_read
    testq %rax, %rax
    js _start__no_read
    je _start__read_all
    addq %rax, %rbp
    cmpq %r13, %rbp
    jb _start__read
_start__too_large:
    leaq _start__why_too_large(%rip), %r14
    movl $58, %r15d
    jmp _start__die
_start__read_all:
    xorl %edi, %edi
    movq %r13, %rsi
    addq $2097152, %rsi
    movl $3, %edx
    movl $16418, %r10d
    movq $-1, %r8
    xorl %r9d, %r9d
    callq os_mmap
    cmpq $-4096, %rax
    ja _start__no_map
    movq %rax, %r12
    addq $2097151, %r12
    movq %r12, %rdi
    andq $2097151, %rdi
    subq %rdi, %r12
    movq %r12, %rdi
    movq %r13, %rsi
    movl $14, %edx
    callq os_madvise
    movq %rbx, %rdi
    movq %rbp, %rsi
    xorl %edx, %edx
    xorl %ecx, %ecx
    movq %r12, %r8
    movq %r13, %r9
    callq cl_parse
    testq %rax, %rax
    je _start__parse_accept
    cmpq $4, %rax
    jne _start__answer
    movq %rbx, %rdi
    movq %r13, %rsi
    movl $4, %edx
    callq os_madvise
    testq %rax, %rax
    js _start__no_give_back
# How many ranges: as many as jobs, but one for at least 2^17 words of expressions each (72(%r12) is the number of
# words that the parsed expressions take; a cut point in it is an expression number).
    movq 72(%r12), %r9
    movq %r9, %rax
    shrq $17, %rax
    cmpq %rax, %r15
    cmovaq %rax, %r15
    cmpq $1, %r15
    ja _start__split
# One range, no child: the whole list, from 0 to 2^64-1.
    movq %rbx, %rdi
    movq %rbp, %rsi
    xorl %edx, %edx
    movq $-1, %rcx
    movq %r12, %r8
    movq %r13, %r9
    callq cl_fold
_start__answer:
    cmpq $3, %rax
    ja _start__bad_code
    movq %rax, %r14
    leaq _start__verdict(%rip), %rsi
    leaq 0(%rsi,%rax,8), %rsi
    leaq 0(%rsi,%rax,8), %rsi
    movl $1, %edi
    movl $10, %edx
    callq os_write
    movq %r14, %rdi
    callq os_exit
_start__split:
    movq %r15, %r10
    movq $-1, %r8
_start__range:
    subq $1, %r15
    je _start__first
# Where range r15 starts, SPEED ONLY. A child spends about a tenth of the time on a declaration before its range, so a
# later range has to be shorter. With r15 ranges before it, this one starts at 21*r15 / (20*(r15+1)) of the rest.
_start__cut:
    imulq $21, %r9, %rax
    imulq %r15, %rax
    leaq 1(%r15), %rcx
    imulq $20, %rcx, %rcx
    xorl %edx, %edx
    divq %rcx
    movq %rax, %r9
    leaq -32(%r13), %rsi
# Take the first declaration whose proof or body has a number above r9: the list is at 1192(%r12), 4 bytes each, the
# number of a record, and 1200(%r12) is its length; the records are at 1080(%r12), 32 bytes each: the kind in byte 0
# (2 definition, 3 theorem, 4 opaque), the expression in bytes 20 to 23. The numbers grow along the list, except that
# an expression that occurs again keeps its first number. Each address is first checked to be in the work region.
    movq $-1, %r14
_start__look:
    incq %r14
    cmpq 1200(%r12), %r14
    jae _start__fork
    movq 1192(%r12), %rax
    leaq 0(%rax,%r14,4), %rax
    subq %r12, %rax
    cmpq %rsi, %rax
    ja _start__fork
    movl 0(%r12,%rax), %eax
    shlq $5, %rax
    addq 1080(%r12), %rax
    subq %r12, %rax
    cmpq %rsi, %rax
    ja _start__fork
    movzbl 0(%r12,%rax), %ecx
    subl $2, %ecx
    cmpl $2, %ecx
    ja _start__look
    movl 20(%r12,%rax), %eax
    cmpq %r9, %rax
    jbe _start__look
    jmp _start__fork
_start__first:
    xorl %r14d, %r14d
# One child for the range from r14 to r8; the next range ends where this one starts.
_start__fork:
    xorl %edi, %edi
    xorl %esi, %esi
    callq os_clone
    testq %rax, %rax
    je _start__child
    movq %rax, 8(%rbx,%r15,8)
    movq %r14, %r8
    testq %r15, %r15
    jne _start__range
# All children are started, or were tried: r15 is 0. Wait for them, range 0 first. The first that is not 0 decides.
    movq %r10, %r12
_start__wait:
    movq 8(%rbx,%r15,8), %r14
    testq %r14, %r14
    js _start__no_fork
    movl $-1, 0(%rbx)
    movq %r14, %rdi
    movq %rbx, %rsi
    movl $1073741824, %edx
    xorl %r10d, %r10d
    callq os_wait4
    cmpq %r14, %rax
    jne _start__no_wait
    movl 0(%rbx), %eax
    testl %eax, %eax
    jne _start__not_yes
    incq %r15
    cmpq %r12, %r15
    jb _start__wait
    jmp _start__answer
# Not 0. The low byte is 0 when the child ended by itself; its exit status is then in the next byte.
_start__not_yes:
    testb %al, %al
    jne _start__no_status
    shrl $8, %eax
    cmpl $3, %eax
    ja _start__no_status
    jmp _start__answer
# In the child. Linux is to kill it when the parent ends (1 = PR_SET_PDEATHSIG, 9 = SIGKILL).
_start__child:
    movl $1, %edi
    movl $9, %esi
    callq os_prctl
    movq %rbx, %rdi
    movq %rbp, %rsi
    movq %r14, %rdx
    movq %r8, %rcx
    movq %r12, %r8
    movq %r13, %r9
    callq rg_cl_fold
    cmpq $3, %rax
    ja _start__bad_code
    movq %rax, %rdi
    callq os_exit
_start__no_map:
    leaq _start__why_no_map(%rip), %r14
    movl $58, %r15d
    jmp _start__die
_start__bad_number:
    leaq _start__why_bad_number(%rip), %r14
    movl $76, %r15d
    jmp _start__die
_start__unknown:
    leaq _start__why_unknown(%rip), %r14
    movl $16, %r15d
    jmp _start__die
_start__no_file:
    leaq _start__why_no_file(%rip), %r14
    movl $13, %r15d
    jmp _start__die
_start__no_open:
    leaq _start__why_no_open(%rip), %r14
    movl $26, %r15d
    jmp _start__die
_start__no_read:
    leaq _start__why_no_read(%rip), %r14
    movl $26, %r15d
    jmp _start__die
_start__parse_accept:
    leaq _start__why_parse_accept(%rip), %r14
    movl $55, %r15d
    jmp _start__die
_start__no_give_back:
    leaq _start__why_no_give_back(%rip), %r14
    movl $34, %r15d
    jmp _start__die
_start__bad_code:
    leaq _start__why_bad_code(%rip), %r14
    movl $60, %r15d
    jmp _start__die
_start__no_fork:
    leaq _start__why_no_fork(%rip), %r14
    movl $51, %r15d
    jmp _start__die
_start__no_wait:
    leaq _start__why_no_wait(%rip), %r14
    movl $31, %r15d
    jmp _start__die
_start__no_status:
    leaq _start__why_no_status(%rip), %r14
    movl $72, %r15d
    jmp _start__die
_start__die:
    movl $2, %edi
    leaq _start__doppio(%rip), %rsi
    movl $12, %edx
    callq os_write
    movl $2, %edi
    movq %r14, %rsi
    movq %r15, %rdx
    callq os_write
    movl $2, %edi
    leaq _start__usage(%rip), %rsi
    movl $50, %edx
    callq os_write
    movl $125, %edi
    callq os_exit
.size _start, .-_start

# The texts of the lines the start code prints, one byte per line.
.section .rodata
# "doppio-par: "
_start__doppio:
    .byte 100
    .byte 111
    .byte 112
    .byte 112
    .byte 105
    .byte 111
    .byte 45
    .byte 112
    .byte 97
    .byte 114
    .byte 58
    .byte 32
# "cannot map memory (the input, or a work region this large)"
_start__why_no_map:
    .byte 99
    .byte 97
    .byte 110
    .byte 110
    .byte 111
    .byte 116
    .byte 32
    .byte 109
    .byte 97
    .byte 112
    .byte 32
    .byte 109
    .byte 101
    .byte 109
    .byte 111
    .byte 114
    .byte 121
    .byte 32
    .byte 40
    .byte 116
    .byte 104
    .byte 101
    .byte 32
    .byte 105
    .byte 110
    .byte 112
    .byte 117
    .byte 116
    .byte 44
    .byte 32
    .byte 111
    .byte 114
    .byte 32
    .byte 97
    .byte 32
    .byte 119
    .byte 111
    .byte 114
    .byte 107
    .byte 32
    .byte 114
    .byte 101
    .byte 103
    .byte 105
    .byte 111
    .byte 110
    .byte 32
    .byte 116
    .byte 104
    .byte 105
    .byte 115
    .byte 32
    .byte 108
    .byte 97
    .byte 114
    .byte 103
    .byte 101
    .byte 41
# "--work-gib takes a number of GiB, 1 to 65536; --jobs takes a number, 1 to 16"
_start__why_bad_number:
    .byte 45
    .byte 45
    .byte 119
    .byte 111
    .byte 114
    .byte 107
    .byte 45
    .byte 103
    .byte 105
    .byte 98
    .byte 32
    .byte 116
    .byte 97
    .byte 107
    .byte 101
    .byte 115
    .byte 32
    .byte 97
    .byte 32
    .byte 110
    .byte 117
    .byte 109
    .byte 98
    .byte 101
    .byte 114
    .byte 32
    .byte 111
    .byte 102
    .byte 32
    .byte 71
    .byte 105
    .byte 66
    .byte 44
    .byte 32
    .byte 49
    .byte 32
    .byte 116
    .byte 111
    .byte 32
    .byte 54
    .byte 53
    .byte 53
    .byte 51
    .byte 54
    .byte 59
    .byte 32
    .byte 45
    .byte 45
    .byte 106
    .byte 111
    .byte 98
    .byte 115
    .byte 32
    .byte 116
    .byte 97
    .byte 107
    .byte 101
    .byte 115
    .byte 32
    .byte 97
    .byte 32
    .byte 110
    .byte 117
    .byte 109
    .byte 98
    .byte 101
    .byte 114
    .byte 44
    .byte 32
    .byte 49
    .byte 32
    .byte 116
    .byte 111
    .byte 32
    .byte 49
    .byte 54
# "unknown argument"
_start__why_unknown:
    .byte 117
    .byte 110
    .byte 107
    .byte 110
    .byte 111
    .byte 119
    .byte 110
    .byte 32
    .byte 97
    .byte 114
    .byte 103
    .byte 117
    .byte 109
    .byte 101
    .byte 110
    .byte 116
# "no input file"
_start__why_no_file:
    .byte 110
    .byte 111
    .byte 32
    .byte 105
    .byte 110
    .byte 112
    .byte 117
    .byte 116
    .byte 32
    .byte 102
    .byte 105
    .byte 108
    .byte 101
# "cannot open the input file"
_start__why_no_open:
    .byte 99
    .byte 97
    .byte 110
    .byte 110
    .byte 111
    .byte 116
    .byte 32
    .byte 111
    .byte 112
    .byte 101
    .byte 110
    .byte 32
    .byte 116
    .byte 104
    .byte 101
    .byte 32
    .byte 105
    .byte 110
    .byte 112
    .byte 117
    .byte 116
    .byte 32
    .byte 102
    .byte 105
    .byte 108
    .byte 101
# "cannot read the input file"
_start__why_no_read:
    .byte 99
    .byte 97
    .byte 110
    .byte 110
    .byte 111
    .byte 116
    .byte 32
    .byte 114
    .byte 101
    .byte 97
    .byte 100
    .byte 32
    .byte 116
    .byte 104
    .byte 101
    .byte 32
    .byte 105
    .byte 110
    .byte 112
    .byte 117
    .byte 116
    .byte 32
    .byte 102
    .byte 105
    .byte 108
    .byte 101
# "the input is not smaller than the work region (--work-gib)"
_start__why_too_large:
    .byte 116
    .byte 104
    .byte 101
    .byte 32
    .byte 105
    .byte 110
    .byte 112
    .byte 117
    .byte 116
    .byte 32
    .byte 105
    .byte 115
    .byte 32
    .byte 110
    .byte 111
    .byte 116
    .byte 32
    .byte 115
    .byte 109
    .byte 97
    .byte 108
    .byte 108
    .byte 101
    .byte 114
    .byte 32
    .byte 116
    .byte 104
    .byte 97
    .byte 110
    .byte 32
    .byte 116
    .byte 104
    .byte 101
    .byte 32
    .byte 119
    .byte 111
    .byte 114
    .byte 107
    .byte 32
    .byte 114
    .byte 101
    .byte 103
    .byte 105
    .byte 111
    .byte 110
    .byte 32
    .byte 40
    .byte 45
    .byte 45
    .byte 119
    .byte 111
    .byte 114
    .byte 107
    .byte 45
    .byte 103
    .byte 105
    .byte 98
    .byte 41
# "cl_parse answered ACCEPT, which only cl_fold may answer"
_start__why_parse_accept:
    .byte 99
    .byte 108
    .byte 95
    .byte 112
    .byte 97
    .byte 114
    .byte 115
    .byte 101
    .byte 32
    .byte 97
    .byte 110
    .byte 115
    .byte 119
    .byte 101
    .byte 114
    .byte 101
    .byte 100
    .byte 32
    .byte 65
    .byte 67
    .byte 67
    .byte 69
    .byte 80
    .byte 84
    .byte 44
    .byte 32
    .byte 119
    .byte 104
    .byte 105
    .byte 99
    .byte 104
    .byte 32
    .byte 111
    .byte 110
    .byte 108
    .byte 121
    .byte 32
    .byte 99
    .byte 108
    .byte 95
    .byte 102
    .byte 111
    .byte 108
    .byte 100
    .byte 32
    .byte 109
    .byte 97
    .byte 121
    .byte 32
    .byte 97
    .byte 110
    .byte 115
    .byte 119
    .byte 101
    .byte 114
# "cannot give the input's pages back"
_start__why_no_give_back:
    .byte 99
    .byte 97
    .byte 110
    .byte 110
    .byte 111
    .byte 116
    .byte 32
    .byte 103
    .byte 105
    .byte 118
    .byte 101
    .byte 32
    .byte 116
    .byte 104
    .byte 101
    .byte 32
    .byte 105
    .byte 110
    .byte 112
    .byte 117
    .byte 116
    .byte 39
    .byte 115
    .byte 32
    .byte 112
    .byte 97
    .byte 103
    .byte 101
    .byte 115
    .byte 32
    .byte 98
    .byte 97
    .byte 99
    .byte 107
# "the checker returned a code that is none of its four answers"
_start__why_bad_code:
    .byte 116
    .byte 104
    .byte 101
    .byte 32
    .byte 99
    .byte 104
    .byte 101
    .byte 99
    .byte 107
    .byte 101
    .byte 114
    .byte 32
    .byte 114
    .byte 101
    .byte 116
    .byte 117
    .byte 114
    .byte 110
    .byte 101
    .byte 100
    .byte 32
    .byte 97
    .byte 32
    .byte 99
    .byte 111
    .byte 100
    .byte 101
    .byte 32
    .byte 116
    .byte 104
    .byte 97
    .byte 116
    .byte 32
    .byte 105
    .byte 115
    .byte 32
    .byte 110
    .byte 111
    .byte 110
    .byte 101
    .byte 32
    .byte 111
    .byte 102
    .byte 32
    .byte 105
    .byte 116
    .byte 115
    .byte 32
    .byte 102
    .byte 111
    .byte 117
    .byte 114
    .byte 32
    .byte 97
    .byte 110
    .byte 115
    .byte 119
    .byte 101
    .byte 114
    .byte 115
# "cannot start a child process for a part of the file"
_start__why_no_fork:
    .byte 99
    .byte 97
    .byte 110
    .byte 110
    .byte 111
    .byte 116
    .byte 32
    .byte 115
    .byte 116
    .byte 97
    .byte 114
    .byte 116
    .byte 32
    .byte 97
    .byte 32
    .byte 99
    .byte 104
    .byte 105
    .byte 108
    .byte 100
    .byte 32
    .byte 112
    .byte 114
    .byte 111
    .byte 99
    .byte 101
    .byte 115
    .byte 115
    .byte 32
    .byte 102
    .byte 111
    .byte 114
    .byte 32
    .byte 97
    .byte 32
    .byte 112
    .byte 97
    .byte 114
    .byte 116
    .byte 32
    .byte 111
    .byte 102
    .byte 32
    .byte 116
    .byte 104
    .byte 101
    .byte 32
    .byte 102
    .byte 105
    .byte 108
    .byte 101
# "cannot wait for a child process"
_start__why_no_wait:
    .byte 99
    .byte 97
    .byte 110
    .byte 110
    .byte 111
    .byte 116
    .byte 32
    .byte 119
    .byte 97
    .byte 105
    .byte 116
    .byte 32
    .byte 102
    .byte 111
    .byte 114
    .byte 32
    .byte 97
    .byte 32
    .byte 99
    .byte 104
    .byte 105
    .byte 108
    .byte 100
    .byte 32
    .byte 112
    .byte 114
    .byte 111
    .byte 99
    .byte 101
    .byte 115
    .byte 115
# "a child process ended without an answer: it failed, or a signal ended it"
_start__why_no_status:
    .byte 97
    .byte 32
    .byte 99
    .byte 104
    .byte 105
    .byte 108
    .byte 100
    .byte 32
    .byte 112
    .byte 114
    .byte 111
    .byte 99
    .byte 101
    .byte 115
    .byte 115
    .byte 32
    .byte 101
    .byte 110
    .byte 100
    .byte 101
    .byte 100
    .byte 32
    .byte 119
    .byte 105
    .byte 116
    .byte 104
    .byte 111
    .byte 117
    .byte 116
    .byte 32
    .byte 97
    .byte 110
    .byte 32
    .byte 97
    .byte 110
    .byte 115
    .byte 119
    .byte 101
    .byte 114
    .byte 58
    .byte 32
    .byte 105
    .byte 116
    .byte 32
    .byte 102
    .byte 97
    .byte 105
    .byte 108
    .byte 101
    .byte 100
    .byte 44
    .byte 32
    .byte 111
    .byte 114
    .byte 32
    .byte 97
    .byte 32
    .byte 115
    .byte 105
    .byte 103
    .byte 110
    .byte 97
    .byte 108
    .byte 32
    .byte 101
    .byte 110
    .byte 100
    .byte 101
    .byte 100
    .byte 32
    .byte 105
    .byte 116
# "\nusage: doppio-par FILE [--work-gib N] [--jobs N]\n"
_start__usage:
    .byte 10
    .byte 117
    .byte 115
    .byte 97
    .byte 103
    .byte 101
    .byte 58
    .byte 32
    .byte 100
    .byte 111
    .byte 112
    .byte 112
    .byte 105
    .byte 111
    .byte 45
    .byte 112
    .byte 97
    .byte 114
    .byte 32
    .byte 70
    .byte 73
    .byte 76
    .byte 69
    .byte 32
    .byte 91
    .byte 45
    .byte 45
    .byte 119
    .byte 111
    .byte 114
    .byte 107
    .byte 45
    .byte 103
    .byte 105
    .byte 98
    .byte 32
    .byte 78
    .byte 93
    .byte 32
    .byte 91
    .byte 45
    .byte 45
    .byte 106
    .byte 111
    .byte 98
    .byte 115
    .byte 32
    .byte 78
    .byte 93
    .byte 10
# The four answer lines, 16 bytes each: the start code prints the first 10 bytes of the line of the answer.
_start__verdict:
# "verdict 0\n" and 6 zero bytes
    .byte 118
    .byte 101
    .byte 114
    .byte 100
    .byte 105
    .byte 99
    .byte 116
    .byte 32
    .byte 48
    .byte 10
    .byte 0
    .byte 0
    .byte 0
    .byte 0
    .byte 0
    .byte 0
# "verdict 1\n" and 6 zero bytes
    .byte 118
    .byte 101
    .byte 114
    .byte 100
    .byte 105
    .byte 99
    .byte 116
    .byte 32
    .byte 49
    .byte 10
    .byte 0
    .byte 0
    .byte 0
    .byte 0
    .byte 0
    .byte 0
# "verdict 2\n" and 6 zero bytes
    .byte 118
    .byte 101
    .byte 114
    .byte 100
    .byte 105
    .byte 99
    .byte 116
    .byte 32
    .byte 50
    .byte 10
    .byte 0
    .byte 0
    .byte 0
    .byte 0
    .byte 0
    .byte 0
# "verdict 3\n" and 6 zero bytes
    .byte 118
    .byte 101
    .byte 114
    .byte 100
    .byte 105
    .byte 99
    .byte 116
    .byte 32
    .byte 51
    .byte 10
    .byte 0
    .byte 0
    .byte 0
    .byte 0
    .byte 0
    .byte 0
