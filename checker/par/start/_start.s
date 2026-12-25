# _start.s: the start code of the binary. The kernel enters the process here.
#
# It reads the command line (doppio-worker FILE [--work-gib N] [--range LO HI]), opens FILE and reads it to its end
# into fresh memory, maps
# a fresh work region, calls cl_parse, gives the input's memory back, calls cl_fold with the same arguments, prints
# "verdict <n>" (or "partial <n>", see below) and exits with <n>: 0 ACCEPT, 1 REJECT, 2 DECLINE, 3 NO_CLAIM. A
# failure of its own prints a line
# and the usage on the standard error and exits with 125.
#
# The input is what `read` gave, call after call, until it answered 0. No size is asked for: a pipe or a file of
# /proc reports the size 0. The memory for the input is as large as the work region (N GiB, of which a run uses
# what the input fills). An input that fills it is refused with 125: no part of an input is ever checked as if it
# were the whole. `read` is therefore never called with the length 0.
#
# Every instruction here is in Kraken's syntax and on the list of allowed instructions; Lean reads this file
# (Doppio/Start/Text.lean) as it reads the checker's. The six system calls are the routines of os.s (os_openat,
# os_read, os_mmap, os_madvise, os_write, os_exit), which this file calls with the kernel's own argument
# registers (rdi, rsi, rdx, r10, r8, r9).
#
# At the entry the kernel leaves rsp 16-byte aligned, argc at 0(%rsp), argv[i] at 8(%rsp,i,8). The code does not
# move rsp: each call uses the 8 bytes below it, and nothing else is stored on the stack.
# The answer's line is found with two `leaq 0(%rsi,%rax,8), %rsi` (the lines are 16 bytes apart). An address is
# rounded down to a multiple of 2 MiB by taking away its low 21 bits: `andq $2097151` of a copy, then `subq`.
# Registers: r14 argc, then the file descriptor, then the answer; rbp the argument index, then the number of bytes
# read; rbx the name of FILE, then the input's address; r12 the number of GiB, then the work region's address;
# r13 the length of the work region and of the input's memory.
#
# What differs from checker/start/_start.s: --range LO HI, two decimal numbers below 2^64. cl_fold gets LO in rdx
# and HI in rcx; without --range they are 0 and 2^64-1. For any other LO or HI the line is "partial <n>": the run
# checked the declarations LO to HI-1 only, and a 0 is no answer about FILE. r15 holds LO from the start to the end.
# HI is in r13 while the command line is read, then in r12 while FILE is read, then in r14.

.text
.globl _start
.type _start, @function
_start:
    movq 0(%rsp), %r14
    xorl %ebx, %ebx
    movl $21, %r12d
    xorl %r15d, %r15d
    movq $-1, %r13
    movl $1, %ebp
_start__arg:
    cmpq %r14, %rbp
    jae _start__parsed
    movq 8(%rsp,%rbp,8), %rsi
    cmpb $45, 0(%rsi)
    jne _start__file
    cmpb $45, 1(%rsi)
    jne _start__unknown
    cmpb $114, 2(%rsi)
    je _start__range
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
    incq %rbp
    cmpq %r14, %rbp
    jae _start__unknown
    movq 8(%rsp,%rbp,8), %rsi
    xorl %r12d, %r12d
_start__digit:
    movzbl 0(%rsi), %eax
    testl %eax, %eax
    je _start__number
    subl $48, %eax
    cmpl $9, %eax
    ja _start__bad_number
    cmpq $65536, %r12
    ja _start__bad_number
    imulq $10, %r12, %r12
    addq %rax, %r12
    incq %rsi
    jmp _start__digit
_start__number:
    testq %r12, %r12
    je _start__bad_number
    cmpq $65536, %r12
    ja _start__bad_number
    jmp _start__next
_start__range:
    cmpb $97, 3(%rsi)
    jne _start__unknown
    cmpb $110, 4(%rsi)
    jne _start__unknown
    cmpb $103, 5(%rsi)
    jne _start__unknown
    cmpb $101, 6(%rsi)
    jne _start__unknown
    cmpb $0, 7(%rsi)
    jne _start__unknown
    movl $2, %ecx
_start__bound:
    movq %r13, %r15
    xorl %r13d, %r13d
    incq %rbp
    cmpq %r14, %rbp
    jae _start__unknown
    movq 8(%rsp,%rbp,8), %rsi
    cmpb $0, 0(%rsi)
    je _start__bad_range
    movabsq $1844674407370955161, %rdx
_start__bound_digit:
    movzbl 0(%rsi), %eax
    testl %eax, %eax
    je _start__bound_end
    subl $48, %eax
    cmpl $9, %eax
    ja _start__bad_range
    cmpq %rdx, %r13
    ja _start__bad_range
    imulq $10, %r13, %r13
    addq %rax, %r13
    jb _start__bad_range
    incq %rsi
    jmp _start__bound_digit
_start__bound_end:
    subl $1, %ecx
    jne _start__bound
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
    movq %r12, %rax
    movq %r13, %r12
    movq %rax, %r13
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
    movq %r12, %r14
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
    movq %rbx, %rdi
    movq %rbp, %rsi
    movq %r15, %rdx
    movq %r14, %rcx
    movq %r12, %r8
    movq %r13, %r9
    callq cl_fold
_start__answer:
    cmpq $3, %rax
    ja _start__bad_code
    leaq _start__partial(%rip), %rsi
    testq %r15, %r15
    jne _start__line
    cmpq $-1, %r14
    jne _start__line
    leaq _start__verdict(%rip), %rsi
_start__line:
    movq %rax, %r14
    leaq 0(%rsi,%rax,8), %rsi
    leaq 0(%rsi,%rax,8), %rsi
    movl $1, %edi
    movl $10, %edx
    callq os_write
    movq %r14, %rdi
    callq os_exit
_start__no_map:
    leaq _start__why_no_map(%rip), %r14
    movl $58, %r15d
    jmp _start__die
_start__bad_number:
    leaq _start__why_bad_number(%rip), %r14
    movl $44, %r15d
    jmp _start__die
_start__bad_range:
    leaq _start__why_bad_range(%rip), %r14
    movl $52, %r15d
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
_start__die:
    movl $2, %edi
    leaq _start__doppio(%rip), %rsi
    movl $8, %edx
    callq os_write
    movl $2, %edi
    movq %r14, %rsi
    movq %r15, %rdx
    callq os_write
    movl $2, %edi
    leaq _start__usage(%rip), %rsi
    movl $58, %edx
    callq os_write
    movl $125, %edi
    callq os_exit
.size _start, .-_start

# The texts of the lines the start code prints, one byte per line.
.section .rodata
# "doppio: "
_start__doppio:
    .byte 100
    .byte 111
    .byte 112
    .byte 112
    .byte 105
    .byte 111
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
# "--work-gib takes a number of GiB, 1 to 65536"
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
# "--range takes two numbers, 0 to 18446744073709551615"
_start__why_bad_range:
    .byte 45
    .byte 45
    .byte 114
    .byte 97
    .byte 110
    .byte 103
    .byte 101
    .byte 32
    .byte 116
    .byte 97
    .byte 107
    .byte 101
    .byte 115
    .byte 32
    .byte 116
    .byte 119
    .byte 111
    .byte 32
    .byte 110
    .byte 117
    .byte 109
    .byte 98
    .byte 101
    .byte 114
    .byte 115
    .byte 44
    .byte 32
    .byte 48
    .byte 32
    .byte 116
    .byte 111
    .byte 32
    .byte 49
    .byte 56
    .byte 52
    .byte 52
    .byte 54
    .byte 55
    .byte 52
    .byte 52
    .byte 48
    .byte 55
    .byte 51
    .byte 55
    .byte 48
    .byte 57
    .byte 53
    .byte 53
    .byte 49
    .byte 54
    .byte 49
    .byte 53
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
# "\nusage: doppio-worker FILE [--work-gib N] [--range LO HI]\n"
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
    .byte 119
    .byte 111
    .byte 114
    .byte 107
    .byte 101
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
    .byte 114
    .byte 97
    .byte 110
    .byte 103
    .byte 101
    .byte 32
    .byte 76
    .byte 79
    .byte 32
    .byte 72
    .byte 73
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
# The same four lines for a run that checked a part of FILE only.
_start__partial:
# "partial 0\n" and 6 zero bytes
    .byte 112
    .byte 97
    .byte 114
    .byte 116
    .byte 105
    .byte 97
    .byte 108
    .byte 32
    .byte 48
    .byte 10
    .byte 0
    .byte 0
    .byte 0
    .byte 0
    .byte 0
    .byte 0
# "partial 1\n" and 6 zero bytes
    .byte 112
    .byte 97
    .byte 114
    .byte 116
    .byte 105
    .byte 97
    .byte 108
    .byte 32
    .byte 49
    .byte 10
    .byte 0
    .byte 0
    .byte 0
    .byte 0
    .byte 0
    .byte 0
# "partial 2\n" and 6 zero bytes
    .byte 112
    .byte 97
    .byte 114
    .byte 116
    .byte 105
    .byte 97
    .byte 108
    .byte 32
    .byte 50
    .byte 10
    .byte 0
    .byte 0
    .byte 0
    .byte 0
    .byte 0
    .byte 0
# "partial 3\n" and 6 zero bytes
    .byte 112
    .byte 97
    .byte 114
    .byte 116
    .byte 105
    .byte 97
    .byte 108
    .byte 32
    .byte 51
    .byte 10
    .byte 0
    .byte 0
    .byte 0
    .byte 0
    .byte 0
    .byte 0
