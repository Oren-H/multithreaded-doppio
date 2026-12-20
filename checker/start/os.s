# os.s: the six system calls of the start code (_start.s), one routine each.
#
# A routine sets the number of its call in eax, executes `syscall` and returns. The caller has put the arguments
# in the kernel's own registers (rdi, rsi, rdx, r10, r8, r9); the kernel leaves its answer in rax and changes rcx
# and r11 besides. `syscall` is not in Kraken's syntax, so these are the only instructions of the binary that no
# Lean file reads; Leap/Start/Os.lean says what each call is taken to do.

.text
.globl os_openat
.type os_openat, @function
os_openat:
    movl $257, %eax
    syscall
    retq
.size os_openat, .-os_openat

.globl os_fstat
.type os_fstat, @function
os_fstat:
    movl $5, %eax
    syscall
    retq
.size os_fstat, .-os_fstat

.globl os_mmap
.type os_mmap, @function
os_mmap:
    movl $9, %eax
    syscall
    retq
.size os_mmap, .-os_mmap

.globl os_madvise
.type os_madvise, @function
os_madvise:
    movl $28, %eax
    syscall
    retq
.size os_madvise, .-os_madvise

.globl os_write
.type os_write, @function
os_write:
    movl $1, %eax
    syscall
    retq
.size os_write, .-os_write

# exit_group does not return.
.globl os_exit
.type os_exit, @function
os_exit:
    movl $231, %eax
    syscall
    jmp os_exit
.size os_exit, .-os_exit
