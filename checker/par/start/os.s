# os.s: the nine system calls of the start code of doppio-par (_start.s), one routine each.
#
# The first six are those of checker/start/os.s, unchanged; os_clone, os_wait4 and os_prctl are new.
#
# A routine sets the number of its call in eax, executes `syscall` and returns. The caller has put the arguments
# in the kernel's own registers (rdi, rsi, rdx, r10, r8, r9); the kernel leaves its answer in rax and changes rcx
# and r11 besides. `syscall` is not in Kraken's syntax, so these are the only instructions of the binary that no
# Lean file reads. Doppio/Start/Os.lean says what the first six are taken to do. What the other three are taken to do
# is a draft: par/DoppioParOs/Contract.lean.

.text
.globl os_openat
.type os_openat, @function
os_openat:
    movl $257, %eax
    syscall
    retq
.size os_openat, .-os_openat

.globl os_read
.type os_read, @function
os_read:
    movl $0, %eax
    syscall
    retq
.size os_read, .-os_read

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

# clone(0, 0): a new process that is a copy of this one. The answer is its pid here and 0 there.
# The flags are 0, so nothing is shared, and no signal is sent to the parent when the child ends. For such a child
# Linux keeps the exit status for wait4 even when the process was started with SIGCHLD ignored; for one made by
# fork() it would not. The stack is 0: the child uses its own copy of this one, so both return from here.
# The three other arguments are not looked at when the flags are 0.
.globl os_clone
.type os_clone, @function
os_clone:
    movl $56, %eax
    syscall
    retq
.size os_clone, .-os_clone

# wait4(pid, address of the 4-byte status, 0x40000000, 0): wait until the child ends. The option is __WALL: without it
# wait4 passes over a child that sends no signal at its end.
.globl os_wait4
.type os_wait4, @function
os_wait4:
    movl $61, %eax
    syscall
    retq
.size os_wait4, .-os_wait4

# prctl(1, 9): Linux kills this process when its parent ends.
.globl os_prctl
.type os_prctl, @function
os_prctl:
    movl $157, %eax
    syscall
    retq
.size os_prctl, .-os_prctl
