# os.s: the system calls of the start code on AArch64 Linux, in place of checker/start/os.s. Written by hand.
#
# A caller is translated code: x86-64's rdi rsi rdx r10 r8 r9 are in x7 x6 x2 x10 x8 x9, the stack pointer in x4 with
# the return address on top, and the answer goes to rax, which is x0. The kernel wants the number in x8 and the
# arguments in x0 to x5, and keeps every register but x0. x86-64 leaves rcx, r11 and the flags open after a call.

.macro oscall name, number
.globl \name
.type \name, %function
\name:
    mov x22, x4
    mov x23, x2
    mov x0, x7
    mov x1, x6
    mov x26, x3
    mov x3, x10
    mov x4, x8
    mov x24, x5
    mov x5, x9
    mov x25, x8
    mov x8, #\number
    svc #0
    mov x1, xzr
    mov x2, x23
    mov x3, x26
    mov x4, x22
    mov x5, x24
    mov x8, x25
    ldr x30, [x4], #8
    ret
.size \name, .-\name
.endm

.text
oscall os_openat, 56
oscall os_read, 63
oscall os_mmap, 222
oscall os_madvise, 233
oscall os_write, 64
oscall os_exit, 94

# The kernel enters here. rsp is x4 from now on; sp stays as the kernel set it.
.globl _arm_start
.type _arm_start, %function
_arm_start:
    mov x4, sp
    b _start
.size _arm_start, .-_arm_start
