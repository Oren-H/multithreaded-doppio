// start.S: the harness's process entry, its call trampoline and its signal restorer (x86-64 Linux).
//
// It follows the System V AMD64 ABI (callee-saved rbx, rbp, r12-r15, rsp; the direction flag clear at a call
// and at a return; the control bits of MXCSR and the x87 control word callee-saved) and the Linux x86-64
// process start (rsp points at argc, argv..., 0, envp...).
//
// Part of the harness: outside the theorems; holds no logic of any operation of the checker. It may use any
// instruction (it is not written code; make_binary's allowed list applies to W_*.o only).
//
// u64 hcall(struct hctx *c)   (struct hctx in main.c; byte offsets below)
//   0 fn | 8 arg[6] (rdi rsi rdx rcx r8 r9) | 56 sp_in | 64 kin[6] (rbx rbp r12 r13 r14 r15 before the call)
//   | 112 rax_out | 120 rdx_out | 128 kout[6] | 176 sp_out | 184 rflags_out | 192 mxcsr_out (u32)
//   | 196 fpucw_out (u16) | 200 mxcsr_in (u32) | 204 fpucw_in (u16)
// Sets rbx, rbp, r12-r15 to kin, rax r10 r11 to junk, rsp to sp_in (16-aligned: after the call's push the
// callee sees rsp = 8 mod 16, as the ABI says), clears the alignment-check flag EFLAGS.AC (bit 18) and the
// direction flag, calls fn; on return records rax, rdx, the six kept registers, rsp, rflags, MXCSR and the
// x87 control word, clears AC again, and returns to the harness on the harness's own stack with the
// harness's own kept registers.
// Why AC is cleared: with AC = 1 every unaligned data access faults under Linux, and Kraken has no field
// for it. It is done with pushfq / andq / popfq on the harness's own stack, before rsp becomes what the
// entry sees.
//
// Built with -DH_PLANT_AC (a TEST build only) the trampoline SETS AC instead of leaving it clear: the
// planted control that shows an unaligned load then faults.
        .text
        .globl  hcall
        .type   hcall, @function
        .p2align 4
hcall:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        movq    %rsp, h_saved_rsp(%rip)
        movq    %rdi, h_saved_ctx(%rip)
        pushfq
        andq    $-262145, (%rsp)                // clear AC (bit 18) on the harness's own stack
#ifdef H_PLANT_AC
        orq     $262144, (%rsp)                 // TEST BUILD ONLY: set AC (the planted control)
#endif
        popfq
        stmxcsr 200(%rdi)
        fnstcw  204(%rdi)
        movq    %rdi, %rax
        movq    64(%rax), %rbx
        movq    72(%rax), %rbp
        movq    80(%rax), %r12
        movq    88(%rax), %r13
        movq    96(%rax), %r14
        movq    104(%rax), %r15
        movq    56(%rax), %rsp
        movq    16(%rax), %rsi
        movq    24(%rax), %rdx
        movq    32(%rax), %rcx
        movq    40(%rax), %r8
        movq    48(%rax), %r9
        movq    0(%rax), %r11
        movq    8(%rax), %rdi
        movabsq $0xdead0000000000a0, %rax
        movabsq $0xdead0000000000a1, %r10
        cld
        callq   *%r11
        movq    h_saved_ctx(%rip), %r11
        movq    %rax, 112(%r11)
        movq    %rdx, 120(%r11)
        movq    %rbx, 128(%r11)
        movq    %rbp, 136(%r11)
        movq    %r12, 144(%r11)
        movq    %r13, 152(%r11)
        movq    %r14, 160(%r11)
        movq    %r15, 168(%r11)
        movq    %rsp, 176(%r11)
        movq    h_saved_rsp(%rip), %rsp
        pushfq
        popq    184(%r11)
        pushfq
        andq    $-262145, (%rsp)                // AC clear again for the harness's own code
        popfq
        stmxcsr 192(%r11)
        fnstcw  196(%r11)
        cld
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
        .size   hcall, .-hcall

// The restorer of the harness's signal handlers (SA_RESTORER): rt_sigreturn. The handlers exit the process,
// so it is not reached in normal use.
        .globl  h_restorer
        .type   h_restorer, @function
        .p2align 4
h_restorer:
        movq    $15, %rax
        syscall
        hlt
        .size   h_restorer, .-h_restorer

// _start: the process entry. Passes the initial stack pointer (argc, argv, envp) to hstart (main.c).
        .globl  _start
        .type   _start, @function
        .p2align 4
_start:
        xorl    %ebp, %ebp
        movq    %rsp, %rdi
        andq    $-16, %rsp
        callq   hstart
        hlt
        .size   _start, .-_start

        .bss
        .p2align 3
h_saved_rsp:
        .zero   8
h_saved_ctx:
        .zero   8

        .section .note.GNU-stack,"",@progbits
