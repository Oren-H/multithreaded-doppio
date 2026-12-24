# @function pa_lparam

        .text
        .globl  pa_lparam
        .type   pa_lparam, @function
pa_lparam:
        movq    1072(%r14), %rax
        cmpq    %rax, %rdi
        jae     cl_decline
        pushq   %rdi
        movq    1032(%r14), %r10
        movq    1024(%r14), %r11
        cmpq    %rax, %rsi
        jae     cl_reject
        movl    (%r11,%rsi,4), %edi
        testl   %edi, %edi
        je      cl_reject
        movq    (%rsp), %rcx
        cmpl    $0, (%r10,%rcx,4)
        jne     cl_reject
        imull   $-1640531535, %edi, %ecx
        shrl    $24, %ecx
pa_lparam__look:
        movl    3133440(%r14,%rcx,8), %r8d
        testl   %r8d, %r8d
        je      pa_lparam__none
        cmpl    %edi, %r8d
        je      pa_lparam__found
        addl    $1, %ecx
        andl    $255, %ecx
        jmp     pa_lparam__look
pa_lparam__none:
        movl    %ecx, %r10d
        movl    $-2147483648, %r9d
        movl    4036(%r14), %ecx
        cmpl    $79, %ecx
        jae     pa_lparam__has
        addl    $1, 4036(%r14)
        movl    $1, %r9d
        cmpl    $15, %ecx
        jb      pa_lparam__one
        subl    $15, %ecx
        movl    %ecx, %r8d
        shrl    $3, %r8d
        andl    $7, %ecx
        addl    $23, %ecx
        shlq    %cl, %r9
        leal    15(%r8), %ecx
        movl    $1, %r8d
        shlq    %cl, %r8
        orl     %r8d, %r9d
        jmp     pa_lparam__put
pa_lparam__one:
        shlq    %cl, %r9
pa_lparam__put:
        movl    %edi, 3133440(%r14,%r10,8)
        movl    %r9d, 3133444(%r14,%r10,8)
        jmp     pa_lparam__has
pa_lparam__found:
        movl    3133444(%r14,%rcx,8), %r9d
pa_lparam__has:
        movl    %r9d, 4032(%r14)
        callq   st_mk_lparam
        popq    %rcx
        movq    1032(%r14), %rdx
        movl    %eax, (%rdx,%rcx,4)
        cmpq    $131072, %rcx
        jae     pa_lparam__nomask
        movl    4032(%r14), %r8d
        movl    %r8d, 57741376(%r14,%rcx,4)
pa_lparam__nomask:
        cmpq    1056(%r14), %rcx
        jne     pa_gap
        addq    $1, 1056(%r14)
        retq
        movabsq $0, %rax
        retq
        retq
        retq
        retq
        retq
        retq
        retq
        retq
        .size   pa_lparam, .-pa_lparam
