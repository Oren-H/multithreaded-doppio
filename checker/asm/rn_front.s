# @function rn_front

        .text
        .globl  rn_front
        .type   rn_front, @function
rn_front:
        cmpq    $16777216, %rsi
        ja      rn_front__dense
        movl    $1, %r8d
        movl    $1, %r9d
        xorl    %r10d, %r10d
        xorl    %ecx, %ecx
rn_front__byte:
        cmpq    %rsi, %rcx
        jae     rn_front__dense
        movzbl  (%rdi,%rcx), %eax
        addq    $1, %rcx
        cmpl    $34, %eax
        jne     rn_front__byte
        leaq    4(%rcx), %rdx
        cmpq    %rsi, %rdx
        jae     rn_front__dense
        movl    (%rdi,%rcx), %eax
        movl    %eax, %edx
        andl    $65535, %edx
        cmpl    $30044, %edx
        je      rn_front__gaps
        cmpl    $23657, %edx
        je      rn_front__gaps
        andl    $16777215, %eax
        cmpl    $2256489, %eax
        je      rn_front__key
        cmpl    $2255977, %eax
        je      rn_front__key
        cmpl    $2254185, %eax
        je      rn_front__key
        jmp     rn_front__byte
rn_front__key:
        addq    $3, %rcx
rn_front__ws1:
        cmpq    %rsi, %rcx
        jae     rn_front__dense
        movzbl  (%rdi,%rcx), %edx
        addq    $1, %rcx
        cmpl    $58, %edx
        je      rn_front__ws2
        cmpl    $32, %edx
        je      rn_front__ws1
        cmpl    $9, %edx
        je      rn_front__ws1
        cmpl    $13, %edx
        je      rn_front__ws1
        jmp     rn_front__byte
rn_front__ws2:
        cmpq    %rsi, %rcx
        jae     rn_front__dense
        movzbl  (%rdi,%rcx), %edx
        addq    $1, %rcx
        cmpl    $32, %edx
        je      rn_front__ws2
        cmpl    $9, %edx
        je      rn_front__ws2
        cmpl    $13, %edx
        je      rn_front__ws2
        xorl    %r11d, %r11d
rn_front__dig:
        subl    $48, %edx
        cmpl    $9, %edx
        ja      rn_front__val
        leaq    (%r11,%r11,4), %r11
        leaq    (%rdx,%r11,2), %r11
        cmpq    %rsi, %rcx
        jae     rn_front__dense
        movzbl  (%rdi,%rcx), %edx
        addq    $1, %rcx
        jmp     rn_front__dig
rn_front__val:
        cmpl    $2256489, %eax
        je      rn_front__name
        cmpl    $2255977, %eax
        je      rn_front__level
        cmpq    %r10, %r11
        jne     rn_front__gaps
        addq    $1, %r10
        jmp     rn_front__byte
rn_front__name:
        cmpq    %r8, %r11
        jne     rn_front__gaps
        addq    $1, %r8
        jmp     rn_front__byte
rn_front__level:
        cmpq    %r9, %r11
        jne     rn_front__gaps
        addq    $1, %r9
        jmp     rn_front__byte
rn_front__dense:
        jmp     fr_parse
rn_front__gaps:
        jmp     rn_parse
        .size   rn_front, .-rn_front
