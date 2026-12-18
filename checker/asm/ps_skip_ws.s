# @function ps_skip_ws

        .text
        .globl  ps_skip_ws
        .type   ps_skip_ws, @function
ps_skip_ws:
        movq    %rdi, %rdx
ps_skip_ws__test:
        movzbl  (%rdx), %eax
        cmpl    $32, %eax
        ja      ps_skip_ws__done
        je      ps_skip_ws__next
        cmpl    $9, %eax
        je      ps_skip_ws__next
        cmpl    $13, %eax
        je      ps_skip_ws__next
ps_skip_ws__done:
        retq
ps_skip_ws__next:
        addq    $1, %rdx
        jmp     ps_skip_ws__test
        .size   ps_skip_ws, .-ps_skip_ws
