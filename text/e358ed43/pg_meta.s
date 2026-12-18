# @function pg_meta pg_skip_str

        .text
        .globl  pg_meta
        .type   pg_meta, @function
pg_meta:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        subq    $16, %rsp
        movq    %rdi, %rbx
        movq    680(%r14), %r12
        movq    688(%r14), %rax
        subq    %r12, %rax
        movq    %rax, (%rsp)
        xorl    %ebp, %ebp
        cmpb    $123, (%rbx)
        jne     cl_exhausted
pg_meta__value:
        movzbl  (%rbx), %eax
        cmpl    $34, %eax
        je      pg_meta__str
        cmpl    $123, %eax
        je      pg_meta__obj
        cmpl    $91, %eax
        je      pg_meta__arr
        cmpl    $110, %eax
        je      pg_meta__null
        cmpl    $116, %eax
        je      pg_meta__true
        cmpl    $102, %eax
        je      pg_meta__false
        cmpl    $45, %eax
        jne     pg_meta__int
        addq    $1, %rbx
        movzbl  (%rbx), %eax
pg_meta__int:
        cmpl    $48, %eax
        je      pg_meta__zero
        subl    $49, %eax
        cmpl    $8, %eax
        ja      cl_exhausted
pg_meta__digits:
        addq    $1, %rbx
        movzbl  (%rbx), %eax
        subl    $48, %eax
        cmpl    $9, %eax
        jbe     pg_meta__digits
        jmp     pg_meta__after
pg_meta__zero:
        movzbl  1(%rbx), %eax
        addq    $1, %rbx
        subl    $48, %eax
        cmpl    $9, %eax
        jbe     cl_exhausted
        jmp     pg_meta__after
pg_meta__null:
        cmpl    $0x6c6c756e, (%rbx)
        jne     cl_exhausted
        addq    $4, %rbx
        jmp     pg_meta__after
pg_meta__true:
        cmpl    $0x65757274, (%rbx)
        jne     cl_exhausted
        addq    $4, %rbx
        jmp     pg_meta__after
pg_meta__false:
        cmpl    $0x65736c61, 1(%rbx)
        jne     cl_exhausted
        addq    $5, %rbx
        jmp     pg_meta__after
pg_meta__str:
        leaq    1(%rbx), %rdi
        callq   pg_skip_str
        movq    %rdx, %rbx
        jmp     pg_meta__after
pg_meta__arr:
        cmpq    (%rsp), %rbp
        jae     cl_exhausted
        movb    $93, (%r12,%rbp)
        addq    $1, %rbp
        leaq    1(%rbx), %rdi
        callq   ps_skip_ws
        movq    %rdx, %rbx
        cmpb    $93, (%rbx)
        jne     pg_meta__value
        subq    $1, %rbp
        addq    $1, %rbx
        jmp     pg_meta__after
pg_meta__obj:
        cmpq    (%rsp), %rbp
        jae     cl_exhausted
        movb    $125, (%r12,%rbp)
        addq    $1, %rbp
        leaq    1(%rbx), %rdi
        callq   ps_skip_ws
        movq    %rdx, %rbx
        cmpb    $125, (%rbx)
        jne     pg_meta__member
        subq    $1, %rbp
        addq    $1, %rbx
        jmp     pg_meta__after
pg_meta__member:
        cmpb    $34, (%rbx)
        jne     cl_exhausted
        leaq    1(%rbx), %rdi
        callq   pg_skip_str
        movq    %rdx, %rdi
        callq   ps_skip_ws
        cmpb    $58, (%rdx)
        jne     cl_exhausted
        leaq    1(%rdx), %rdi
        callq   ps_skip_ws
        movq    %rdx, %rbx
        jmp     pg_meta__value
pg_meta__after:
        testq   %rbp, %rbp
        je      pg_meta__done
        movq    %rbx, %rdi
        callq   ps_skip_ws
        movq    %rdx, %rbx
        movzbl  (%rbx), %eax
        cmpl    $44, %eax
        je      pg_meta__comma
        movzbl  -1(%r12,%rbp), %ecx
        cmpl    %ecx, %eax
        jne     cl_exhausted
        subq    $1, %rbp
        addq    $1, %rbx
        jmp     pg_meta__after
pg_meta__comma:
        leaq    1(%rbx), %rdi
        callq   ps_skip_ws
        movq    %rdx, %rbx
        cmpb    $93, -1(%r12,%rbp)
        je      pg_meta__value
        jmp     pg_meta__member
pg_meta__done:
        movq    %rbx, %rdx
        addq    $16, %rsp
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   pg_meta, .-pg_meta
        .globl  pg_skip_str
        .type   pg_skip_str, @function
pg_skip_str:
pg_skip_str__next:
        movzbl  (%rdi), %eax
        cmpl    $34, %eax
        je      pg_skip_str__end
        cmpl    $92, %eax
        je      pg_skip_str__esc
        cmpl    $32, %eax
        jb      cl_exhausted
        cmpl    $128, %eax
        jae     pg_skip_str__utf8
        addq    $1, %rdi
        jmp     pg_skip_str__next
pg_skip_str__end:
        leaq    1(%rdi), %rdx
        retq
pg_skip_str__esc:
        movzbl  1(%rdi), %eax
        cmpl    $117, %eax
        je      pg_skip_str__u
        cmpl    $34, %eax
        je      pg_skip_str__two
        cmpl    $92, %eax
        je      pg_skip_str__two
        cmpl    $47, %eax
        je      pg_skip_str__two
        cmpl    $98, %eax
        je      pg_skip_str__two
        cmpl    $102, %eax
        je      pg_skip_str__two
        cmpl    $110, %eax
        je      pg_skip_str__two
        cmpl    $114, %eax
        je      pg_skip_str__two
        cmpl    $116, %eax
        jne     cl_exhausted
pg_skip_str__two:
        addq    $2, %rdi
        jmp     pg_skip_str__next
pg_skip_str__u:
        addq    $2, %rdi
        xorl    %ecx, %ecx
        movl    $4, %r8d
pg_skip_str__h1:
        movzbl  (%rdi), %eax
        subl    $48, %eax
        cmpl    $9, %eax
        jbe     pg_skip_str__h1d
        movzbl  (%rdi), %eax
        orl     $32, %eax
        subl    $97, %eax
        cmpl    $5, %eax
        ja      cl_exhausted
        addl    $10, %eax
pg_skip_str__h1d:
        shll    $4, %ecx
        orl     %eax, %ecx
        addq    $1, %rdi
        subl    $1, %r8d
        jne     pg_skip_str__h1
        cmpl    $0xd800, %ecx
        jb      pg_skip_str__next
        cmpl    $0xe000, %ecx
        jae     pg_skip_str__next
        cmpl    $0xdc00, %ecx
        jae     cl_exhausted
        cmpb    $92, (%rdi)
        jne     cl_exhausted
        cmpb    $117, 1(%rdi)
        jne     cl_exhausted
        addq    $2, %rdi
        xorl    %ecx, %ecx
        movl    $4, %r8d
pg_skip_str__h2:
        movzbl  (%rdi), %eax
        subl    $48, %eax
        cmpl    $9, %eax
        jbe     pg_skip_str__h2d
        movzbl  (%rdi), %eax
        orl     $32, %eax
        subl    $97, %eax
        cmpl    $5, %eax
        ja      cl_exhausted
        addl    $10, %eax
pg_skip_str__h2d:
        shll    $4, %ecx
        orl     %eax, %ecx
        addq    $1, %rdi
        subl    $1, %r8d
        jne     pg_skip_str__h2
        subl    $0xdc00, %ecx
        cmpl    $1023, %ecx
        ja      cl_exhausted
        jmp     pg_skip_str__next
pg_skip_str__utf8:
        movl    $128, %ecx
        movl    $191, %edx
        xorl    %r8d, %r8d
        cmpl    $194, %eax
        jb      cl_exhausted
        cmpl    $223, %eax
        jbe     pg_skip_str__b1
        movl    $1, %r8d
        cmpl    $224, %eax
        jne     pg_skip_str__e1
        movl    $160, %ecx
        jmp     pg_skip_str__b1
pg_skip_str__e1:
        cmpl    $237, %eax
        jne     pg_skip_str__ee
        movl    $159, %edx
        jmp     pg_skip_str__b1
pg_skip_str__ee:
        cmpl    $239, %eax
        jbe     pg_skip_str__b1
        movl    $2, %r8d
        cmpl    $240, %eax
        jne     pg_skip_str__f1
        movl    $144, %ecx
        jmp     pg_skip_str__b1
pg_skip_str__f1:
        cmpl    $243, %eax
        jbe     pg_skip_str__b1
        cmpl    $244, %eax
        jne     cl_exhausted
        movl    $143, %edx
pg_skip_str__b1:
        movzbl  1(%rdi), %eax
        cmpl    %ecx, %eax
        jb      cl_exhausted
        cmpl    %edx, %eax
        ja      cl_exhausted
        addq    $2, %rdi
        testl   %r8d, %r8d
        je      pg_skip_str__next
pg_skip_str__cont:
        movzbl  (%rdi), %eax
        subl    $128, %eax
        cmpl    $63, %eax
        ja      cl_exhausted
        addq    $1, %rdi
        subl    $1, %r8d
        jne     pg_skip_str__cont
        jmp     pg_skip_str__next
        .size   pg_skip_str, .-pg_skip_str
