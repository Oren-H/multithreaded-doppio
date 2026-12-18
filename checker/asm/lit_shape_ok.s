# @function lit_shape_ok

        .text
        .globl  lit_shape_ok
        .type   lit_shape_ok, @function
lit_shape_ok:
        movl    (%rsi), %ecx
        cmpl    8204(%r14), %edi
        je      lit_shape_ok__sort1
        cmpl    8208(%r14), %edi
        je      lit_shape_ok__natzero
        cmpl    8212(%r14), %edi
        je      lit_shape_ok__natsucc
        cmpl    8256(%r14), %edi
        je      lit_shape_ok__sort1
        cmpl    8260(%r14), %edi
        je      lit_shape_ok__strofl
        cmpl    8264(%r14), %edi
        je      lit_shape_ok__list
        cmpl    8268(%r14), %edi
        je      lit_shape_ok__listnil
        cmpl    8272(%r14), %edi
        je      lit_shape_ok__listcons
        cmpl    8276(%r14), %edi
        je      lit_shape_ok__sort1
        cmpl    8280(%r14), %edi
        je      lit_shape_ok__charofnat
        movl    $1, %eax
        retq
lit_shape_ok__sort1:
        movl    8484(%r14), %eax
        jmp     lit_shape_ok__k0
lit_shape_ok__natzero:
        movl    8468(%r14), %eax
        jmp     lit_shape_ok__k0
lit_shape_ok__natsucc:
        movl    8488(%r14), %eax
        jmp     lit_shape_ok__k0
lit_shape_ok__strofl:
        movl    8496(%r14), %eax
        jmp     lit_shape_ok__k0
lit_shape_ok__charofnat:
        movl    8492(%r14), %eax

lit_shape_ok__k0:
        testl   %ecx, %ecx
        jne     lit_shape_ok__no
        cmpl    %eax, %edx
        jne     lit_shape_ok__no
        movl    $1, %eax
        retq
lit_shape_ok__list:
        movl    8500(%r14), %eax
        jmp     lit_shape_ok__k1
lit_shape_ok__listnil:
        movl    8504(%r14), %eax
        jmp     lit_shape_ok__k1
lit_shape_ok__listcons:
        movl    8508(%r14), %eax

lit_shape_ok__k1:
        cmpl    $1, %ecx
        jne     lit_shape_ok__no
        subq    $24, %rsp
        movq    $1, (%rsp)
        leaq    8512(%r14), %rcx
        movq    %rcx, 8(%rsp)
        leaq    4(%rsi), %rcx
        movq    %rcx, 16(%rsp)
        movq    %rdx, %rdi
        movl    %eax, %esi
        movq    %rsp, %rdx
        callq   pin_eqe
        addq    $24, %rsp
        retq
lit_shape_ok__no:
        xorl    %eax, %eax
        retq
        .size   lit_shape_ok, .-lit_shape_ok
