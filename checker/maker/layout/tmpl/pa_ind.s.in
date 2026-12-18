# @function pa_ind

        .text
        .globl  pa_ind
        .type   pa_ind, @function
pa_ind:
        pushq   %rbx
        movq    %rdi, %rbx
        callq   pa_ind_res
        movq    %rbx, %rdi
        callq   pi_validate
        movq    %rbx, %rdi
        callq   pa_ind_build
        popq    %rbx
        retq
        .size   pa_ind, .-pa_ind
