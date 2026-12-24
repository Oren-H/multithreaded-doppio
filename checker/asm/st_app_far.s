# @function st_app_far
.text
.globl st_app_far
.type st_app_far, @function
st_app_far:
    movq %r9, %r11
    movl $65, %ecx
st_app_far__place:
    movabsq $11400714819323198485, %rax
    imulq %rax, %r11
    movq %r11, %rax
    cmpl $63, %ecx
    jb st_app_far__whole
    mulq 144(%r14)
    jmp st_app_far__first
st_app_far__whole:
    mulq 2320(%r14)
st_app_far__first:
    movl $3, %r10d
    movl (%r8,%rdx,4), %eax
    testl %eax, %eax
    je st_app_far__empty
    cmpq %r9, 4(%r15,%rax,4)
    je st_app_far__hit
st_app_far__near:
    addq $1, %rdx
    andq 2304(%r14), %rdx
    movl (%r8,%rdx,4), %eax
    testl %eax, %eax
    je st_app_far__empty
    cmpq %r9, 4(%r15,%rax,4)
    je st_app_far__hit
    subl $1, %r10d
    jne st_app_far__near
    subl $1, %ecx
    jne st_app_far__place
st_app_far__ring:
    addq $1, %rdx
    andq 2304(%r14), %rdx
    movl (%r8,%rdx,4), %eax
    testl %eax, %eax
    je st_app_far__empty
    cmpq %r9, 4(%r15,%rax,4)
    jne st_app_far__ring
st_app_far__hit:
    retq
st_app_far__empty:
    jmp st_mk_app_swk
.size st_app_far, .-st_app_far
