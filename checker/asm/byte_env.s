# @function nat_lit_ok lit_name_ok byte_arr_ok lit_table_ok str_table_ok byte_table_ok type_valued field0_ok byte_tower_ok
.text
.globl nat_lit_ok
.type nat_lit_ok, @function
nat_lit_ok:
    subq $8, %rsp
    movl 8204(%r14), %edi
    movl $4, %esi
    movl 8484(%r14), %edx
    movl $1, %ecx
    callq nat_shape
    testl %eax, %eax
    je nat_lit_ok__out
    movl 8208(%r14), %edi
    movl $5, %esi
    movl 8468(%r14), %edx
    movl $1, %ecx
    callq nat_shape
    testl %eax, %eax
    je nat_lit_ok__out
    movl 8212(%r14), %edi
    movl $5, %esi
    movl 8488(%r14), %edx
    movl $1, %ecx
    callq nat_shape
nat_lit_ok__out:
    addq $8, %rsp
    retq
.size nat_lit_ok, .-nat_lit_ok
.globl lit_name_ok
.type lit_name_ok, @function
lit_name_ok:
    subq $8, %rsp
    movl %edi, %edi
    callq env_find
    testq %rax, %rax
    je lit_name_ok__no
    movl 12(%rax), %esi
    leaq (%rdx,%rsi,8), %rsi
    movl 16(%rax), %edx
    addq $8, %rsp
    jmp lit_shape_ok
lit_name_ok__no:
    xorl %eax, %eax
    addq $8, %rsp
    retq
.size lit_name_ok, .-lit_name_ok
.globl byte_arr_ok
.type byte_arr_ok, @function
byte_arr_ok:
    subq $8, %rsp
    callq nat_lit_ok
    testl %eax, %eax
    je byte_arr_ok__out
    movl 8568(%r14), %edi
    callq lit_name_ok
    testl %eax, %eax
    je byte_arr_ok__out
    movl 8572(%r14), %edi
    callq lit_name_ok
    testl %eax, %eax
    je byte_arr_ok__out
    movl 8576(%r14), %edi
    callq lit_name_ok
    testl %eax, %eax
    je byte_arr_ok__out
    movl 8580(%r14), %edi
    callq lit_name_ok
    testl %eax, %eax
    je byte_arr_ok__out
    movl 8584(%r14), %edi
    callq lit_name_ok
    testl %eax, %eax
    je byte_arr_ok__out
    movl 8264(%r14), %edi
    callq lit_name_ok
    testl %eax, %eax
    je byte_arr_ok__out
    movl 8268(%r14), %edi
    callq lit_name_ok
    testl %eax, %eax
    je byte_arr_ok__out
    movl 8272(%r14), %edi
    callq lit_name_ok
byte_arr_ok__out:
    addq $8, %rsp
    retq
.size byte_arr_ok, .-byte_arr_ok
.globl lit_table_ok
.type lit_table_ok, @function
lit_table_ok:
    subq $8, %rsp
    movl %edx, %r9d
    movl %ecx, %r10d
    callq env_find_proj
    testq %rax, %rax
    je lit_table_ok__no
    cmpl 0(%rax), %r9d
    jne lit_table_ok__no
    cmpl $0, 8(%rax)
    jne lit_table_ok__no
    cmpl 4(%rax), %r10d
    jne lit_table_ok__no
    movl 12(%rdx), %r8d
    cmpl $0, (%rcx,%r8,8)
    jne lit_table_ok__no
    movl $1, %eax
    addq $8, %rsp
    retq
lit_table_ok__no:
    xorl %eax, %eax
    addq $8, %rsp
    retq
.size lit_table_ok, .-lit_table_ok
.globl str_table_ok
.type str_table_ok, @function
str_table_ok:
    movl 8256(%r14), %edi
    movl $1, %esi
    movl 8592(%r14), %edx
    movl $2, %ecx
    jmp lit_table_ok
.size str_table_ok, .-str_table_ok
.globl byte_table_ok
.type byte_table_ok, @function
byte_table_ok:
    movl 8568(%r14), %edi
    xorl %esi, %esi
    movl 8572(%r14), %edx
    movl $1, %ecx
    jmp lit_table_ok
.size byte_table_ok, .-byte_table_ok
.globl type_valued
.type type_valued, @function
type_valued:
    subq $8, %rsp
    movl %edi, %edi
    callq env_find
    testq %rax, %rax
    je type_valued__no
    cmpb $4, 0(%rax)
    jne type_valued__no
    movl 16(%rax), %edi
    callq ib_pi_result
    cmpb $3, 0(%r15,%rax,4)
    jne type_valued__no
    movl 8(%r15,%rax,4), %edi
    callq lvl_zeroness
    cmpl $1, %eax
    je type_valued__no
    movl $1, %eax
    addq $8, %rsp
    retq
type_valued__no:
    xorl %eax, %eax
    addq $8, %rsp
    retq
.size type_valued, .-type_valued
.globl field0_ok
.type field0_ok, @function
field0_ok:
    subq $8, %rsp
    movl %edi, %edi
    movl %esi, %r9d
    movl %edx, %r10d
    movl %ecx, %r11d
    xorl %esi, %esi
    callq env_find_proj
    testq %rax, %rax
    je field0_ok__no
    cmpl 8(%rax), %r9d
    jne field0_ok__no
    movl 12(%rdx), %r8d
    cmpl $0, (%rcx,%r8,8)
    jne field0_ok__no
    movl 16(%rax), %eax
    testl %r11d, %r11d
    je field0_ok__eq
    cmpb $5, 0(%r15,%rax,4)
    jne field0_ok__no
    movl 4(%r15,%rax,4), %eax
    cmpb $4, 0(%r15,%rax,4)
    jne field0_ok__no
    cmpl 8(%r15,%rax,4), %r10d
    jne field0_ok__no
    movl 12(%r15,%rax,4), %eax
    cmpq $0, 8(%r15,%rax,4)
    jne field0_ok__no
    addq $8, %rsp
    jmp type_valued
field0_ok__eq:
    cmpl %r10d, %eax
    jne field0_ok__no
    addq $8, %rsp
    jmp type_valued
field0_ok__no:
    xorl %eax, %eax
    addq $8, %rsp
    retq
.size field0_ok, .-field0_ok
.globl byte_tower_ok
.type byte_tower_ok, @function
byte_tower_ok:
    subq $8, %rsp
    movl 8584(%r14), %edi
    xorl %esi, %esi
    movl 14996(%r14), %edx
    movl $1, %ecx
    callq field0_ok
    testl %eax, %eax
    je byte_tower_ok__out
    movl 14996(%r14), %edi
    movl $1, %esi
    movl 15000(%r14), %edx
    movl $1, %ecx
    callq field0_ok
    testl %eax, %eax
    je byte_tower_ok__out
    movl 15000(%r14), %edi
    movl $1, %esi
    movl 8468(%r14), %edx
    xorl %ecx, %ecx
    callq field0_ok
byte_tower_ok__out:
    addq $8, %rsp
    retq
.size byte_tower_ok, .-byte_tower_ok
