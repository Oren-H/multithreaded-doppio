# @function entry_layout

.text
.globl entry_layout
.type entry_layout, @function
entry_layout:
    movq 512(%r14), %r10
    movq 520(%r14), %r11
    movq 1208(%r14), %rax
    movabsq $283467841536, %rcx
    cmpq %rcx, %rax
    jb entry_layout__small

    movabsq $140737488355328, %rcx
    cmpq %rcx, %r11
    cmovaq %rcx, %r11

    movq $2, 72(%r14)
    movabsq $4294967296, %rax
    movq %rax, 80(%r14)
    movq %rax, 2048(%r14)
    movq %rax, 2056(%r14)
    movq %rax, 2104(%r14)
    movq %rax, 2112(%r14)

    imulq $45875, %r11, %rax
    shrq $16, %rax
    movl $1, %ecx
    shlq $28, %rcx
    cmpq %rcx, %rax
    cmovbq %rcx, %rax
    decq %rax
    bsrq %rax, %rax
    incq %rax
    movl $31, %ecx
    cmpq %rcx, %rax
    cmovaq %rcx, %rax
    movl %eax, %ecx
    movl $1, %edx
    shlq %cl, %rdx
    leaq -1(%rdx), %rsi
    shlq $2, %rsi
    movl $62, %edi
    subl %eax, %edi
    movq %rdx, %r8
    shrq $2, %r8
    subq %r8, %rdx
    movabsq $171798691840, %r9
    addq %r10, %r9
    movq %r9, 128(%r14)
    movq %rsi, 136(%r14)
    movq %rdi, 144(%r14)
    movq %rdx, 160(%r14)
    movq %rdx, 2064(%r14)
    movq %rsi, %r8
    shrq $2, %r8
    movq %r8, 2304(%r14)
    leaq 2(%rdi), %r8
    movq %r8, 2312(%r14)
    movq %rdx, 2320(%r14)
    movl $61440, 2360(%r14)

    imulq $2949, %r11, %rax
    shrq $16, %rax
    movl $1, %ecx
    shlq $26, %rcx
    cmpq %rcx, %rax
    cmovbq %rcx, %rax
    decq %rax
    bsrq %rax, %rax
    incq %rax
    movl $31, %ecx
    cmpq %rcx, %rax
    cmovaq %rcx, %rax
    movl %eax, %ecx
    movl $1, %edx
    shlq %cl, %rdx
    leaq -1(%rdx), %rsi
    shlq $2, %rsi
    movl $62, %edi
    subl %eax, %edi
    movq %rdx, %r8
    shrq $2, %r8
    subq %r8, %rdx
    movabsq $188978561024, %r9
    addq %r10, %r9
    movq %r9, 192(%r14)
    movq %rsi, 200(%r14)
    movq %rdi, 208(%r14)
    movq %rdx, 224(%r14)
    movq %rdx, 2072(%r14)

    imulq $2425, %r11, %rax
    shrq $16, %rax
    movl $1, %ecx
    shlq $24, %rcx
    cmpq %rcx, %rax
    cmovbq %rcx, %rax
    decq %rax
    bsrq %rax, %rax
    incq %rax
    movl $31, %ecx
    cmpq %rcx, %rax
    cmovaq %rcx, %rax
    movl %eax, %ecx
    movl $1, %edx
    shlq %cl, %rdx
    leaq -1(%rdx), %rsi
    shlq $2, %rsi
    movl $62, %edi
    subl %eax, %edi
    movq %rdx, %r8
    shrq $2, %r8
    subq %r8, %rdx
    movabsq $206158430208, %r9
    addq %r10, %r9
    movq %r9, 256(%r14)
    movq %rsi, 264(%r14)
    movq %rdi, 272(%r14)
    movq %rdx, 288(%r14)
    movq %rdx, 2080(%r14)

    imulq $2097, %r11, %rax
    shrq $16, %rax
    movl $1, %ecx
    shlq $23, %rcx
    cmpq %rcx, %rax
    cmovbq %rcx, %rax
    decq %rax
    bsrq %rax, %rax
    incq %rax
    movl $31, %ecx
    cmpq %rcx, %rax
    cmovaq %rcx, %rax
    movl %eax, %ecx
    movl $1, %edx
    shlq %cl, %rdx
    leaq -1(%rdx), %rsi
    shlq $3, %rsi
    movl $61, %edi
    subl %eax, %edi
    movq %rdx, %r8
    shrq $2, %r8
    subq %r8, %rdx
    movabsq $223338299392, %r9
    addq %r10, %r9
    movq %r9, 320(%r14)
    movq %rsi, 328(%r14)
    movq %rdi, 336(%r14)
    movq %rdx, 352(%r14)
    movq %rdx, 2088(%r14)

    movq %r11, %rax
    shrq $8, %rax
    movl $1, %ecx
    shlq $24, %rcx
    cmpq %rcx, %rax
    cmovbq %rcx, %rax
    decq %rax
    bsrq %rax, %rax
    incq %rax
    movl $31, %ecx
    cmpq %rcx, %rax
    cmovaq %rcx, %rax
    movl %eax, %ecx
    movl $1, %edx
    shlq %cl, %rdx
    leaq -1(%rdx), %rsi
    shlq $3, %rsi
    movl $61, %edi
    subl %eax, %edi
    shrq %rdx
    movabsq $103079215104, %r9
    addq %r10, %r9
    movq %r9, 880(%r14)
    movq %rsi, 560(%r14)
    movq %rdi, 568(%r14)
    movq %rdx, 584(%r14)

    movq %r11, %rax
    shrq $7, %rax
    movl $1, %ecx
    shlq $26, %rcx
    cmpq %rcx, %rax
    cmovbq %rcx, %rax
    decq %rax
    bsrq %rax, %rax
    incq %rax
    movl $30, %ecx
    cmpq %rcx, %rax
    cmovaq %rcx, %rax
    movl %eax, %ecx
    movl $1, %edx
    shlq %cl, %rdx
    leaq -1(%rdx), %rsi
    shlq $3, %rsi
    movl $61, %edi
    subl %eax, %edi
    movq %rdx, %r8
    shrq $2, %r8
    subq %r8, %rdx
    movabsq $120259084288, %r9
    addq %r10, %r9
    movq %r9, 1496(%r14)
    movq %rsi, 1504(%r14)
    movq %rdi, 1512(%r14)
    movq %rdx, 1528(%r14)

    movq %r11, %rax
    shrq $7, %rax
    movl $1, %ecx
    shlq $26, %rcx
    cmpq %rcx, %rax
    cmovbq %rcx, %rax
    decq %rax
    bsrq %rax, %rax
    incq %rax
    movl $30, %ecx
    cmpq %rcx, %rax
    cmovaq %rcx, %rax
    movl %eax, %ecx
    movl $1, %edx
    shlq %cl, %rdx
    leaq -1(%rdx), %rsi
    shlq $3, %rsi
    movl $61, %edi
    subl %eax, %edi
    movq %rdx, %r8
    shrq $2, %r8
    subq %r8, %rdx
    movabsq $128849018880, %r9
    addq %r10, %r9
    movq %r9, 1536(%r14)
    movq %rsi, 1544(%r14)
    movq %rdi, 1552(%r14)
    movq %rdx, 1568(%r14)

    movq %r11, %rax
    shrq $8, %rax
    movl $1, %ecx
    shlq $12, %rcx
    cmpq %rcx, %rax
    cmovbq %rcx, %rax
    decq %rax
    bsrq %rax, %rax
    incq %rax
    movl $26, %ecx
    cmpq %rcx, %rax
    cmovaq %rcx, %rax
    movl %eax, %ecx
    movl $1, %edx
    shlq %cl, %rdx
    leaq -1(%rdx), %rsi
    shlq $5, %rsi
    movl $59, %edi
    subl %eax, %edi
    movabsq $10737418240, %r9
    addq %r10, %r9
    movq %r9, 896(%r14)
    movq %rsi, 592(%r14)
    movq %rdi, 600(%r14)

    movq %r11, %rax
    shrq $8, %rax
    movl $1, %ecx
    shlq $12, %rcx
    cmpq %rcx, %rax
    cmovbq %rcx, %rax
    decq %rax
    bsrq %rax, %rax
    incq %rax
    movl $21, %ecx
    cmpq %rcx, %rax
    cmovaq %rcx, %rax
    movl %eax, %ecx
    movl $1, %edx
    shlq %cl, %rdx
    leaq -1(%rdx), %rsi
    shlq $5, %rsi
    movl $59, %edi
    subl %eax, %edi
    movabsq $10485760000, %r9
    addq %r10, %r9
    movq %r9, 1480(%r14)
    movq %rsi, 656(%r14)
    movq %rdi, 664(%r14)
    movl $1, 528(%r14)
    movabsq $10619977728, %r9
    addq %r10, %r9
    movq %r9, 1488(%r14)

    movq %r11, %rax
    shrq $10, %rax
    movl $1, %ecx
    shlq $10, %rcx
    cmpq %rcx, %rax
    cmovbq %rcx, %rax
    decq %rax
    bsrq %rax, %rax
    incq %rax
    movl $24, %ecx
    cmpq %rcx, %rax
    cmovaq %rcx, %rax
    movl %eax, %ecx
    movl $1, %edx
    shlq %cl, %rdx
    leaq -1(%rdx), %rsi
    shlq $4, %rsi
    movl $60, %edi
    subl %eax, %edi
    movq %rsi, 608(%r14)
    movq %rdi, 616(%r14)
    movq %rsi, 624(%r14)
    movq %rdi, 632(%r14)
    movq %rsi, 640(%r14)
    movq %rdi, 648(%r14)
    cmpq $21, %rax
    jbe entry_layout__im0
    movl $21, %eax
    movl %eax, %ecx
    movl $1, %edx
    shlq %cl, %rdx
    leaq -1(%rdx), %rsi
    shlq $4, %rsi
    movl $60, %edi
    subl %eax, %edi
    movq %rsi, 640(%r14)
    movq %rdi, 648(%r14)
entry_layout__im0:
    movq 640(%r14), %rax
    addq $16, %rax
    shrq %rax
    subq $32, %rax
    movq %rax, 3592(%r14)
    subq $32, %rax
    movq %rax, 3600(%r14)
    movabsq $9663676416, %r9
    addq %r10, %r9
    movq %r9, 904(%r14)
    movabsq $9932111872, %r9
    addq %r10, %r9
    movq %r9, 912(%r14)
    movabsq $10200547328, %r9
    addq %r10, %r9
    movq %r9, 920(%r14)
    movq 640(%r14), %rax
    addq $16, %rax
    shrq %rax
    addq 920(%r14), %rax
    movq %rax, 3608(%r14)

    movabsq $85899345920, %rax
    addq %r10, %rax
    movq %rax, 888(%r14)
    movq $1, 552(%r14)
    movabsq $10468982784, %rax
    addq %r10, %rax
    movq %rax, 928(%r14)
    movabsq $3145728, %rax
    addq %r10, %rax
    movq %rax, 384(%r14)
    movabsq $67108864, %rax
    addq %r10, %rax
    movq %rax, 544(%r14)
    movq %rax, 1392(%r14)
    movabsq $4194304, %rax
    addq %r10, %rax
    movq %rax, 1400(%r14)
    movabsq $20971520, %rax
    addq %r10, %rax
    movq %rax, 1448(%r14)

    movabsq $7516192768, %rax
    addq %r10, %rax
    movq %rax, 712(%r14)
    movq %rax, 672(%r14)
    movabsq $2147483648, %rax
    shrq $3, %rax
    movq %rax, 720(%r14)

    movabsq $5368709120, %rax
    addq %r10, %rax
    movq %rax, 680(%r14)
    movabsq $2147483648, %rcx
    addq %rcx, %rax
    movq %rax, 688(%r14)

    movabsq $268435456, %rcx
    movabsq $31138512896, %rax
    addq %r10, %rax
    movq %rax, 744(%r14)
    addq %rcx, %rax
    movq %rax, 1224(%r14)
    movabsq $31943819264, %rax
    addq %r10, %rax
    movq %rax, 752(%r14)
    movq %rax, 760(%r14)
    addq %rcx, %rax
    movq %rax, 768(%r14)
    movabsq $31406948352, %rax
    addq %r10, %rax
    movq %rax, 776(%r14)
    movq %rax, 784(%r14)
    addq %rcx, %rax
    movq %rax, 792(%r14)
    movabsq $31675383808, %rax
    addq %r10, %rax
    movq %rax, 800(%r14)
    movq %rax, 808(%r14)
    addq %rcx, %rax
    movq %rax, 816(%r14)
    movabsq $32749125632, %rax
    addq %r10, %rax
    movq %rax, 824(%r14)
    movabsq $67108864, %rcx
    addq %rcx, %rax
    movq %rax, 832(%r14)
    movabsq $32480690176, %rax
    addq %r10, %rax
    movq %rax, 1616(%r14)
    movabsq $268435456, %rcx
    addq %rcx, %rax
    movq %rax, 1232(%r14)

    movabsq $33285996544, %rax
    addq %r10, %rax
    movq %rax, 936(%r14)
    movq %rax, 944(%r14)
    movabsq $1073741824, %rcx
    addq %rcx, %rax
    movq %rax, 952(%r14)

    movabsq $34359738368, %rax
    addq %r10, %rax
    movq %rax, 1024(%r14)
    movabsq $51539607552, %rax
    addq %r10, %rax
    movq %rax, 1032(%r14)
    movabsq $68719476736, %rax
    addq %r10, %rax
    movq %rax, 1040(%r14)
    movabsq $4294967296, %rax
    movq %rax, 1072(%r14)
    movabsq $12884901888, %rax
    addq %r10, %rax
    movq %rax, 1080(%r14)
    movabsq $268435456, %rax
    movq %rax, 1096(%r14)
    movabsq $21474836480, %rax
    addq %r10, %rax
    movq %rax, 1112(%r14)
    movabsq $1073741824, %rax
    movq %rax, 1128(%r14)
    movabsq $30064771072, %rax
    addq %r10, %rax
    movq %rax, 1192(%r14)
    movabsq $257698037760, %rax
    addq %r10, %rax
    movq %rax, 1608(%r14)
    movabsq $268435456, %rax
    addq %r10, %rax
    movq %rax, 840(%r14)

    movabsq $274877906944, %rax
    addq %r10, %rax
    movq %rax, 1248(%r14)
    movabsq $8589934592, %rcx
    addq %rax, %rcx
    movq %rcx, 1264(%r14)
    addq $8, %rax
    movq %rax, 1256(%r14)
    movq %rax, 1272(%r14)

    movabsq $5368709120, %rax
    addq %r10, %rax
    movq %rax, 1216(%r14)
    movabsq $1073741824, %rax
    addq %r10, %rax
    movabsq $1048576, %rcx
    addq %rcx, %rax
    movq %rax, 56(%r14)

    movabsq $137438953472, %rax
    addq %r10, %rax
    movq %rax, 2144(%r14)
    movl $0, 4(%rax)
    movabsq $4294967296, %rax
    movq %rax, 2192(%r14)
    movabsq $536870912, %rax
    movq %rax, 2152(%r14)
    movabsq $17179869184, %rax
    movq %rax, 2160(%r14)
    movabsq $268435456, %rax
    movq %rax, 2168(%r14)
    movabsq $268435456, %rax
    movq %rax, 2176(%r14)
    movq $0, 2184(%r14)
    retq
entry_layout__small:
    movabsq $14159970304, %rcx
    cmpq %rcx, %rax
    jb cl_exhausted

    movabsq $140737488355328, %rcx
    cmpq %rcx, %r11
    cmovaq %rcx, %r11

    movl $8, %r8d
    shlq $27, %r8
    movabsq $9193914368, %rcx
    addq %rcx, %r8

    subq %r8, %rax
    shrq $2, %rax
    movabsq $4294967296, %rcx
    cmpq %rcx, %rax
    cmovaq %rcx, %rax
    andq $-2, %rax
    movq %rax, 2192(%r14)
    leaq (%r10,%r8), %r9
    movq %r9, 2144(%r14)
    movl $0, 4(%r9)

    movabsq $134217728, %rcx
    movq %rcx, 1072(%r14)
    leaq (%rcx,%rcx,2), %rdx
    shlq $2, %rdx
    movabsq $268435456, %rsi
    movq %rsi, 2160(%r14)
    addq %rsi, %rdx
    shrq $2, %rdx
    subq %rdx, %rax
    movq %rax, 80(%r14)
    leaq (%r9,%rax,4), %rdi
    movq %rdi, 1024(%r14)
    leaq (%rdi,%rcx,4), %rdi
    movq %rdi, 1032(%r14)
    leaq (%rdi,%rcx,4), %rdi
    movq %rdi, 1040(%r14)
    leaq (%rdi,%rcx,4), %rdi
    movq %rdi, 1608(%r14)

    movq $2, 72(%r14)
    movabsq $4294967296, %rax
    movq %rax, 2048(%r14)
    movq %rax, 2056(%r14)
    movq %rax, 2104(%r14)
    movq %rax, 2112(%r14)
    movq $1, 2184(%r14)

    imulq $45875, %r11, %rax
    shrq $16, %rax
    movl $1, %ecx
    shlq $28, %rcx
    cmpq %rcx, %rax
    cmovbq %rcx, %rax
    decq %rax
    bsrq %rax, %rax
    incq %rax
    movl $30, %ecx
    cmpq %rcx, %rax
    cmovaq %rcx, %rax
    movl %eax, %ecx
    movl $1, %edx
    shlq %cl, %rdx
    leaq -1(%rdx), %rsi
    shlq $2, %rsi
    movl $62, %edi
    subl %eax, %edi
    movq %rdx, %r8
    shrq $2, %r8
    subq %r8, %rdx
    movq %rdx, %r8
    shrq $2, %r8
    movq %rdx, %rcx
    subq %r8, %rcx
    movabsq $4294967296, %r9
    addq %r10, %r9
    movq %r9, 128(%r14)
    movq %rsi, 136(%r14)
    movq %rdi, 144(%r14)
    movq %rdx, 160(%r14)
    movq %rcx, 2064(%r14)
    movq %rsi, %r8
    shrq $2, %r8
    movq %r8, 2304(%r14)
    leaq 2(%rdi), %r8
    movq %r8, 2312(%r14)
    movq %rdx, 2320(%r14)
    movl $61440, 2360(%r14)

    imulq $2949, %r11, %rax
    shrq $16, %rax
    movl $1, %ecx
    shlq $26, %rcx
    cmpq %rcx, %rax
    cmovbq %rcx, %rax
    decq %rax
    bsrq %rax, %rax
    incq %rax
    movl $26, %ecx
    cmpq %rcx, %rax
    cmovaq %rcx, %rax
    movl %eax, %ecx
    movl $1, %edx
    shlq %cl, %rdx
    leaq -1(%rdx), %rsi
    shlq $2, %rsi
    movl $62, %edi
    subl %eax, %edi
    movq %rdx, %r8
    shrq $2, %r8
    subq %r8, %rdx
    movq %rdx, %r8
    shrq $2, %r8
    movq %rdx, %rcx
    subq %r8, %rcx
    movabsq $3221225472, %r9
    addq %r10, %r9
    movq %r9, 192(%r14)
    movq %rsi, 200(%r14)
    movq %rdi, 208(%r14)
    movq %rdx, 224(%r14)
    movq %rcx, 2072(%r14)

    imulq $2425, %r11, %rax
    shrq $16, %rax
    movl $1, %ecx
    shlq $24, %rcx
    cmpq %rcx, %rax
    cmovbq %rcx, %rax
    decq %rax
    bsrq %rax, %rax
    incq %rax
    movl $26, %ecx
    cmpq %rcx, %rax
    cmovaq %rcx, %rax
    movl %eax, %ecx
    movl $1, %edx
    shlq %cl, %rdx
    leaq -1(%rdx), %rsi
    shlq $2, %rsi
    movl $62, %edi
    subl %eax, %edi
    movq %rdx, %r8
    shrq $2, %r8
    subq %r8, %rdx
    movq %rdx, %r8
    shrq $2, %r8
    movq %rdx, %rcx
    subq %r8, %rcx
    movabsq $3489660928, %r9
    addq %r10, %r9
    movq %r9, 256(%r14)
    movq %rsi, 264(%r14)
    movq %rdi, 272(%r14)
    movq %rdx, 288(%r14)
    movq %rcx, 2080(%r14)

    imulq $2097, %r11, %rax
    shrq $16, %rax
    movl $1, %ecx
    shlq $23, %rcx
    cmpq %rcx, %rax
    cmovbq %rcx, %rax
    decq %rax
    bsrq %rax, %rax
    incq %rax
    movl $26, %ecx
    cmpq %rcx, %rax
    cmovaq %rcx, %rax
    movl %eax, %ecx
    movl $1, %edx
    shlq %cl, %rdx
    leaq -1(%rdx), %rsi
    shlq $3, %rsi
    movl $61, %edi
    subl %eax, %edi
    movq %rdx, %r8
    shrq $2, %r8
    subq %r8, %rdx
    movq %rdx, %r8
    shrq $2, %r8
    movq %rdx, %rcx
    subq %r8, %rcx
    movabsq $3758096384, %r9
    addq %r10, %r9
    movq %r9, 320(%r14)
    movq %rsi, 328(%r14)
    movq %rdi, 336(%r14)
    movq %rdx, 352(%r14)
    movq %rcx, 2088(%r14)

    movq %r11, %rax
    shrq $8, %rax
    movl $1, %ecx
    shlq $24, %rcx
    cmpq %rcx, %rax
    cmovbq %rcx, %rax
    decq %rax
    bsrq %rax, %rax
    incq %rax
    movl $25, %ecx
    cmpq %rcx, %rax
    cmovaq %rcx, %rax
    movl %eax, %ecx
    movl $1, %edx
    shlq %cl, %rdx
    leaq -1(%rdx), %rsi
    shlq $3, %rsi
    movl $61, %edi
    subl %eax, %edi
    shrq %rdx
    movabsq $2885681152, %rax
    addq %r10, %rax
    movq %rax, 880(%r14)
    movq %rsi, 560(%r14)
    movq %rdi, 568(%r14)
    movq %rdx, 584(%r14)

    movl $1, %edx
    shlq $25, %rdx
    leaq -1(%rdx), %rsi
    shlq $3, %rsi
    movl $61, %edi
    subl $25, %edi
    movq %rdx, %r8
    shrq $2, %r8
    subq %r8, %rdx
    movabsq $9730785280, %rax
    addq %r10, %rax
    movq %rax, 1496(%r14)
    movq %rsi, 1504(%r14)
    movq %rdi, 1512(%r14)
    movq %rdx, 1528(%r14)

    movl $1, %edx
    shlq $26, %rdx
    leaq -1(%rdx), %rsi
    shlq $3, %rsi
    movl $61, %edi
    subl $26, %edi
    movq %rdx, %r8
    shrq $2, %r8
    subq %r8, %rdx
    movabsq $9193914368, %rax
    addq %r10, %rax
    movq %rax, 1536(%r14)
    movq %rsi, 1544(%r14)
    movq %rdi, 1552(%r14)
    movq %rdx, 1568(%r14)

    movq %r11, %rax
    shrq $8, %rax
    movl $1, %ecx
    shlq $12, %rcx
    cmpq %rcx, %rax
    cmovbq %rcx, %rax
    decq %rax
    bsrq %rax, %rax
    incq %rax
    movl $22, %ecx
    cmpq %rcx, %rax
    cmovaq %rcx, %rax
    movl %eax, %ecx
    movl $1, %edx
    shlq %cl, %rdx
    leaq -1(%rdx), %rsi
    shlq $5, %rsi
    movl $59, %edi
    subl %eax, %edi
    movabsq $2751463424, %rax
    addq %r10, %rax
    movq %rax, 896(%r14)
    movq %rsi, 592(%r14)
    movq %rdi, 600(%r14)

    movq %r11, %rax
    shrq $8, %rax
    movl $1, %ecx
    shlq $12, %rcx
    cmpq %rcx, %rax
    cmovbq %rcx, %rax
    decq %rax
    bsrq %rax, %rax
    incq %rax
    movl $21, %ecx
    cmpq %rcx, %rax
    cmovaq %rcx, %rax
    movl %eax, %ecx
    movl $1, %edx
    shlq %cl, %rdx
    leaq -1(%rdx), %rsi
    shlq $5, %rsi
    movl $59, %edi
    subl %eax, %edi
    movabsq $3154116608, %r9
    addq %r10, %r9
    movq %r9, 1480(%r14)
    movq %rsi, 656(%r14)
    movq %rdi, 664(%r14)
    movl $1, 528(%r14)
    movabsq $9126805504, %r9
    addq %r10, %r9
    movq %r9, 1488(%r14)

    movq %r11, %rax
    shrq $10, %rax
    movl $1, %ecx
    shlq $10, %rcx
    cmpq %rcx, %rax
    cmovbq %rcx, %rax
    decq %rax
    bsrq %rax, %rax
    incq %rax
    movl $20, %ecx
    cmpq %rcx, %rax
    cmovaq %rcx, %rax
    movl %eax, %ecx
    movl $1, %edx
    shlq %cl, %rdx
    leaq -1(%rdx), %rsi
    shlq $4, %rsi
    movl $60, %edi
    subl %eax, %edi
    movq %rsi, 608(%r14)
    movq %rdi, 616(%r14)
    movq %rsi, 624(%r14)
    movq %rdi, 632(%r14)
    movq %rsi, 640(%r14)
    movq %rdi, 648(%r14)
    cmpq $21, %rax
    jbe entry_layout__im1
    movl $21, %eax
    movl %eax, %ecx
    movl $1, %edx
    shlq %cl, %rdx
    leaq -1(%rdx), %rsi
    shlq $4, %rsi
    movl $60, %edi
    subl %eax, %edi
    movq %rsi, 640(%r14)
    movq %rdi, 648(%r14)
entry_layout__im1:
    movq 640(%r14), %rax
    addq $16, %rax
    shrq %rax
    subq $32, %rax
    movq %rax, 3592(%r14)
    subq $32, %rax
    movq %rax, 3600(%r14)
    movabsq $536870912, %rax
    addq %r10, %rax
    movq %rax, 904(%r14)
    movabsq $553648128, %rax
    addq %r10, %rax
    movq %rax, 912(%r14)
    movabsq $570425344, %rax
    addq %r10, %rax
    movq %rax, 920(%r14)
    movq 640(%r14), %rax
    addq $16, %rax
    shrq %rax
    addq 920(%r14), %rax
    movq %rax, 3608(%r14)

    movabsq $8589934592, %rax
    addq %r10, %rax
    movq %rax, 888(%r14)
    movq $1, 552(%r14)
    movl $16777216, %eax
    movq %rax, 2152(%r14)
    movabsq $587202560, %rax
    addq %r10, %rax
    movq %rax, 928(%r14)
    movabsq $3145728, %rax
    addq %r10, %rax
    movq %rax, 384(%r14)
    movabsq $67108864, %rax
    addq %r10, %rax
    movq %rax, 544(%r14)
    movq %rax, 1392(%r14)
    movabsq $4194304, %rax
    addq %r10, %rax
    movq %rax, 1400(%r14)
    movabsq $20971520, %rax
    addq %r10, %rax
    movq %rax, 1448(%r14)

    movabsq $2147483648, %rax
    addq %r10, %rax
    movq %rax, 712(%r14)
    movq %rax, 672(%r14)
    movabsq $536871424, %rax
    shrq $3, %rax
    movq %rax, 720(%r14)

    movabsq $603979776, %rax
    addq %r10, %rax
    movq %rax, 680(%r14)
    movabsq $134217728, %rcx
    addq %rcx, %rax
    movq %rax, 688(%r14)

    movabsq $33554432, %rcx
    movq %rcx, 2168(%r14)
    movabsq $335544320, %rax
    addq %r10, %rax
    movq %rax, 744(%r14)
    addq %rcx, %rax
    movq %rax, 1224(%r14)
    movabsq $436207616, %rax
    addq %r10, %rax
    movq %rax, 752(%r14)
    movq %rax, 760(%r14)
    addq %rcx, %rax
    movq %rax, 768(%r14)
    movabsq $369098752, %rax
    addq %r10, %rax
    movq %rax, 776(%r14)
    movq %rax, 784(%r14)
    addq %rcx, %rax
    movq %rax, 792(%r14)
    movabsq $402653184, %rax
    addq %r10, %rax
    movq %rax, 800(%r14)
    movq %rax, 808(%r14)
    addq %rcx, %rax
    movq %rax, 816(%r14)
    movabsq $503316480, %rax
    addq %r10, %rax
    movq %rax, 824(%r14)
    movabsq $16777216, %rcx
    addq %rcx, %rax
    movq %rax, 832(%r14)
    movabsq $469762048, %rax
    addq %r10, %rax
    movq %rax, 1616(%r14)
    movabsq $33554432, %rcx
    movq %rcx, 2176(%r14)
    addq %rcx, %rax
    movq %rax, 1232(%r14)

    movabsq $1056964608, %rax
    addq %r10, %rax
    movq %rax, 936(%r14)
    movq %rax, 944(%r14)
    movabsq $16777216, %rcx
    addq %rcx, %rax
    movq %rax, 952(%r14)

    movabsq $738197504, %rax
    addq %r10, %rax
    movq %rax, 1080(%r14)
    movl $4194304, %eax
    movq %rax, 1096(%r14)
    movabsq $872415232, %rax
    addq %r10, %rax
    movq %rax, 1112(%r14)
    movl $4194304, %eax
    movq %rax, 1128(%r14)
    movabsq $905969664, %rax
    addq %r10, %rax
    movq %rax, 1192(%r14)
    movabsq $268435456, %rax
    addq %r10, %rax
    movq %rax, 840(%r14)

    movabsq $922746880, %rax
    addq %r10, %rax
    movq %rax, 1248(%r14)
    movabsq $134217728, %rcx
    addq %rax, %rcx
    movq %rcx, 1264(%r14)
    addq $8, %rax
    movq %rax, 1256(%r14)
    movq %rax, 1272(%r14)

    movabsq $2147483648, %rax
    addq %r10, %rax
    movq %rax, 1216(%r14)
    movabsq $1073741824, %rax
    addq %r10, %rax
    movabsq $1048576, %rcx
    addq %rcx, %rax
    movq %rax, 56(%r14)
    retq
.size entry_layout, .-entry_layout
