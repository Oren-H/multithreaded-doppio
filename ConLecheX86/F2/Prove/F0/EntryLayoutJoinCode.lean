import ConLecheX86.Prove.F0.LayoutSpec
import X86WP.Loop.Tactic
import ConLecheX86.Isa.Bits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.F2.Prove.F0.LayoutJoin

/-- The full path's block, from `entry_layout:` (499 instructions; the label `entry_layout__im0` inside). -/
def bF : Program := ⸨prog|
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
    movq %rax, 88(%r14)
    subq $3, 88(%r14)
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
    shrq $3, %r8
    subq %r8, %rdx
    shrq %r8
    subq %r8, %rdx
    movabsq $171798691840, %r9
    addq %r10, %r9
    movq %r9, 128(%r14)
    movq %rsi, 136(%r14)
    movq %rdx, 160(%r14)
    movq %rdx, 152(%r14)
    movq $0, 2064(%r14)
    movq %rsi, %r8
    shrq $2, %r8
    movq %r8, 2304(%r14)
    leaq 2(%rdi), %r8
    movq %r8, 2312(%r14)
    movq %rdx, 2320(%r14)
    movq %rdx, 144(%r14)
    movl $61440, 2360(%r14)
    movl $-2, 3652(%r14)
    movl $-40503, 3648(%r14)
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
    movq %rsi, %r8
    shrq $2, %r8
    movq %r8, 2328(%r14)
    addq $1, %r8
    movq %r8, 2336(%r14)
    movq %r8, 208(%r14)
    movq %rdx, 224(%r14)
    movq %rdx, 216(%r14)
    movq $0, 2072(%r14)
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
    movq %rsi, %r8
    shrq $2, %r8
    movq %r8, 2344(%r14)
    addq $1, %r8
    movq %r8, 2352(%r14)
    movq %r8, 272(%r14)
    movq %rdx, 288(%r14)
    movq %rdx, 280(%r14)
    movq $0, 2080(%r14)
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
    movq %rdi, 3704(%r14)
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
    movl $29, %ecx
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
    movabsq $10687086592, %rax
    addq %r10, %rax
    movq %rax, 1576(%r14)
    movabsq $10703863808, %rax
    addq %r10, %rax
    movq %rax, 3688(%r14)
    movq %r11, %rax
    shrq $8, %rax
    movl $1, %ecx
    shlq $16, %rcx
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
    movabsq $184683593728, %r9
    addq %r10, %r9
    movq %r9, 3864(%r14)
    movl $0, 3856(%r14)
    movl $1, 3860(%r14)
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
    shrq $6, %rax
    movq %rax, 3624(%r14)
    leaq 1(%rax,%rax), %rax
    movq %rax, 3616(%r14)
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
    movabsq $301989888, %r9
    addq %r10, %r9
    movq %r9, 3632(%r14)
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
    movabsq $197568495616, %rax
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
    movabsq $6174015488, %rax
    addq %r10, %rax
    movq %rax, 1216(%r14)
    movabsq $1056964608, %rax
    addq %r10, %rax
    movabsq $331776, %rcx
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
    movq $0, 4048(%r14)
    movq $0, 2184(%r14)
    retq⸩

/-- The small path's block, from `entry_layout__small:` (502 instructions; the label `entry_layout__im1` inside). -/
def bS : Program := ⸨prog|
entry_layout__small:
    movabsq $14159970304, %rcx
    cmpq %rcx, %rax
    jb cl_leave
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
    movl $134217728, %ecx
    movl $1258291200, %edi
    movl $536870912, %edx
    movabsq $4294967296, %rsi
    cmpq %rsi, %rax
    cmoveq %rsi, %rdi
    movl $2936012800, %esi
    cmpq %rsi, %rax
    cmovaeq %rdx, %rcx
    movq %rcx, 1072(%r14)
    leaq (%rcx,%rcx,2), %rdx
    shlq $2, %rdx
    movl $268435456, %esi
    movq %rsi, 2160(%r14)
    addq %rsi, %rdx
    shrq $2, %rdx
    subq %rdx, %rax
    cmpq %rdi, %rax
    cmovaq %rdi, %rax
    movq %rax, 80(%r14)
    movq %rax, 88(%r14)
    subq $3, 88(%r14)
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
    movl $29, %ecx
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
    shrq $3, %r8
    subq %r8, %rdx
    shrq %r8
    subq %r8, %rdx
    movq %rdx, %rcx
    subq %r8, %rcx
    movq %rcx, %r8
    shrq $2, %r8
    subq %r8, %rcx
    movabsq $4294967296, %r9
    addq %r10, %r9
    movq %r9, 128(%r14)
    movq %rsi, 136(%r14)
    movq %rdx, 160(%r14)
    movq %rdx, 152(%r14)
    movq %rdx, %r8
    subq %rcx, %r8
    movq %r8, 2064(%r14)
    movq %rsi, %r8
    shrq $2, %r8
    movq %r8, 2304(%r14)
    leaq 2(%rdi), %r8
    movq %r8, 2312(%r14)
    movq %rdx, 2320(%r14)
    movq %r11, %rcx
    shrq $5, %rcx
    addq $4194304, %rcx
    cmpq %rdx, %rcx
    cmovaq %rdx, %rcx
    movq %rcx, 144(%r14)
    movl $61440, 2360(%r14)
    movl $-2, 3652(%r14)
    movl $-40503, 3648(%r14)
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
    movq %r8, 2072(%r14)
    movq %rsi, %r8
    shrq $2, %r8
    movq %r8, 2328(%r14)
    addq $1, %r8
    movq %r8, 2336(%r14)
    movq %r11, %rcx
    shrq $8, %rcx
    movl $1, %eax
    shlq $22, %rax
    cmpq %rax, %rcx
    cmovbq %rax, %rcx
    cmpq %r8, %rcx
    cmovaq %r8, %rcx
    movq %rcx, 208(%r14)
    movq %rdx, 224(%r14)
    movq %rdx, 216(%r14)
    imulq $2425, %r11, %rax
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
    movabsq $3489660928, %r9
    addq %r10, %r9
    movq %r9, 256(%r14)
    movq %rsi, 264(%r14)
    movq %r8, 2080(%r14)
    movq %rsi, %r8
    shrq $2, %r8
    movq %r8, 2344(%r14)
    addq $1, %r8
    movq %r8, 2352(%r14)
    movq %r11, %rcx
    shrq $8, %rcx
    movl $1, %eax
    shlq $19, %rax
    cmpq %rax, %rcx
    cmovbq %rax, %rcx
    cmpq %r8, %rcx
    cmovaq %r8, %rcx
    movq %rcx, 272(%r14)
    movq %rdx, 288(%r14)
    movq %rdx, 280(%r14)
    imulq $2097, %r11, %rax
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
    movq %r11, %rcx
    shrq $5, %rcx
    movl $1, %eax
    shlq $21, %rax
    cmpq %rax, %rcx
    cmovbq %rax, %rcx
    bsrq %rcx, %rcx
    movl $61, %eax
    subl %ecx, %eax
    cmpq %rdi, %rax
    cmovbq %rdi, %rax
    movq %rax, 3704(%r14)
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
    movabsq $7549747200, %rax
    addq %r10, %rax
    movq %rax, 1576(%r14)
    movabsq $7516192768, %rax
    addq %r10, %rax
    movq %rax, 3688(%r14)
    movq %r11, %rax
    shrq $8, %rax
    movl $1, %ecx
    shlq $16, %rcx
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
    movabsq $7583301632, %rax
    addq %r10, %rax
    movq %rax, 3864(%r14)
    movl $0, 3856(%r14)
    movl $1, 3860(%r14)
    movl $2751463424, %eax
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
    shrq $6, %rax
    movq %rax, 3624(%r14)
    leaq 1(%rax,%rax), %rax
    movq %rax, 3616(%r14)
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
    movabsq $301989888, %rax
    addq %r10, %rax
    movq %rax, 3632(%r14)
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
    movabsq $6442450944, %rax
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
    movabsq $7383023616, %rax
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
    movabsq $2751463424, %rax
    addq %r10, %rax
    movq %rax, 1216(%r14)
    movabsq $1056964608, %rax
    addq %r10, %rax
    movl $331776, %ecx
    addq %rcx, %rax
    movq %rax, 56(%r14)
    xorl %ecx, %ecx
    movl 1072(%r14), %eax
    shrl $29, %eax
    imull $134217200, %eax, %eax
    movq 520(%r14), %rdx
    subq $16777216, %rdx
    shrq $33, %rdx
    cmovneq %rcx, %rax
    subq %rax, 1072(%r14)
    movq %rax, 4048(%r14)
    retq
    retq
    retq
    retq⸩

/-- The whole reading. -/
def code : Program := bF ++ bS

/-! ## The chunks of the full path -/

/-- 9 instructions. -/
def cPJ : Program := ⸨prog|
    movq 512(%r14), %r10
    movq 520(%r14), %r11
    movq 1208(%r14), %rax
    movabsq $283467841536, %rcx
    cmpq %rcx, %rax
    jb entry_layout__small
    movabsq $140737488355328, %rcx
    cmpq %rcx, %r11
    cmovaq %rcx, %r11⸩

/-- 9 instructions. -/
def c0 : Program := ⸨prog|
    movq $2, 72(%r14)
    movabsq $4294967296, %rax
    movq %rax, 80(%r14)
    movq %rax, 88(%r14)
    subq $3, 88(%r14)
    movq %rax, 2048(%r14)
    movq %rax, 2056(%r14)
    movq %rax, 2104(%r14)
    movq %rax, 2112(%r14)⸩

/-- 39 instructions. -/
def cA : Program := ⸨prog|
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
    shrq $3, %r8
    subq %r8, %rdx
    shrq %r8
    subq %r8, %rdx
    movabsq $171798691840, %r9
    addq %r10, %r9
    movq %r9, 128(%r14)
    movq %rsi, 136(%r14)
    movq %rdx, 160(%r14)
    movq %rdx, 152(%r14)
    movq $0, 2064(%r14)
    movq %rsi, %r8
    shrq $2, %r8
    movq %r8, 2304(%r14)
    leaq 2(%rdi), %r8
    movq %r8, 2312(%r14)
    movq %rdx, 2320(%r14)
    movq %rdx, 144(%r14)
    movl $61440, 2360(%r14)
    movl $-2, 3652(%r14)
    movl $-40503, 3648(%r14)⸩

/-- 35 instructions. -/
def cL : Program := ⸨prog|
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
    movq %rsi, %r8
    shrq $2, %r8
    movq %r8, 2328(%r14)
    addq $1, %r8
    movq %r8, 2336(%r14)
    movq %r8, 208(%r14)
    movq %rdx, 224(%r14)
    movq %rdx, 216(%r14)
    movq $0, 2072(%r14)⸩

/-- 35 instructions. -/
def cI : Program := ⸨prog|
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
    movq %rsi, %r8
    shrq $2, %r8
    movq %r8, 2344(%r14)
    addq $1, %r8
    movq %r8, 2352(%r14)
    movq %r8, 272(%r14)
    movq %rdx, 288(%r14)
    movq %rdx, 280(%r14)
    movq $0, 2080(%r14)⸩

/-- 29 instructions. -/
def cG : Program := ⸨prog|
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
    movq %rdi, 3704(%r14)
    movq %rdx, 352(%r14)
    movq %rdx, 2088(%r14)⸩

/-- 26 instructions. -/
def cX : Program := ⸨prog|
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
    movq %rdx, 584(%r14)⸩

/-- 28 instructions. -/
def cT2 : Program := ⸨prog|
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
    movq %rdx, 1528(%r14)⸩

/-- 31 instructions. -/
def cT1 : Program := ⸨prog|
    movq %r11, %rax
    shrq $7, %rax
    movl $1, %ecx
    shlq $26, %rcx
    cmpq %rcx, %rax
    cmovbq %rcx, %rax
    decq %rax
    bsrq %rax, %rax
    incq %rax
    movl $29, %ecx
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
    movabsq $10687086592, %rax
    addq %r10, %rax
    movq %rax, 1576(%r14)
    movabsq $10703863808, %rax
    addq %r10, %rax
    movq %rax, 3688(%r14)⸩

/-- 29 instructions: the pairs' second home's three words stand before the pairs' three. -/
def cR : Program := ⸨prog|
    movq %r11, %rax
    shrq $8, %rax
    movl $1, %ecx
    shlq $16, %rcx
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
    movabsq $184683593728, %r9
    addq %r10, %r9
    movq %r9, 3864(%r14)
    movl $0, 3856(%r14)
    movl $1, 3860(%r14)
    movabsq $10737418240, %r9
    addq %r10, %r9
    movq %r9, 896(%r14)
    movq %rsi, 592(%r14)
    movq %rdi, 600(%r14)⸩

/-- 28 instructions. -/
def cM : Program := ⸨prog|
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
    movq %r9, 1488(%r14)⸩

/-- 25 instructions. -/
def cS : Program := ⸨prog|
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
    movq %rdi, 648(%r14)⸩

/-- The INST table's clamp to `IM_LOG16` (12 instructions): `rax` is the side tables' log. -/
def cJ : Program := ⸨prog|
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
    movq %rdi, 648(%r14)⸩

/-- The two tables' masks from the INST mask, and the numbers of their places less 1 (the label and 11 instructions). -/
def cH : Program := ⸨prog|
entry_layout__im0:
    movq 640(%r14), %rax
    addq $16, %rax
    shrq %rax
    subq $32, %rax
    movq %rax, 3592(%r14)
    subq $32, %rax
    movq %rax, 3600(%r14)
    shrq $6, %rax
    movq %rax, 3624(%r14)
    leaq 1(%rax,%rax), %rax
    movq %rax, 3616(%r14)⸩

/-- RULET's, LEQV's and INST's bases, the second table's base and the level memo's base (17 instructions). -/
def cZ0 : Program := ⸨prog|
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
    movabsq $301989888, %r9
    addq %r10, %r9
    movq %r9, 3632(%r14)⸩

/-- The INST block of the full path: the side words, the clamp, the masks, the bases (62 instructions, one label). -/
def cSJ : Program := cS ++ (cJ ++ (cH ++ cZ0))

/-- 33 instructions. -/
def cZ1 : Program := ⸨prog|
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
    movabsq $197568495616, %rax
    addq %r10, %rax
    movq %rax, 680(%r14)
    movabsq $2147483648, %rcx
    addq %rcx, %rax
    movq %rax, 688(%r14)⸩

/-- 36 instructions. -/
def cZ2 : Program := ⸨prog|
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
    movq %rax, 1232(%r14)⸩

/-- 54 instructions. -/
def cZ3 : Program := ⸨prog|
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
    movabsq $6174015488, %rax
    addq %r10, %rax
    movq %rax, 1216(%r14)
    movabsq $1056964608, %rax
    addq %r10, %rax
    movabsq $331776, %rcx
    addq %rcx, %rax
    movq %rax, 56(%r14)⸩

/-- 16 instructions. -/
def cN : Program := ⸨prog|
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
    movq $0, 4048(%r14)
    movq $0, 2184(%r14)⸩

/-! ## The chunks of the small path -/

/-- 6 instructions. -/
def sP : Program := ⸨prog|
    movabsq $14159970304, %rcx
    cmpq %rcx, %rax
    jb cl_leave
    movabsq $140737488355328, %rcx
    cmpq %rcx, %r11
    cmovaq %rcx, %r11⸩

/-- 42 instructions. -/
def sB : Program := ⸨prog|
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
    movl $134217728, %ecx
    movl $1258291200, %edi
    movl $536870912, %edx
    movabsq $4294967296, %rsi
    cmpq %rsi, %rax
    cmoveq %rsi, %rdi
    movl $2936012800, %esi
    cmpq %rsi, %rax
    cmovaeq %rdx, %rcx
    movq %rcx, 1072(%r14)
    leaq (%rcx,%rcx,2), %rdx
    shlq $2, %rdx
    movl $268435456, %esi
    movq %rsi, 2160(%r14)
    addq %rsi, %rdx
    shrq $2, %rdx
    subq %rdx, %rax
    cmpq %rdi, %rax
    cmovaq %rdi, %rax
    movq %rax, 80(%r14)
    movq %rax, 88(%r14)
    subq $3, 88(%r14)
    leaq (%r9,%rax,4), %rdi
    movq %rdi, 1024(%r14)
    leaq (%rdi,%rcx,4), %rdi
    movq %rdi, 1032(%r14)
    leaq (%rdi,%rcx,4), %rdi
    movq %rdi, 1040(%r14)
    leaq (%rdi,%rcx,4), %rdi
    movq %rdi, 1608(%r14)⸩

/-- 7 instructions. -/
def s0 : Program := ⸨prog|
    movq $2, 72(%r14)
    movabsq $4294967296, %rax
    movq %rax, 2048(%r14)
    movq %rax, 2056(%r14)
    movq %rax, 2104(%r14)
    movq %rax, 2112(%r14)
    movq $1, 2184(%r14)⸩

/-- 43 instructions. -/
def sA : Program := ⸨prog|
    imulq $45875, %r11, %rax
    shrq $16, %rax
    movl $1, %ecx
    shlq $28, %rcx
    cmpq %rcx, %rax
    cmovbq %rcx, %rax
    decq %rax
    bsrq %rax, %rax
    incq %rax
    movl $29, %ecx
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
    shrq $3, %r8
    subq %r8, %rdx
    shrq %r8
    subq %r8, %rdx
    movq %rdx, %rcx
    subq %r8, %rcx
    movq %rcx, %r8
    shrq $2, %r8
    subq %r8, %rcx
    movabsq $4294967296, %r9
    addq %r10, %r9
    movq %r9, 128(%r14)
    movq %rsi, 136(%r14)
    movq %rdx, 160(%r14)
    movq %rdx, 152(%r14)
    movq %rdx, %r8
    subq %rcx, %r8
    movq %r8, 2064(%r14)
    movq %rsi, %r8
    shrq $2, %r8
    movq %r8, 2304(%r14)
    leaq 2(%rdi), %r8
    movq %r8, 2312(%r14)
    movq %rdx, 2320(%r14)
    movq %r11, %rcx
    shrq $5, %rcx
    addq $4194304, %rcx
    cmpq %rdx, %rcx
    cmovaq %rdx, %rcx
    movq %rcx, 144(%r14)
    movl $61440, 2360(%r14)
    movl $-2, 3652(%r14)
    movl $-40503, 3648(%r14)⸩

/-- 39 instructions. -/
def sL : Program := ⸨prog|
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
    movq %r8, 2072(%r14)
    movq %rsi, %r8
    shrq $2, %r8
    movq %r8, 2328(%r14)
    addq $1, %r8
    movq %r8, 2336(%r14)
    movq %r11, %rcx
    shrq $8, %rcx
    movl $1, %eax
    shlq $22, %rax
    cmpq %rax, %rcx
    cmovbq %rax, %rcx
    cmpq %r8, %rcx
    cmovaq %r8, %rcx
    movq %rcx, 208(%r14)
    movq %rdx, 224(%r14)
    movq %rdx, 216(%r14)⸩

/-- 39 instructions. -/
def sI : Program := ⸨prog|
    imulq $2425, %r11, %rax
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
    movabsq $3489660928, %r9
    addq %r10, %r9
    movq %r9, 256(%r14)
    movq %rsi, 264(%r14)
    movq %r8, 2080(%r14)
    movq %rsi, %r8
    shrq $2, %r8
    movq %r8, 2344(%r14)
    addq $1, %r8
    movq %r8, 2352(%r14)
    movq %r11, %rcx
    shrq $8, %rcx
    movl $1, %eax
    shlq $19, %rax
    cmpq %rax, %rcx
    cmovbq %rax, %rcx
    cmpq %r8, %rcx
    cmovaq %r8, %rcx
    movq %rcx, 272(%r14)
    movq %rdx, 288(%r14)
    movq %rdx, 280(%r14)⸩

/-- 33 instructions. -/
def sG : Program := ⸨prog|
    imulq $2097, %r11, %rax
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
    movq %r11, %rcx
    shrq $5, %rcx
    movl $1, %eax
    shlq $21, %rax
    cmpq %rax, %rcx
    cmovbq %rax, %rcx
    bsrq %rcx, %rcx
    movl $61, %eax
    subl %ecx, %eax
    cmpq %rdi, %rax
    cmovbq %rdi, %rax
    movq %rax, 3704(%r14)⸩

/-- 26 instructions. -/
def sX : Program := ⸨prog|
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
    movq %rdx, 584(%r14)⸩

/-- 15 instructions. -/
def sT2 : Program := ⸨prog|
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
    movq %rdx, 1528(%r14)⸩

/-- 18 instructions. -/
def sT1 : Program := ⸨prog|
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
    movabsq $7549747200, %rax
    addq %r10, %rax
    movq %rax, 1576(%r14)
    movabsq $7516192768, %rax
    addq %r10, %rax
    movq %rax, 3688(%r14)⸩

/-- 29 instructions: the pairs' second home's three words stand before the pairs' three. -/
def sR : Program := ⸨prog|
    movq %r11, %rax
    shrq $8, %rax
    movl $1, %ecx
    shlq $16, %rcx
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
    movabsq $7583301632, %rax
    addq %r10, %rax
    movq %rax, 3864(%r14)
    movl $0, 3856(%r14)
    movl $1, 3860(%r14)
    movl $2751463424, %eax
    addq %r10, %rax
    movq %rax, 896(%r14)
    movq %rsi, 592(%r14)
    movq %rdi, 600(%r14)⸩

/-- 28 instructions. -/
def sM : Program := ⸨prog|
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
    movq %r9, 1488(%r14)⸩

/-- 25 instructions. -/
def sS : Program := ⸨prog|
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
    movq %rdi, 648(%r14)⸩

/-- The INST table's clamp to `IM_LOG16` (12 instructions): `rax` is the side tables' log. -/
def sJ : Program := ⸨prog|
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
    movq %rdi, 648(%r14)⸩

/-- The two tables' masks from the INST mask, and the numbers of their places less 1 (the label and 11 instructions). -/
def sH : Program := ⸨prog|
entry_layout__im1:
    movq 640(%r14), %rax
    addq $16, %rax
    shrq %rax
    subq $32, %rax
    movq %rax, 3592(%r14)
    subq $32, %rax
    movq %rax, 3600(%r14)
    shrq $6, %rax
    movq %rax, 3624(%r14)
    leaq 1(%rax,%rax), %rax
    movq %rax, 3616(%r14)⸩

/-- RULET's, LEQV's and INST's bases, the second table's base and the level memo's base (17 instructions). -/
def sZ0 : Program := ⸨prog|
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
    movabsq $301989888, %rax
    addq %r10, %rax
    movq %rax, 3632(%r14)⸩

/-- The INST block of the small path: the side words, the clamp, the masks, the bases (62 instructions, one label). -/
def sSJ : Program := sS ++ (sJ ++ (sH ++ sZ0))

/-- 35 instructions. -/
def sZ1 : Program := ⸨prog|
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
    movabsq $6442450944, %rax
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
    movq %rax, 688(%r14)⸩

/-- 38 instructions. -/
def sZ2 : Program := ⸨prog|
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
    movq %rax, 1232(%r14)⸩

/-- 40 instructions. -/
def sZ3 : Program := ⸨prog|
    movabsq $7383023616, %rax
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
    movabsq $2751463424, %rax
    addq %r10, %rax
    movq %rax, 1216(%r14)
    movabsq $1056964608, %rax
    addq %r10, %rax
    movl $331776, %ecx
    addq %rcx, %rax
    movq %rax, 56(%r14)⸩

/-- The bound of the expressions' masks, by the maps' size and the file's length, and the id maps' word less by it (10 instructions). -/
def sW : Program := ⸨prog|
    xorl %ecx, %ecx
    movl 1072(%r14), %eax
    shrl $29, %eax
    imull $134217200, %eax, %eax
    movq 520(%r14), %rdx
    subq $16777216, %rdx
    shrq $33, %rdx
    cmovneq %rcx, %rax
    subq %rax, 1072(%r14)
    movq %rax, 4048(%r14)⸩

/-- `retq`. -/
def cRet : Program := ⸨prog|
    retq⸩

def sRet : Program := ⸨prog|
    retq
    retq
    retq
    retq⸩

/-- The full block up to the clamp's end (`preF`), and from the label `entry_layout__im0` on (`tailF`). -/
def preF : Program := (⸨prog| entry_layout:⸩) ++ (cPJ ++ (c0 ++ (cA ++ (cL ++ (cI ++ (cG ++ (cX ++ (cT2 ++ (cT1 ++ (cR ++ (cM ++ (cS ++ cJ))))))))))))
def tailF : Program := (cH ++ cZ0) ++ (cZ1 ++ (cZ2 ++ (cZ3 ++ (cN ++ cRet))))

set_option maxRecDepth 100000 in
theorem bF_im : bF = preF ++ tailF := by rfl

/-- The small block up to the clamp's end (`preS`), and from the label `entry_layout__im1` on (`tailS`). -/
def preS : Program := (⸨prog| entry_layout__small:⸩) ++ (sP ++ (sB ++ (s0 ++ (sA ++ (sL ++ (sI ++ (sG ++ (sX ++ (sT2 ++ (sT1 ++ (sR ++ (sM ++ (sS ++ sJ)))))))))))))
def tailS : Program := (sH ++ sZ0) ++ (sZ1 ++ (sZ2 ++ (sZ3 ++ (sW ++ sRet))))

set_option maxRecDepth 100000 in
theorem bS_im : bS = preS ++ tailS := by rfl

end ConLecheX86.F2.Prove.F0.LayoutJoin
