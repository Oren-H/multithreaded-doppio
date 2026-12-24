# @function pg_line
        .text
        .globl  pg_line
        .type   pg_line, @function
pg_line:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $40, %rsp
        movq    %rdi, %rbx
        movl    %esi, %r12d
        andl    $1, %r12d
        shll    $8, %r12d
        xorl    %r13d, %r13d
pg_line__zero:
        leaq    1280(%r14), %rsi
        xorl    %eax, %eax
        movq    %rax, 0(%rsi)
        movq    %rax, 8(%rsi)
        movq    %rax, 16(%rsi)
        movq    %rax, 24(%rsi)
        movq    %rax, 32(%rsi)
        movq    %rax, 40(%rsi)
        movq    %rax, 48(%rsi)
        movq    %rax, 56(%rsi)
        movq    %rax, 64(%rsi)
        movq    %rax, 72(%rsi)
        movq    %rax, 80(%rsi)
        movq    %rax, 88(%rsi)
        movq    752(%r14), %rax
        movq    %rax, 760(%r14)
        testl   %r13d, %r13d
        jne     pg_line__general
        testl   %r12d, %r12d
        jne     pg_line__general
        leaq    1280(%r14), %rbp
        cmpl    $1852383867, (%rbx)
        je      pg_line__t_in
        movabsq $2482736212740350587, %rcx
        cmpq    %rcx, (%rbx)
        je      pg_line__t_const
        movabsq $8879447468613575291, %rcx
        cmpq    %rcx, (%rbx)
        je      pg_line__t_thm
        movabsq $8879447438497423995, %rcx
        cmpq    %rcx, (%rbx)
        je      pg_line__t_def
        cmpl    $1701388923, (%rbx)
        je      pg_line__t_ie
        jmp     pg_line__general
pg_line__t_in:
        cmpw    $14882, 4(%rbx)
        jne     pg_line__general
        cmpb    $48, 6(%rbx)
        jb      pg_line__general
        leaq    6(%rbx), %rdi
        movl    $257, %esi
        callq   ps_id
        movq    %rax, 8(%rbp)
        movabsq $8879447490289672748, %rcx
        cmpq    %rcx, (%rdx)
        jne     pg_line__t_num
        cmpl    $1701998626, 8(%rdx)
        jne     pg_line__rezero
        cmpw    $14882, 12(%rdx)
        jne     pg_line__rezero
        cmpb    $48, 14(%rdx)
        jb      pg_line__rezero
        leaq    14(%rdx), %rdi
        movl    $1, %esi
        callq   ps_id
        movq    %rax, 16(%rbp)
        movabsq $2466321620914086444, %rcx
        cmpq    %rcx, (%rdx)
        jne     pg_line__rezero
        leaq    8(%rdx), %rdi
        leaq    24(%rbp), %rsi
        callq   ps_str
        cmpw    $32125, (%rdx)
        jne     pg_line__rezero
        leaq    1(%rdx), %rbx
        movq    $1, 0(%rbp)
        orl     $1, %r12d
        cmpb    $10, 1(%rbx)
        jne     pg_line__end
        leaq    2(%rbx), %rdx
        movq    %rdx, 16(%rsp)
        movq    8(%rbp), %rdi
        movq    24(%rbp), %rdx
        movq    32(%rbp), %rcx
        movq    16(%rbp), %rsi
        callq   pa_nstr
        jmp     pg_line__ret
pg_line__t_num:
        movabsq $8879447468831285804, %rcx
        cmpq    %rcx, (%rdx)
        jne     pg_line__rezero
        cmpl    $975333666, 8(%rdx)
        jne     pg_line__rezero
        cmpb    $48, 12(%rdx)
        jb      pg_line__rezero
        leaq    12(%rdx), %rdi
        callq   ps_nat
        movq    %rax, 24(%rbp)
        cmpl    $1919951404, (%rdx)
        jne     pg_line__rezero
        cmpl    $975332722, 3(%rdx)
        jne     pg_line__rezero
        cmpb    $48, 7(%rdx)
        jb      pg_line__rezero
        leaq    7(%rdx), %rdi
        movl    $1, %esi
        callq   ps_id
        movq    %rax, 16(%rbp)
        cmpw    $32125, (%rdx)
        jne     pg_line__rezero
        leaq    1(%rdx), %rbx
        movq    $2, 0(%rbp)
        orl     $1, %r12d
        cmpb    $10, 1(%rbx)
        jne     pg_line__end
        leaq    2(%rbx), %rdx
        movq    %rdx, 16(%rsp)
        movq    8(%rbp), %rdi
        movq    24(%rbp), %rdx
        movq    16(%rbp), %rsi
        callq   pa_nnum
        jmp     pg_line__ret
pg_line__t_const:
        movabsq $2478507435164334906, %rcx
        cmpq    %rcx, 8(%rbx)
        jne     pg_line__general
        cmpb    $58, 16(%rbx)
        jne     pg_line__general
        cmpb    $48, 17(%rbx)
        jb      pg_line__general
        leaq    17(%rbx), %rdi
        movl    $1, %esi
        callq   ps_id
        movq    %rax, 16(%rbp)
        cmpl    $1937056300, (%rdx)
        jne     pg_line__rezero
        cmpw    $14882, 4(%rdx)
        jne     pg_line__rezero
        cmpb    $91, 6(%rdx)
        jne     pg_line__rezero
        leaq    6(%rdx), %rdi
        leaq    24(%rbp), %rsi
        movq    64(%r14), %rax
        movq    %rax, 32(%rsp)
        movl    $2, %edx
        callq   pi_natlist
        cmpl    $1763847293, (%rdx)
        jne     pg_line__rezero_f
        cmpw    $8805, 4(%rdx)
        jne     pg_line__rezero_f
        cmpb    $58, 6(%rdx)
        jne     pg_line__rezero_f
        cmpb    $48, 7(%rdx)
        jb      pg_line__rezero_f
        leaq    7(%rdx), %rdi
        movl    $259, %esi
        callq   ps_id
        cmpb    $125, (%rdx)
        jne     pg_line__rezero_f
        movq    %rax, 8(%rbp)
        movq    %rdx, %rbx
        movq    $9, 0(%rbp)
        orl     $3, %r12d
        cmpb    $10, 1(%rbx)
        jne     pg_line__end
        leaq    2(%rbx), %rdx
        movq    %rdx, 16(%rsp)
        movq    8(%rbp), %rdi
        movq    24(%rbp), %rdx
        movq    32(%rbp), %rcx
        movq    16(%rbp), %rsi
        callq   pa_const
        jmp     pg_line__ret
pg_line__t_thm:
        cmpl    $1819042082, 8(%rbx)
        jne     pg_line__general
        cmpw    $14882, 12(%rbx)
        jne     pg_line__general
        cmpb    $91, 14(%rbx)
        jne     pg_line__general
        leaq    14(%rbx), %rdi
        movq    %rsp, %rsi
        movq    64(%r14), %rax
        movq    %rax, 32(%rsp)
        movl    $1, %edx
        callq   pi_natlist
        movq    (%rsp), %rax
        movq    %rax, 760(%r14)
        movabsq $5795118379701117484, %rcx
        cmpq    %rcx, (%rdx)
        jne     pg_line__rezero_f
        movabsq $4189037517031498064, %rcx
        cmpq    %rcx, 7(%rdx)
        jne     pg_line__rezero_f
        cmpb    $91, 15(%rdx)
        jne     pg_line__rezero_f
        leaq    15(%rdx), %rdi
        leaq    24(%rbp), %rsi
        movl    $1, %edx
        callq   pi_natlist
        movabsq $4189022123868430892, %rcx
        cmpq    %rcx, (%rdx)
        jne     pg_line__rezero_f
        cmpb    $48, 8(%rdx)
        jb      pg_line__rezero_f
        leaq    8(%rdx), %rdi
        movl    $1, %esi
        callq   ps_id
        movq    %rax, 16(%rbp)
        movabsq $4189022137156379180, %rcx
        cmpq    %rcx, (%rdx)
        jne     pg_line__rezero_f
        cmpb    $48, 8(%rdx)
        jb      pg_line__rezero_f
        leaq    8(%rdx), %rdi
        movl    $3, %esi
        callq   ps_id
        movq    %rax, 40(%rbp)
        movabsq $2478516278289375788, %rcx
        cmpq    %rcx, (%rdx)
        jne     pg_line__rezero_f
        cmpb    $58, 8(%rdx)
        jne     pg_line__rezero_f
        cmpb    $48, 9(%rdx)
        jb      pg_line__rezero_f
        leaq    9(%rdx), %rdi
        movl    $3, %esi
        callq   ps_id
        movq    %rax, 48(%rbp)
        cmpw    $32125, (%rdx)
        jne     pg_line__rezero_f
        leaq    1(%rdx), %rbx
        movq    $19, 0(%rbp)
        jmp     pg_line__end
pg_line__t_def:
        cmpl    $1819042082, 8(%rbx)
        jne     pg_line__general
        cmpw    $14882, 12(%rbx)
        jne     pg_line__general
        cmpb    $91, 14(%rbx)
        jne     pg_line__general
        leaq    14(%rbx), %rdi
        movq    %rsp, %rsi
        movq    64(%r14), %rax
        movq    %rax, 32(%rsp)
        movl    $1, %edx
        callq   pi_natlist
        movq    (%rsp), %rax
        movq    %rax, 760(%r14)
        movabsq $2482455837174932012, %rcx
        cmpq    %rcx, (%rdx)
        jne     pg_line__rezero_f
        cmpb    $58, 8(%rdx)
        jne     pg_line__rezero_f
        movabsq $2478516299763838754, %rcx
        cmpq    %rcx, 9(%rdx)
        je      pg_line__t_def_hs
        movabsq $2483283786492698914, %rcx
        cmpq    %rcx, 9(%rdx)
        jne     pg_line__t_def_hr
        movq    $1, 56(%rbp)
pg_line__t_def_hs:
        addq    $17, %rdx
        jmp     pg_line__t_def_lp
pg_line__t_def_hr:
        movabsq $7020115006107820667, %rcx
        cmpq    %rcx, 9(%rdx)
        jne     pg_line__rezero_f
        cmpl    $975336033, 16(%rdx)
        jne     pg_line__rezero_f
        cmpb    $48, 20(%rdx)
        jb      pg_line__rezero_f
        leaq    20(%rdx), %rdi
        callq   ps_nat
        movq    %rax, 64(%rbp)
        movq    $2, 56(%rbp)
        cmpb    $125, (%rdx)
        jne     pg_line__rezero_f
        addq    $1, %rdx
pg_line__t_def_lp:
        movabsq $5795118379701117484, %rcx
        cmpq    %rcx, (%rdx)
        jne     pg_line__rezero_f
        movabsq $4189037517031498064, %rcx
        cmpq    %rcx, 7(%rdx)
        jne     pg_line__rezero_f
        cmpb    $91, 15(%rdx)
        jne     pg_line__rezero_f
        leaq    15(%rdx), %rdi
        leaq    24(%rbp), %rsi
        movl    $1, %edx
        callq   pi_natlist
        movabsq $4189022123868430892, %rcx
        cmpq    %rcx, (%rdx)
        jne     pg_line__rezero_f
        cmpb    $48, 8(%rdx)
        jb      pg_line__rezero_f
        leaq    8(%rdx), %rdi
        movl    $1, %esi
        callq   ps_id
        movq    %rax, 16(%rbp)
        movabsq $8751731466283721260, %rcx
        cmpq    %rcx, (%rdx)
        jne     pg_line__rezero_f
        cmpl    $574235257, 7(%rdx)
        jne     pg_line__rezero_f
        leaq    11(%rdx), %rdi
        leaq    72(%rbp), %rsi
        callq   ps_str
        movabsq $4189022137156379180, %rcx
        cmpq    %rcx, (%rdx)
        jne     pg_line__rezero_f
        cmpb    $48, 8(%rdx)
        jb      pg_line__rezero_f
        leaq    8(%rdx), %rdi
        movl    $3, %esi
        callq   ps_id
        movq    %rax, 40(%rbp)
        movabsq $2478516278289375788, %rcx
        cmpq    %rcx, (%rdx)
        jne     pg_line__rezero_f
        cmpb    $58, 8(%rdx)
        jne     pg_line__rezero_f
        cmpb    $48, 9(%rdx)
        jb      pg_line__rezero_f
        leaq    9(%rdx), %rdi
        movl    $3, %esi
        callq   ps_id
        movq    %rax, 48(%rbp)
        cmpw    $32125, (%rdx)
        jne     pg_line__rezero_f
        leaq    1(%rdx), %rbx
        movq    $18, 0(%rbp)
        jmp     pg_line__end
pg_line__t_ie:
        cmpw    $14882, 4(%rbx)
        jne     pg_line__general
        cmpb    $48, 6(%rbx)
        jb      pg_line__general
        leaq    6(%rbx), %rdi
        movl    $259, %esi
        callq   ps_id
        movq    %rax, 8(%rbp)
        movabsq $4188986969628090924, %rcx
        cmpq    %rcx, (%rdx)
        jne     pg_line__rezero
        movabsq $4189044075680375419, %rcx
        cmpq    %rcx, 8(%rdx)
        jne     pg_line__rezero
        cmpb    $48, 16(%rdx)
        jb      pg_line__rezero
        leaq    16(%rdx), %rdi
        movl    $3, %esi
        callq   ps_id
        movq    %rax, 40(%rbp)
        movabsq $4189022123868430892, %rcx
        cmpq    %rcx, (%rdx)
        jne     pg_line__rezero
        cmpb    $48, 8(%rdx)
        jb      pg_line__rezero
        leaq    8(%rdx), %rdi
        movl    $1, %esi
        callq   ps_id
        movq    %rax, 16(%rbp)
        movabsq $8098989930374373932, %rcx
        cmpq    %rcx, (%rdx)
        jne     pg_line__rezero
        cmpw    $14882, 8(%rdx)
        jne     pg_line__rezero
        cmpb    $33, 10(%rdx)
        jb      pg_line__rezero
        leaq    10(%rdx), %rdi
        callq   pi_bool
        movq    %rax, 48(%rbp)
        movabsq $4189022137156379180, %rcx
        cmpq    %rcx, (%rdx)
        jne     pg_line__rezero
        cmpb    $48, 8(%rdx)
        jb      pg_line__rezero
        leaq    8(%rdx), %rdi
        movl    $3, %esi
        callq   ps_id
        movq    %rax, 24(%rbp)
        movabsq $2478516278289375788, %rcx
        cmpq    %rcx, (%rdx)
        jne     pg_line__rezero
        cmpb    $58, 8(%rdx)
        jne     pg_line__rezero
        cmpb    $48, 9(%rdx)
        jb      pg_line__rezero
        leaq    9(%rdx), %rdi
        movl    $3, %esi
        callq   ps_id
        movq    %rax, 32(%rbp)
        cmpw    $32125, (%rdx)
        jne     pg_line__rezero
        leaq    1(%rdx), %rbx
        movq    $13, 0(%rbp)
        orl     $3, %r12d
        jmp     pg_line__end
pg_line__rezero_f:
        movq    32(%rsp), %rax
        movq    %rax, 64(%r14)
pg_line__rezero:
        movl    $1, %r13d
        jmp     pg_line__zero
pg_line__general:
        movq    %rbx, %rdi
        callq   ps_skip_ws
        cmpb    $123, (%rdx)
        jne     cl_reject
        leaq    1(%rdx), %rdi
        callq   ps_skip_ws
        movq    %rdx, %rbx
pg_line__member:
        movq    %rbx, %rdi
        leaq    pg_line__keys(%rip), %rsi
        movl    $27, %edx
        callq   pi_key
        movq    %rdx, %rbx
        shlq    $5, %rax
        leaq    pg_line__keys(%rip), %rbp
        addq    %rax, %rbp
        movq    %rbx, %rdi
        callq   ps_skip_ws
        cmpb    $58, (%rdx)
        jne     cl_reject
        leaq    1(%rdx), %rdi
        callq   ps_skip_ws
        movq    %rdx, %rbx
        movl    16(%rbp), %eax
        movl    20(%rbp), %ecx
        cmpl    $1, %eax
        jne     pg_line__payload
        testl   $3, %r12d
        jne     cl_reject
        orl     %ecx, %r12d
        movq    %rbx, %rdi
        leal    256(%rcx), %esi
        callq   ps_id
        leaq    1280(%r14), %rsi
        movq    %rax, 8(%rsi)
        jmp     pg_line__rdx
pg_line__payload:
        leaq    1280(%r14), %rsi
        cmpq    $0, 0(%rsi)
        jne     cl_reject
        movq    %rcx, 0(%rsi)
        movq    %rbx, %rdi
        cmpl    $4, %eax
        je      pg_line__obj
        cmpl    $2, %eax
        je      pg_line__nat
        cmpl    $3, %eax
        je      pg_line__pair
        cmpl    $5, %eax
        je      pg_line__qnat
        cmpl    $6, %eax
        je      pg_line__strv
        cmpl    $7, %eax
        je      pg_line__ind
        cmpl    $9, %eax
        je      pg_line__bytev
        cmpb    $123, (%rdi)
        jne     cl_reject
        callq   pg_meta
        jmp     pg_line__rdx
pg_line__ind:
        callq   pg_ind
        jmp     pg_line__rdx
pg_line__nat:
        movl    28(%rbp), %esi
        testl   %esi, %esi
        je      pg_line__num
        callq   ps_id
        jmp     pg_line__numd
pg_line__num:
        callq   ps_nat
pg_line__numd:
        leaq    1280(%r14), %rsi
        movq    %rax, 16(%rsi)
        jmp     pg_line__rdx
pg_line__pair:
        movq    %rsp, %rsi
        movl    $2, %edx
        callq   pi_natlist
        cmpq    $2, 8(%rsp)
        jne     cl_reject
        movq    (%rsp), %rax
        leaq    1280(%r14), %rsi
        movq    (%rax), %rcx
        movq    %rcx, 16(%rsi)
        movq    8(%rax), %rcx
        movq    %rcx, 24(%rsi)
        movq    %rax, 760(%r14)
        jmp     pg_line__rdx
pg_line__qnat:
        cmpb    $34, (%rdi)
        jne     cl_reject
        addq    $1, %rdi
        leaq    1280(%r14), %rsi
        addq    $16, %rsi
        callq   ps_str
        testq   %rax, %rax
        je      cl_reject
        leaq    1280(%r14), %rsi
        movq    16(%rsi), %rcx
pg_line__qdig:
        movzbl  (%rcx), %r8d
        subl    $48, %r8d
        cmpl    $9, %r8d
        ja      cl_reject
        addq    $1, %rcx
        subq    $1, %rax
        jne     pg_line__qdig
        jmp     pg_line__rdx
pg_line__bytev:
        cmpb    $34, (%rdi)
        jne     cl_reject
        addq    $1, %rdi
        leaq    1280(%r14), %rsi
        addq    $16, %rsi
        callq   ps_hex
        jmp     pg_line__rdx
pg_line__strv:
        cmpb    $34, (%rdi)
        jne     cl_reject
        addq    $1, %rdi
        leaq    1280(%r14), %rsi
        addq    $16, %rsi
        callq   ps_str
pg_line__rdx:
        movq    %rdx, %rbx
pg_line__after:
        movq    %rbx, %rdi
        callq   ps_skip_ws
        movq    %rdx, %rbx
        cmpb    $44, (%rbx)
        jne     pg_line__end
        leaq    1(%rbx), %rdi
        callq   ps_skip_ws
        movq    %rdx, %rbx
        jmp     pg_line__member
pg_line__obj:
        movl    24(%rbp), %eax
        leaq    pg_line__desc(%rip), %rbp
        addq    %rax, %rbp
        cmpb    $123, (%rdi)
        jne     cl_reject
        addq    $1, %rdi
        callq   ps_skip_ws
        movq    %rdx, %rbx
        xorl    %r13d, %r13d
pg_line__omem:
        movq    %rbx, %rdi
        leaq    16(%rbp), %rsi
        movl    (%rbp), %edx
        callq   pi_key
        movq    %rdx, %rbx
        shlq    $5, %rax
        leaq    16(%rbp,%rax), %rax
        movq    %rax, 16(%rsp)
        movl    16(%rax), %ecx
        testl   %ecx, %r13d
        jne     cl_reject
        orl     %ecx, %r13d
        movq    %rbx, %rdi
        callq   ps_skip_ws
        cmpb    $58, (%rdx)
        jne     cl_reject
        leaq    1(%rdx), %rdi
        callq   ps_skip_ws
        movq    %rdx, %rdi
        movq    16(%rsp), %rax
        movl    24(%rax), %esi
        leaq    1280(%r14), %rcx
        addq    %rcx, %rsi
        movl    28(%rax), %edx
        movl    20(%rax), %eax
        cmpl    $1, %eax
        je      pg_line__onat
        cmpl    $2, %eax
        je      pg_line__obool
        cmpl    $3, %eax
        je      pg_line__olist
        cmpl    $4, %eax
        je      pg_line__ostr
        cmpl    $5, %eax
        je      pg_line__obinfo
        cmpl    $6, %eax
        je      pg_line__ohints
        movq    %rsp, %rsi
        callq   pi_natlist
        movq    (%rsp), %rax
        movq    %rax, 760(%r14)
        jmp     pg_line__oafter
pg_line__onat:
        movl    %edx, %esi
        testl   %edx, %edx
        je      pg_line__onum
        callq   ps_id
        jmp     pg_line__ostore
pg_line__onum:
        callq   ps_nat
        jmp     pg_line__ostore
pg_line__obool:
        callq   pi_bool
        jmp     pg_line__ostore
pg_line__obinfo:
        cmpb    $34, (%rdi)
        jne     cl_reject
        movq    %rdi, %rbx
        addq    $1, %rdi
        movq    %rsp, %rsi
        callq   ps_str
        movq    %rbx, %rdi
        leaq    pg_line__binfo(%rip), %rsi
        movl    $4, %edx
        callq   pi_key
pg_line__ostore:
        movq    16(%rsp), %rcx
        movl    24(%rcx), %ecx
        leaq    1280(%r14), %rsi
        movq    %rax, (%rsi,%rcx)
        jmp     pg_line__oafter
pg_line__olist:
        callq   pi_natlist
        jmp     pg_line__oafter
pg_line__ostr:
        cmpb    $34, (%rdi)
        jne     cl_reject
        addq    $1, %rdi
        movq    %rdi, 24(%rsp)
        callq   ps_str
        jmp     pg_line__oafter
pg_line__ohints:
        cmpb    $34, (%rdi)
        jne     pg_line__ohobj
        movq    %rdi, %rbx
        addq    $1, %rdi
        movq    %rsp, %rsi
        callq   ps_str
        movq    %rbx, %rdi
        leaq    pg_line__hstr(%rip), %rsi
        movl    $2, %edx
        callq   pi_key
        leaq    1280(%r14), %rsi
        movq    %rax, 56(%rsi)
        jmp     pg_line__oafter
pg_line__ohobj:
        cmpb    $123, (%rdi)
        jne     cl_reject
        addq    $1, %rdi
        callq   ps_skip_ws
        movq    %rdx, %rdi
        leaq    pg_line__hreg(%rip), %rsi
        movl    $1, %edx
        callq   pi_key
        movq    %rdx, %rdi
        callq   ps_skip_ws
        cmpb    $58, (%rdx)
        jne     cl_reject
        leaq    1(%rdx), %rdi
        callq   ps_skip_ws
        movq    %rdx, %rdi
        callq   ps_nat
        leaq    1280(%r14), %rsi
        movq    $2, 56(%rsi)
        movq    %rax, 64(%rsi)
        movq    %rdx, %rdi
        callq   ps_skip_ws
        cmpb    $125, (%rdx)
        jne     cl_reject
        addq    $1, %rdx
pg_line__oafter:
        movq    %rdx, %rdi
        callq   ps_skip_ws
        movq    %rdx, %rbx
        cmpb    $44, (%rbx)
        jne     pg_line__oend
        leaq    1(%rbx), %rdi
        callq   ps_skip_ws
        movq    %rdx, %rbx
        jmp     pg_line__omem
pg_line__oend:
        cmpb    $125, (%rbx)
        jne     cl_reject
        movl    4(%rbp), %ecx
        movl    %r13d, %eax
        andl    %ecx, %eax
        cmpl    %ecx, %eax
        jne     cl_reject
        addq    $1, %rbx
        leaq    1280(%r14), %rsi
        cmpq    $18, 0(%rsi)
        jne     pg_line__after
        testl   $2, %r13d
        jne     pg_line__redo
        movq    $2, 56(%rsi)
        jmp     pg_line__after
pg_line__redo:
        movq    24(%rsp), %rdi
        addq    $72, %rsi
        callq   ps_str
        jmp     pg_line__after
pg_line__end:
        cmpb    $125, (%rbx)
        jne     cl_reject
        leaq    1280(%r14), %rsi
        movq    0(%rsi), %rax
        testq   %rax, %rax
        je      cl_reject
        movl    $1, %ecx
        cmpq    $3, %rax
        jb      pg_line__class
        movl    $2, %ecx
        cmpq    $7, %rax
        jb      pg_line__class
        movl    $3, %ecx
        cmpq    $17, %rax
        jb      pg_line__class
        cmpq    $24, %rax
        je      pg_line__class
        xorl    %ecx, %ecx
pg_line__class:
        movl    %r12d, %edx
        andl    $3, %edx
        cmpl    %ecx, %edx
        jne     cl_reject
        leaq    1(%rbx), %rdi
        callq   ps_skip_ws
        cmpb    $10, (%rdx)
        jne     cl_reject
        addq    $1, %rdx
        movq    %rdx, 16(%rsp)
        leaq    1280(%r14), %rsi
        movq    0(%rsi), %rax
        cmpq    $23, %rax
        je      pg_line__hdr
        testl   $256, %r12d
        jne     cl_reject
        cmpq    $17, %rax
        jb      pg_line__expr
        cmpq    $24, %rax
        je      pg_line__expr
        movq    %rsi, %rdi
        cmpq    $22, %rax
        je      pg_line__aind
        callq   pa_decl
        jmp     pg_line__ret
pg_line__aind:
        callq   pa_ind
        jmp     pg_line__ret
pg_line__expr:
        movq    8(%rsi), %rdi
        movq    24(%rsi), %rdx
        movq    32(%rsi), %rcx
        movq    40(%rsi), %r8
        movq    48(%rsi), %r9
        movq    16(%rsi), %rsi
        cmpq    $10, %rax
        je      pg_line__a_app
        cmpq    $12, %rax
        je      pg_line__a_pi
        cmpq    $11, %rax
        je      pg_line__a_lam
        cmpq    $9, %rax
        je      pg_line__a_const
        cmpq    $1, %rax
        je      pg_line__a_nstr
        cmpq    $2, %rax
        je      pg_line__a_nnum
        cmpq    $3, %rax
        je      pg_line__a_lsucc
        cmpq    $4, %rax
        je      pg_line__a_lmax
        cmpq    $5, %rax
        je      pg_line__a_limax
        cmpq    $6, %rax
        je      pg_line__a_lparam
        cmpq    $7, %rax
        je      pg_line__a_bvar
        cmpq    $8, %rax
        je      pg_line__a_sort
        cmpq    $13, %rax
        je      pg_line__a_let
        cmpq    $14, %rax
        je      pg_line__a_proj
        cmpq    $15, %rax
        je      pg_line__a_natval
        cmpq    $24, %rax
        je      pg_line__a_byteval
        callq   pa_strval
        jmp     pg_line__ret
pg_line__a_app:
        callq   pa_app
        jmp     pg_line__ret
pg_line__a_pi:
        callq   pa_pi
        jmp     pg_line__ret
pg_line__a_lam:
        callq   pa_lam
        jmp     pg_line__ret
pg_line__a_const:
        callq   pa_const
        jmp     pg_line__ret
pg_line__a_nstr:
        callq   pa_nstr
        jmp     pg_line__ret
pg_line__a_nnum:
        callq   pa_nnum
        jmp     pg_line__ret
pg_line__a_lsucc:
        callq   pa_lsucc
        jmp     pg_line__ret
pg_line__a_lmax:
        callq   pa_lmax
        jmp     pg_line__ret
pg_line__a_limax:
        callq   pa_limax
        jmp     pg_line__ret
pg_line__a_lparam:
        callq   pa_lparam
        jmp     pg_line__ret
pg_line__a_bvar:
        callq   pa_bvar
        jmp     pg_line__ret
pg_line__a_sort:
        callq   pa_sort
        jmp     pg_line__ret
pg_line__a_let:
        callq   pa_let
        jmp     pg_line__ret
pg_line__a_proj:
        callq   pa_proj
        jmp     pg_line__ret
pg_line__a_natval:
        callq   pa_natval
        jmp     pg_line__ret
pg_line__a_byteval:
        callq   pa_byteval
        jmp     pg_line__ret
pg_line__hdr:
        testl   $256, %r12d
        je      cl_reject
pg_line__ret:
        movq    16(%rsp), %rdx
        addq    $40, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   pg_line, .-pg_line
        .section .rodata
        .p2align 3
        .type   pg_line__keys, @object
pg_line__keys:
        .quad   0x696e
        .quad   0x200000000000000
        .long   1
        .long   1
        .long   0
        .long   0
        .quad   0x696c
        .quad   0x200000000000000
        .long   1
        .long   2
        .long   0
        .long   0
        .quad   0x6965
        .quad   0x200000000000000
        .long   1
        .long   3
        .long   0
        .long   0
        .quad   0x62766172
        .quad   0x400000000000000
        .long   2
        .long   7
        .long   0
        .long   0
        .quad   0x736f7274
        .quad   0x400000000000000
        .long   2
        .long   8
        .long   0
        .long   2
        .quad   0x73756363
        .quad   0x400000000000000
        .long   2
        .long   3
        .long   0
        .long   2
        .quad   0x706172616d
        .quad   0x500000000000000
        .long   2
        .long   6
        .long   0
        .long   1
        .quad   0x6d6178
        .quad   0x300000000000000
        .long   3
        .long   4
        .long   0
        .long   0
        .quad   0x696d6178
        .quad   0x400000000000000
        .long   3
        .long   5
        .long   0
        .long   0
        .quad   0x737472
        .quad   0x300000000000000
        .long   4
        .long   1
        .long   0
        .long   0
        .quad   0x6e756d
        .quad   0x300000000000000
        .long   4
        .long   2
        .long   80
        .long   0
        .quad   0x617070
        .quad   0x300000000000000
        .long   4
        .long   10
        .long   160
        .long   0
        .quad   0x6c616d
        .quad   0x300000000000000
        .long   4
        .long   11
        .long   240
        .long   0
        .quad   0x666f72616c6c45
        .quad   0x700000000000000
        .long   4
        .long   12
        .long   240
        .long   0
        .quad   0x6c657445
        .quad   0x400000000000000
        .long   4
        .long   13
        .long   384
        .long   0
        .quad   0x636f6e7374
        .quad   0x500000000000000
        .long   4
        .long   9
        .long   560
        .long   0
        .quad   0x70726f6a
        .quad   0x400000000000000
        .long   4
        .long   14
        .long   640
        .long   0
        .quad   0x6e617456616c
        .quad   0x600000000000000
        .long   5
        .long   15
        .long   0
        .long   0
        .quad   0x73747256616c
        .quad   0x600000000000000
        .long   6
        .long   16
        .long   0
        .long   0
        .quad   0x6178696f6d
        .quad   0x500000000000000
        .long   4
        .long   17
        .long   752
        .long   0
        .quad   0x646566
        .quad   0x300000000000000
        .long   4
        .long   18
        .long   896
        .long   0
        .quad   0x74686d
        .quad   0x300000000000000
        .long   4
        .long   19
        .long   1136
        .long   0
        .quad   0x6f7061717565
        .quad   0x600000000000000
        .long   4
        .long   20
        .long   1312
        .long   0
        .quad   0x71756f74
        .quad   0x400000000000000
        .long   4
        .long   21
        .long   1520
        .long   0
        .quad   0x6e64756374697665
        .quad   0x900000000000069
        .long   7
        .long   22
        .long   0
        .long   0
        .quad   0x6d657461
        .quad   0x400000000000000
        .long   8
        .long   23
        .long   0
        .long   0
        .quad   0x417272617956616c
        .quad   0xc00000062797465
        .long   9
        .long   24
        .long   0
        .long   0
        .size   pg_line__keys, .-pg_line__keys
        .p2align 3
        .type   pg_line__desc, @object
pg_line__desc:
        .long   2
        .long   3
        .long   0
        .long   0
        .quad   0x707265
        .quad   0x300000000000000
        .long   1
        .long   1
        .long   16
        .long   1
        .quad   0x737472
        .quad   0x300000000000000
        .long   2
        .long   4
        .long   24
        .long   0
        .long   2
        .long   3
        .long   0
        .long   0
        .quad   0x69
        .quad   0x100000000000000
        .long   1
        .long   1
        .long   24
        .long   0
        .quad   0x707265
        .quad   0x300000000000000
        .long   2
        .long   1
        .long   16
        .long   1
        .long   2
        .long   3
        .long   0
        .long   0
        .quad   0x617267
        .quad   0x300000000000000
        .long   1
        .long   1
        .long   24
        .long   3
        .quad   0x666e
        .quad   0x200000000000000
        .long   2
        .long   1
        .long   16
        .long   3
        .long   4
        .long   15
        .long   0
        .long   0
        .quad   0x6e646572496e666f
        .quad   0xa00000000006269
        .long   1
        .long   5
        .long   24
        .long   0
        .quad   0x626f6479
        .quad   0x400000000000000
        .long   2
        .long   1
        .long   40
        .long   3
        .quad   0x6e616d65
        .quad   0x400000000000000
        .long   4
        .long   1
        .long   16
        .long   1
        .quad   0x74797065
        .quad   0x400000000000000
        .long   8
        .long   1
        .long   32
        .long   3
        .long   5
        .long   27
        .long   0
        .long   0
        .quad   0x626f6479
        .quad   0x400000000000000
        .long   1
        .long   1
        .long   40
        .long   3
        .quad   0x6e616d65
        .quad   0x400000000000000
        .long   2
        .long   1
        .long   16
        .long   1
        .quad   0x6e6f6e646570
        .quad   0x600000000000000
        .long   4
        .long   2
        .long   48
        .long   0
        .quad   0x74797065
        .quad   0x400000000000000
        .long   8
        .long   1
        .long   24
        .long   3
        .quad   0x76616c7565
        .quad   0x500000000000000
        .long   16
        .long   1
        .long   32
        .long   3
        .long   2
        .long   3
        .long   0
        .long   0
        .quad   0x6e616d65
        .quad   0x400000000000000
        .long   1
        .long   1
        .long   16
        .long   1
        .quad   0x7573
        .quad   0x200000000000000
        .long   2
        .long   3
        .long   24
        .long   2
        .long   3
        .long   7
        .long   0
        .long   0
        .quad   0x696478
        .quad   0x300000000000000
        .long   1
        .long   1
        .long   24
        .long   0
        .quad   0x737472756374
        .quad   0x600000000000000
        .long   2
        .long   1
        .long   32
        .long   3
        .quad   0x747970654e616d65
        .quad   0x800000000000000
        .long   4
        .long   1
        .long   16
        .long   1
        .long   4
        .long   15
        .long   0
        .long   0
        .quad   0x6973556e73616665
        .quad   0x800000000000000
        .long   1
        .long   2
        .long   48
        .long   0
        .quad   0x656c506172616d73
        .quad   0xb000000006c6576
        .long   2
        .long   3
        .long   24
        .long   1
        .quad   0x6e616d65
        .quad   0x400000000000000
        .long   4
        .long   1
        .long   16
        .long   1
        .quad   0x74797065
        .quad   0x400000000000000
        .long   8
        .long   1
        .long   40
        .long   3
        .long   7
        .long   124
        .long   0
        .long   0
        .quad   0x616c6c
        .quad   0x300000000000000
        .long   1
        .long   7
        .long   16
        .long   1
        .quad   0x68696e7473
        .quad   0x500000000000000
        .long   2
        .long   6
        .long   56
        .long   0
        .quad   0x656c506172616d73
        .quad   0xb000000006c6576
        .long   4
        .long   3
        .long   24
        .long   1
        .quad   0x6e616d65
        .quad   0x400000000000000
        .long   8
        .long   1
        .long   16
        .long   1
        .quad   0x736166657479
        .quad   0x600000000000000
        .long   16
        .long   4
        .long   72
        .long   0
        .quad   0x74797065
        .quad   0x400000000000000
        .long   32
        .long   1
        .long   40
        .long   3
        .quad   0x76616c7565
        .quad   0x500000000000000
        .long   64
        .long   1
        .long   48
        .long   3
        .long   5
        .long   30
        .long   0
        .long   0
        .quad   0x616c6c
        .quad   0x300000000000000
        .long   1
        .long   7
        .long   16
        .long   1
        .quad   0x656c506172616d73
        .quad   0xb000000006c6576
        .long   2
        .long   3
        .long   24
        .long   1
        .quad   0x6e616d65
        .quad   0x400000000000000
        .long   4
        .long   1
        .long   16
        .long   1
        .quad   0x74797065
        .quad   0x400000000000000
        .long   8
        .long   1
        .long   40
        .long   3
        .quad   0x76616c7565
        .quad   0x500000000000000
        .long   16
        .long   1
        .long   48
        .long   3
        .long   6
        .long   62
        .long   0
        .long   0
        .quad   0x616c6c
        .quad   0x300000000000000
        .long   1
        .long   7
        .long   16
        .long   1
        .quad   0x6973556e73616665
        .quad   0x800000000000000
        .long   2
        .long   2
        .long   56
        .long   0
        .quad   0x656c506172616d73
        .quad   0xb000000006c6576
        .long   4
        .long   3
        .long   24
        .long   1
        .quad   0x6e616d65
        .quad   0x400000000000000
        .long   8
        .long   1
        .long   16
        .long   1
        .quad   0x74797065
        .quad   0x400000000000000
        .long   16
        .long   1
        .long   40
        .long   3
        .quad   0x76616c7565
        .quad   0x500000000000000
        .long   32
        .long   1
        .long   48
        .long   3
        .long   4
        .long   15
        .long   0
        .long   0
        .quad   0x6b696e64
        .quad   0x400000000000000
        .long   1
        .long   4
        .long   48
        .long   0
        .quad   0x656c506172616d73
        .quad   0xb000000006c6576
        .long   2
        .long   3
        .long   24
        .long   1
        .quad   0x6e616d65
        .quad   0x400000000000000
        .long   4
        .long   1
        .long   16
        .long   1
        .quad   0x74797065
        .quad   0x400000000000000
        .long   8
        .long   1
        .long   40
        .long   3
        .size   pg_line__desc, .-pg_line__desc
        .p2align 3
        .type   pg_line__binfo, @object
pg_line__binfo:
        .quad   0x64656661756c74
        .quad   0x700000000000000
        .quad   0
        .quad   0
        .quad   0x696d706c69636974
        .quad   0x800000000000000
        .quad   0
        .quad   0
        .quad   0x496d706c69636974
        .quad   0xe00737472696374
        .quad   0
        .quad   0
        .quad   0x496d706c69636974
        .quad   0xc000000696e7374
        .quad   0
        .quad   0
        .size   pg_line__binfo, .-pg_line__binfo
        .p2align 3
        .type   pg_line__hstr, @object
pg_line__hstr:
        .quad   0x6f7061717565
        .quad   0x600000000000000
        .quad   0
        .quad   0
        .quad   0x616262726576
        .quad   0x600000000000000
        .quad   0
        .quad   0
        .size   pg_line__hstr, .-pg_line__hstr
        .p2align 3
        .type   pg_line__hreg, @object
pg_line__hreg:
        .quad   0x726567756c6172
        .quad   0x700000000000000
        .quad   0
        .quad   0
        .size   pg_line__hreg, .-pg_line__hreg
