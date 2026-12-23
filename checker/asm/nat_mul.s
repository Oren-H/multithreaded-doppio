# @function nat_mul

	.text
	.globl	nat_mul
	.type	nat_mul, @function
nat_mul:
	leaq	(%rsi,%rcx), %rax
	cmpq	%rax, %r9
	jb	nat_mul__nofit
	testq	%rsi, %rsi
	je	nat_mul__zero
	testq	%rcx, %rcx
	je	nat_mul__zero
	cmpq	$32, %rsi
	jae	nat_mul__count
	cmpq	$32, %rcx
	jb	nat_mul__ordered
nat_mul__count:
	xorl	%r11d, %r11d
	xorl	%r10d, %r10d
nat_mul__count_a:
	cmpq	$1, (%rdi,%r10,8)
	sbbq	$-1, %r11
	incq	%r10
	cmpq	%rsi, %r10
	jb	nat_mul__count_a
	xorl	%r9d, %r9d
	xorl	%r10d, %r10d
nat_mul__count_b:
	cmpq	$1, (%rdx,%r10,8)
	sbbq	$-1, %r9
	incq	%r10
	cmpq	%rcx, %r10
	jb	nat_mul__count_b
	imulq	%rcx, %r11
	imulq	%rsi, %r9
	cmpq	%r11, %r9
	jae	nat_mul__ordered
	movq	%rdi, %r9
	movq	%rdx, %rdi
	movq	%r9, %rdx
	movq	%rsi, %r9
	movq	%rcx, %rsi
	movq	%r9, %rcx
nat_mul__ordered:
	movq	%rdx, %r9
	xorl	%r10d, %r10d
nat_mul__clear:
	cmpq	%rax, %r10
	jae	nat_mul__cleared
	movq	$0, (%r8,%r10,8)
	incq	%r10
	jmp	nat_mul__clear
nat_mul__cleared:
	pushq	%rax
nat_mul__row:
	xorl	%r10d, %r10d
	xorl	%r11d, %r11d
	cmpq	$0, (%rdi)
	je	nat_mul__col_done
nat_mul__col:
	cmpq	%rcx, %r10
	jae	nat_mul__col_done
	movq	(%r9,%r10,8), %rax
	mulq	(%rdi)
	addq	%r11, %rax
	adcq	$0, %rdx
	addq	%rax, (%r8,%r10,8)
	adcq	$0, %rdx
	movq	%rdx, %r11
	incq	%r10
	jmp	nat_mul__col
nat_mul__col_done:
	movq	%r11, (%r8,%rcx,8)
	addq	$8, %rdi
	addq	$8, %r8
	decq	%rsi
	jne	nat_mul__row
	cmpq	$0, -8(%r8,%rcx,8)
	popq	%rax
	jne	nat_mul__done
	decq	%rax
nat_mul__done:
	retq
nat_mul__zero:
	xorl	%eax, %eax
	retq
nat_mul__nofit:
	movq	$-1, %rax
	retq
	.size	nat_mul, .-nat_mul
