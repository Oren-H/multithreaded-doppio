# @function nat_sub

	.text
	.globl	nat_sub
	.type	nat_sub, @function
nat_sub:
	cmpq	%rsi, %r9
	jb	nat_sub__nofit
	cmpq	%rcx, %rsi
	jb	nat_sub__zero
	movq	%rsi, %r11
	subq	%rcx, %r11
	movq	%r11, %rsi
	andq	$3, %r11
	shrq	$2, %rsi
	movq	%rcx, %r9
	andq	$3, %rcx
	xorl	%r10d, %r10d
	shrq	$2, %r9
	testq	%r9, %r9
	je	nat_sub__rest
nat_sub__four:
	movq	(%rdi,%r10,8), %rax
	sbbq	(%rdx,%r10,8), %rax
	movq	%rax, (%r8,%r10,8)
	movq	8(%rdi,%r10,8), %rax
	sbbq	8(%rdx,%r10,8), %rax
	movq	%rax, 8(%r8,%r10,8)
	movq	16(%rdi,%r10,8), %rax
	sbbq	16(%rdx,%r10,8), %rax
	movq	%rax, 16(%r8,%r10,8)
	movq	24(%rdi,%r10,8), %rax
	sbbq	24(%rdx,%r10,8), %rax
	movq	%rax, 24(%r8,%r10,8)
	leaq	4(%r10), %r10
	decq	%r9
	jne	nat_sub__four
nat_sub__rest:
	incq	%rcx
nat_sub__rest_l:
	decq	%rcx
	je	nat_sub__alone
	movq	(%rdi,%r10,8), %rax
	sbbq	(%rdx,%r10,8), %rax
	movq	%rax, (%r8,%r10,8)
	incq	%r10
	jmp	nat_sub__rest_l
nat_sub__alone:
	incq	%rsi
	jmp	nat_sub__alone4_t
nat_sub__alone4:
	movq	(%rdi,%r10,8), %rax
	sbbq	$0, %rax
	movq	%rax, (%r8,%r10,8)
	movq	8(%rdi,%r10,8), %rax
	sbbq	$0, %rax
	movq	%rax, 8(%r8,%r10,8)
	movq	16(%rdi,%r10,8), %rax
	sbbq	$0, %rax
	movq	%rax, 16(%r8,%r10,8)
	movq	24(%rdi,%r10,8), %rax
	sbbq	$0, %rax
	movq	%rax, 24(%r8,%r10,8)
	leaq	4(%r10), %r10
nat_sub__alone4_t:
	decq	%rsi
	jne	nat_sub__alone4
	incq	%r11
nat_sub__alone_l:
	decq	%r11
	je	nat_sub__end
	movq	(%rdi,%r10,8), %rax
	sbbq	$0, %rax
	movq	%rax, (%r8,%r10,8)
	incq	%r10
	jmp	nat_sub__alone_l
nat_sub__end:
	jb	nat_sub__zero
	movq	%r10, %rax
nat_sub__strip:
	testq	%rax, %rax
	je	nat_sub__done
	cmpq	$0, -8(%r8,%rax,8)
	jne	nat_sub__done
	decq	%rax
	jmp	nat_sub__strip
nat_sub__done:
	retq
nat_sub__zero:
	xorl	%eax, %eax
	retq
nat_sub__nofit:
	movq	$-1, %rax
	retq
	.size	nat_sub, .-nat_sub
