# @function nat_or

	.text
	.globl	nat_or
	.type	nat_or, @function
nat_or:
	cmpq	%rcx, %rsi
	jae	nat_or__ordered
	movq	%rdi, %rax
	movq	%rdx, %rdi
	movq	%rax, %rdx
	movq	%rsi, %rax
	movq	%rcx, %rsi
	movq	%rax, %rcx
nat_or__ordered:
	cmpq	%rsi, %r9
	jb	nat_or__nofit
	xorl	%r10d, %r10d
	movq	%rcx, %r11
	subq	$3, %r11
	jbe	nat_or__one
nat_or__four:
	movq	(%rdx,%r10,8), %rax
	orq	(%rdi,%r10,8), %rax
	movq	%rax, (%r8,%r10,8)
	movq	8(%rdx,%r10,8), %rax
	orq	8(%rdi,%r10,8), %rax
	movq	%rax, 8(%r8,%r10,8)
	movq	16(%rdx,%r10,8), %rax
	orq	16(%rdi,%r10,8), %rax
	movq	%rax, 16(%r8,%r10,8)
	movq	24(%rdx,%r10,8), %rax
	orq	24(%rdi,%r10,8), %rax
	movq	%rax, 24(%r8,%r10,8)
	addq	$4, %r10
	cmpq	%r11, %r10
	jb	nat_or__four
nat_or__one:
	cmpq	%rcx, %r10
	jae	nat_or__rest
	movq	(%rdx,%r10,8), %rax
	orq	(%rdi,%r10,8), %rax
	movq	%rax, (%r8,%r10,8)
	incq	%r10
	jmp	nat_or__one
nat_or__rest:
	leaq	4(%r10), %rax
	cmpq	%rax, %rsi
	jb	nat_or__tail
	leaq	-3(%rsi), %r11
nat_or__tail_four:
	movq	(%rdi,%r10,8), %rax
	movq	%rax, (%r8,%r10,8)
	movq	8(%rdi,%r10,8), %rax
	movq	%rax, 8(%r8,%r10,8)
	movq	16(%rdi,%r10,8), %rax
	movq	%rax, 16(%r8,%r10,8)
	movq	24(%rdi,%r10,8), %rax
	movq	%rax, 24(%r8,%r10,8)
	addq	$4, %r10
	cmpq	%r11, %r10
	jb	nat_or__tail_four
nat_or__tail:
	cmpq	%rsi, %r10
	jae	nat_or__end
	movq	(%rdi,%r10,8), %rax
	movq	%rax, (%r8,%r10,8)
	incq	%r10
	jmp	nat_or__tail
nat_or__end:
	movq	%rsi, %rax
	retq
nat_or__nofit:
	movq	$-1, %rax
	retq
	.size	nat_or, .-nat_or
