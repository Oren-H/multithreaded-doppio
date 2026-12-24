# @function nat_xor

	.text
	.globl	nat_xor
	.type	nat_xor, @function
nat_xor:
	cmpq	%rcx, %rsi
	jae	nat_xor__ordered
	movq	%rdi, %rax
	movq	%rdx, %rdi
	movq	%rax, %rdx
	movq	%rsi, %rax
	movq	%rcx, %rsi
	movq	%rax, %rcx
nat_xor__ordered:
	cmpq	%rsi, %r9
	jb	nat_xor__nofit
	xorl	%r10d, %r10d
	movq	%rcx, %r11
	subq	$3, %r11
	jbe	nat_xor__one
nat_xor__four:
	movq	(%rdx,%r10,8), %rax
	xorq	(%rdi,%r10,8), %rax
	movq	%rax, (%r8,%r10,8)
	movq	8(%rdx,%r10,8), %rax
	xorq	8(%rdi,%r10,8), %rax
	movq	%rax, 8(%r8,%r10,8)
	movq	16(%rdx,%r10,8), %rax
	xorq	16(%rdi,%r10,8), %rax
	movq	%rax, 16(%r8,%r10,8)
	movq	24(%rdx,%r10,8), %rax
	xorq	24(%rdi,%r10,8), %rax
	movq	%rax, 24(%r8,%r10,8)
	addq	$4, %r10
	cmpq	%r11, %r10
	jb	nat_xor__four
nat_xor__one:
	cmpq	%rcx, %r10
	jae	nat_xor__rest
	movq	(%rdx,%r10,8), %rax
	xorq	(%rdi,%r10,8), %rax
	movq	%rax, (%r8,%r10,8)
	incq	%r10
	jmp	nat_xor__one
nat_xor__rest:
	leaq	4(%r10), %rax
	cmpq	%rax, %rsi
	jb	nat_xor__tail
	leaq	-3(%rsi), %r11
nat_xor__tail_four:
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
	jb	nat_xor__tail_four
nat_xor__tail:
	cmpq	%rsi, %r10
	jae	nat_xor__end
	movq	(%rdi,%r10,8), %rax
	movq	%rax, (%r8,%r10,8)
	incq	%r10
	jmp	nat_xor__tail
nat_xor__end:
	movq	%rsi, %rax
nat_xor__strip:
	testq	%rax, %rax
	je	nat_xor__done
	cmpq	$0, -8(%r8,%rax,8)
	jne	nat_xor__done
	decq	%rax
	jmp	nat_xor__strip
nat_xor__done:
	retq
nat_xor__nofit:
	movq	$-1, %rax
	retq
	.size	nat_xor, .-nat_xor
