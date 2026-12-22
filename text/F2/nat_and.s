# @function nat_and

	.text
	.globl	nat_and
	.type	nat_and, @function
nat_and:
	cmpq	%rcx, %rsi
	jbe	nat_and__min
	movq	%rcx, %rsi
nat_and__min:
	cmpq	%rsi, %r9
	jb	nat_and__nofit
	xorl	%r10d, %r10d
nat_and__loop:
	cmpq	%rsi, %r10
	jae	nat_and__end
	movq	(%rdi,%r10,8), %rax
	andq	(%rdx,%r10,8), %rax
	movq	%rax, (%r8,%r10,8)
	incq	%r10
	jmp	nat_and__loop
nat_and__end:
	movq	%rsi, %rax
nat_and__strip:
	testq	%rax, %rax
	je	nat_and__done
	cmpq	$0, -8(%r8,%rax,8)
	jne	nat_and__done
	decq	%rax
	jmp	nat_and__strip
nat_and__done:
	retq
nat_and__nofit:
	movq	$-1, %rax
	retq
	.size	nat_and, .-nat_and
