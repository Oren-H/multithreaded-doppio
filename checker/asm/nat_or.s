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
nat_or__loop:
	cmpq	%rsi, %r10
	jae	nat_or__end
	xorl	%r11d, %r11d
	cmpq	%rcx, %r10
	jae	nat_or__skipb
	movq	(%rdx,%r10,8), %r11
nat_or__skipb:
	orq	(%rdi,%r10,8), %r11
	movq	%r11, (%r8,%r10,8)
	incq	%r10
	jmp	nat_or__loop
nat_or__end:
	movq	%rsi, %rax
	retq
nat_or__nofit:
	movq	$-1, %rax
	retq
	.size	nat_or, .-nat_or
