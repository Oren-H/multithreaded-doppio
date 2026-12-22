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
nat_xor__loop:
	cmpq	%rsi, %r10
	jae	nat_xor__end
	xorl	%r11d, %r11d
	cmpq	%rcx, %r10
	jae	nat_xor__skipb
	movq	(%rdx,%r10,8), %r11
nat_xor__skipb:
	xorq	(%rdi,%r10,8), %r11
	movq	%r11, (%r8,%r10,8)
	incq	%r10
	jmp	nat_xor__loop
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
