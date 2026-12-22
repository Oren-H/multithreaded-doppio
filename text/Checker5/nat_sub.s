# @function nat_sub

	.text
	.globl	nat_sub
	.type	nat_sub, @function
nat_sub:
	cmpq	%rsi, %r9
	jb	nat_sub__nofit
	cmpq	%rcx, %rsi
	jb	nat_sub__zero
	xorl	%r10d, %r10d
	xorl	%r9d, %r9d
nat_sub__loop:
	cmpq	%rsi, %r10
	jae	nat_sub__end
	xorl	%r11d, %r11d
	cmpq	%rcx, %r10
	jae	nat_sub__skipb
	movq	(%rdx,%r10,8), %r11
nat_sub__skipb:
	movq	(%rdi,%r10,8), %rax
	negq	%r9
	sbbq	%r11, %rax
	sbbq	%r9, %r9
	movq	%rax, (%r8,%r10,8)
	incq	%r10
	jmp	nat_sub__loop
nat_sub__end:
	testq	%r9, %r9
	jne	nat_sub__zero
	movq	%rsi, %rax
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
