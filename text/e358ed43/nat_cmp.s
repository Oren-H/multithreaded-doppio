# @function nat_cmp

	.text
	.globl	nat_cmp
	.type	nat_cmp, @function
nat_cmp:
	cmpq	%rcx, %rsi
	jb	nat_cmp__lt
	ja	nat_cmp__gt
nat_cmp__loop:
	testq	%rsi, %rsi
	je	nat_cmp__eq
	decq	%rsi
	movq	(%rdi,%rsi,8), %rax
	cmpq	(%rdx,%rsi,8), %rax
	jb	nat_cmp__lt
	ja	nat_cmp__gt
	jmp	nat_cmp__loop
nat_cmp__eq:
	movl	$1, %eax
	retq
nat_cmp__lt:
	xorl	%eax, %eax
	retq
nat_cmp__gt:
	movl	$2, %eax
	retq
	.size	nat_cmp, .-nat_cmp
