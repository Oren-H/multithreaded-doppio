# @function nat_pow_limbs

	.text
	.globl	nat_pow_limbs
	.type	nat_pow_limbs, @function
nat_pow_limbs:
	pushq	%rbx
	pushq	%rbp
	pushq	%r12
	pushq	%r13
	subq	$24, %rsp
	movq	%rdx, (%rsp)
	movq	%rsi, %rax
	imulq	%rdx, %rax
	incq	%rax
	movq	%rax, 8(%rsp)
	leaq	(%rax,%rax,2), %r9
	cmpq	%r8, %r9
	ja	nat_pow_limbs__exhausted
	movq	%rdi, %rbp
	movq	%rsi, %r13
	movq	%rcx, %rbx
	leaq	(%rcx,%rax,8), %r9
	movq	%r9, 16(%rsp)
	movq	%rdi, %rdx
	xorl	%ecx, %ecx
	movq	%rbx, %r8
	movq	%rax, %r9
	callq	pilot_nat_add
	movq	%rax, %r12
nat_pow_limbs__loop:
	cmpq	$1, (%rsp)
	je	nat_pow_limbs__done
	movq	%rbx, %rdi
	movq	%r12, %rsi
	movq	16(%rsp), %rdx
	movq	8(%rsp), %rcx
	callq	nat_sqr
	movq	%rax, %r12
	movq	16(%rsp), %rax
	movq	%rbx, 16(%rsp)
	movq	%rax, %rbx
	movq	(%rsp), %rdx
	bsrq	%rdx, %rcx
	movl	$1, %eax
	shlq	%cl, %rax
	subq	%rax, %rdx
	shrq	%rax
	movq	%rdx, %rcx
	orq	%rax, %rcx
	movq	%rcx, (%rsp)
	testq	%rax, %rdx
	je	nat_pow_limbs__loop
	movq	%rbp, %rdi
	movq	%r13, %rsi
	movq	%rbx, %rdx
	movq	%r12, %rcx
	movq	16(%rsp), %r8
	movq	8(%rsp), %r9
	callq	nat_mul
	movq	%rax, %r12
	movq	16(%rsp), %rax
	movq	%rbx, 16(%rsp)
	movq	%rax, %rbx
	jmp	nat_pow_limbs__loop
nat_pow_limbs__done:
	movq	%rbx, %rax
	movq	%r12, %rdx
	addq	$24, %rsp
	popq	%r13
	popq	%r12
	popq	%rbp
	popq	%rbx
	retq
nat_pow_limbs__exhausted:
	jmp	cl_exhausted
	.size	nat_pow_limbs, .-nat_pow_limbs
