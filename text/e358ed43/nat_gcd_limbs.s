# @function nat_gcd_limbs

	.text
	.globl	nat_gcd_limbs
	.type	nat_gcd_limbs, @function
nat_gcd_limbs:
	pushq	%rbx
	pushq	%rbp
	pushq	%r12
	pushq	%r13
	subq	$24, %rsp
	movq	%rsi, %rax
	cmpq	%rcx, %rsi
	jae	nat_gcd_limbs__max
	movq	%rcx, %rax
nat_gcd_limbs__max:
	incq	%rax
	movq	%rax, 16(%rsp)
	leaq	(,%rax,4), %r10
	cmpq	%r9, %r10
	ja	nat_gcd_limbs__exhausted
	movq	%r8, %rbx
	leaq	(%r8,%rax,8), %rbp
	leaq	(%rbp,%rax,8), %r10
	movq	%r10, (%rsp)
	leaq	(%r10,%rax,8), %r10
	movq	%r10, 8(%rsp)
	movq	%rdx, %r12
	movq	%rcx, %r13
	movq	%rdi, %rdx
	xorl	%ecx, %ecx
	movq	%rbx, %r8
	movq	%rax, %r9
	callq	pilot_nat_add
	movq	%r12, %rdi
	movq	%r13, %rsi
	movq	%rax, %r12
	movq	%rdi, %rdx
	xorl	%ecx, %ecx
	movq	%rbp, %r8
	movq	16(%rsp), %r9
	callq	pilot_nat_add
	movq	%rax, %r13
nat_gcd_limbs__loop:
	testq	%r12, %r12
	je	nat_gcd_limbs__done
	movq	%rbp, %rdi
	movq	%r13, %rsi
	movq	%rbx, %rdx
	movq	%r12, %rcx
	movq	8(%rsp), %r8
	movq	(%rsp), %r9
	callq	nat_divmod
	movq	(%rsp), %rax
	movq	%rbp, (%rsp)
	movq	%rbx, %rbp
	movq	%r12, %r13
	movq	%rax, %rbx
	movq	%rdx, %r12
	jmp	nat_gcd_limbs__loop
nat_gcd_limbs__done:
	movq	%rbp, %rax
	movq	%r13, %rdx
	addq	$24, %rsp
	popq	%r13
	popq	%r12
	popq	%rbp
	popq	%rbx
	retq
nat_gcd_limbs__exhausted:
	jmp	cl_exhausted
	.size	nat_gcd_limbs, .-nat_gcd_limbs
