# @function pilot_nat_add

	.text
	.globl	pilot_nat_add
	.type	pilot_nat_add, @function
pilot_nat_add:
	cmpq	%rcx, %rsi
	jae	pilot_nat_add__ordered
	movq	%rdi, %rax
	movq	%rdx, %rdi
	movq	%rax, %rdx
	movq	%rsi, %rax
	movq	%rcx, %rsi
	movq	%rax, %rcx
pilot_nat_add__ordered:
	cmpq	%rsi, %r9
	jbe	pilot_nat_add__nofit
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
	je	pilot_nat_add__rest
pilot_nat_add__four:
	movq	(%rdi,%r10,8), %rax
	adcq	(%rdx,%r10,8), %rax
	movq	%rax, (%r8,%r10,8)
	movq	8(%rdi,%r10,8), %rax
	adcq	8(%rdx,%r10,8), %rax
	movq	%rax, 8(%r8,%r10,8)
	movq	16(%rdi,%r10,8), %rax
	adcq	16(%rdx,%r10,8), %rax
	movq	%rax, 16(%r8,%r10,8)
	movq	24(%rdi,%r10,8), %rax
	adcq	24(%rdx,%r10,8), %rax
	movq	%rax, 24(%r8,%r10,8)
	leaq	4(%r10), %r10
	decq	%r9
	jne	pilot_nat_add__four
pilot_nat_add__rest:
	incq	%rcx
pilot_nat_add__rest_l:
	decq	%rcx
	je	pilot_nat_add__alone
	movq	(%rdi,%r10,8), %rax
	adcq	(%rdx,%r10,8), %rax
	movq	%rax, (%r8,%r10,8)
	incq	%r10
	jmp	pilot_nat_add__rest_l
pilot_nat_add__alone:
	incq	%rsi
	jmp	pilot_nat_add__alone4_t
pilot_nat_add__alone4:
	movq	(%rdi,%r10,8), %rax
	adcq	$0, %rax
	movq	%rax, (%r8,%r10,8)
	movq	8(%rdi,%r10,8), %rax
	adcq	$0, %rax
	movq	%rax, 8(%r8,%r10,8)
	movq	16(%rdi,%r10,8), %rax
	adcq	$0, %rax
	movq	%rax, 16(%r8,%r10,8)
	movq	24(%rdi,%r10,8), %rax
	adcq	$0, %rax
	movq	%rax, 24(%r8,%r10,8)
	leaq	4(%r10), %r10
pilot_nat_add__alone4_t:
	decq	%rsi
	jne	pilot_nat_add__alone4
	incq	%r11
pilot_nat_add__alone_l:
	decq	%r11
	je	pilot_nat_add__tail
	movq	(%rdi,%r10,8), %rax
	adcq	$0, %rax
	movq	%rax, (%r8,%r10,8)
	incq	%r10
	jmp	pilot_nat_add__alone_l
pilot_nat_add__tail:
	movq	%r10, %rax
	jae	pilot_nat_add__done
	movq	$1, (%r8,%r10,8)
	incq	%rax
pilot_nat_add__done:
	retq
pilot_nat_add__nofit:
	movq	$-1, %rax
	retq
	.size	pilot_nat_add, .-pilot_nat_add
