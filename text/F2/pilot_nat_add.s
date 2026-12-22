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
	xorl	%r10d, %r10d
	xorl	%r9d, %r9d
pilot_nat_add__loop:
	cmpq	%rsi, %r10
	jae	pilot_nat_add__tail
	xorl	%r11d, %r11d
	cmpq	%rcx, %r10
	jae	pilot_nat_add__skipb
	movq	(%rdx,%r10,8), %r11
pilot_nat_add__skipb:
	movq	(%rdi,%r10,8), %rax
	negq	%r9
	adcq	%r11, %rax
	sbbq	%r9, %r9
	movq	%rax, (%r8,%r10,8)
	incq	%r10
	jmp	pilot_nat_add__loop
pilot_nat_add__tail:
	movq	%rsi, %rax
	testq	%r9, %r9
	je	pilot_nat_add__done
	movq	$1, (%r8,%rsi,8)
	incq	%rax
pilot_nat_add__done:
	retq
pilot_nat_add__nofit:
	movq	$-1, %rax
	retq
	.size	pilot_nat_add, .-pilot_nat_add
