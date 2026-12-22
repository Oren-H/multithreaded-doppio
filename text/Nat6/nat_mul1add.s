# @function nat_mul1add

	.text
	.globl	nat_mul1add
	.type	nat_mul1add, @function
nat_mul1add:
	cmpq	%rsi, %r9
	jbe	nat_mul1add__nofit
	movq	%rdx, %r10
	xorl	%r11d, %r11d
nat_mul1add__loop:
	cmpq	%rsi, %r11
	jae	nat_mul1add__end
	movq	(%rdi,%r11,8), %rax
	mulq	%r10
	addq	%rcx, %rax
	adcq	$0, %rdx
	movq	%rax, (%r8,%r11,8)
	movq	%rdx, %rcx
	incq	%r11
	jmp	nat_mul1add__loop
nat_mul1add__end:
	movq	%rcx, (%r8,%rsi,8)
	leaq	1(%rsi), %rax
nat_mul1add__strip:
	testq	%rax, %rax
	je	nat_mul1add__done
	cmpq	$0, -8(%r8,%rax,8)
	jne	nat_mul1add__done
	decq	%rax
	jmp	nat_mul1add__strip
nat_mul1add__done:
	retq
nat_mul1add__nofit:
	movq	$-1, %rax
	retq
	.size	nat_mul1add, .-nat_mul1add
