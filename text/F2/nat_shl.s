# @function nat_shl

	.text
	.globl	nat_shl
	.type	nat_shl, @function
nat_shl:
	testq	%rsi, %rsi
	je	nat_shl__zero
	movq	%rdx, %r9
	shrq	$6, %r9
	addq	%rsi, %r9
	cmpq	%r9, %r8
	jbe	nat_shl__nofit
	movq	%rcx, %r10
	movq	%rdx, %rax
	shrq	$6, %rax
	xorl	%r11d, %r11d
nat_shl__z_loop:
	cmpq	%rax, %r11
	jae	nat_shl__z_end
	movq	$0, (%r10,%r11,8)
	incq	%r11
	jmp	nat_shl__z_loop
nat_shl__z_end:
	leaq	(%r10,%rax,8), %r10
	movl	%edx, %ecx
	andl	$63, %ecx
	je	nat_shl__k0
	movl	%ecx, %r8d
	movl	$64, %r11d
	subl	%ecx, %r11d
	movl	%r11d, %ecx
	movq	-8(%rdi,%rsi,8), %rax
	shrq	%cl, %rax
	movq	%rax, (%r10,%rsi,8)
	negq	%rax
	adcq	$0, %r9
	decq	%rsi
nat_shl__loop:
	testq	%rsi, %rsi
	je	nat_shl__bottom
	movq	(%rdi,%rsi,8), %rax
	movl	%r8d, %ecx
	shlq	%cl, %rax
	movq	-8(%rdi,%rsi,8), %rdx
	movl	%r11d, %ecx
	shrq	%cl, %rdx
	orq	%rdx, %rax
	movq	%rax, (%r10,%rsi,8)
	decq	%rsi
	jmp	nat_shl__loop
nat_shl__bottom:
	movq	(%rdi), %rax
	movl	%r8d, %ecx
	shlq	%cl, %rax
	movq	%rax, (%r10)
	movq	%r9, %rax
	retq
nat_shl__k0:
	xorl	%r11d, %r11d
nat_shl__k0_loop:
	cmpq	%rsi, %r11
	jae	nat_shl__k0_end
	movq	(%rdi,%r11,8), %rax
	movq	%rax, (%r10,%r11,8)
	incq	%r11
	jmp	nat_shl__k0_loop
nat_shl__k0_end:
	movq	%r9, %rax
	retq
nat_shl__zero:
	xorl	%eax, %eax
	retq
nat_shl__nofit:
	movq	$-1, %rax
	retq
	.size	nat_shl, .-nat_shl
