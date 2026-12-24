# @function nat_shr

	.text
	.globl	nat_shr
	.type	nat_shr, @function
nat_shr:
	cmpq	%rsi, %r8
	jb	nat_shr__nofit
	movq	%rdx, %r9
	shrq	$6, %r9
	cmpq	%rsi, %r9
	jae	nat_shr__zero
	movq	%rcx, %r10
	leaq	(%rdi,%r9,8), %rdi
	subq	%r9, %rsi
	movl	%edx, %ecx
	andl	$63, %ecx
	je	nat_shr__k0
	negl	%ecx
	movl	$1, %r11d
	shlq	%cl, %r11
	movq	(%rdi), %rax
	mulq	%r11
	movq	%rdx, %r8
	xorl	%r9d, %r9d
	decq	%rsi
	movq	%rsi, %rcx
	subq	$3, %rcx
	jbe	nat_shr__loop
nat_shr__four:
	movq	8(%rdi,%r9,8), %rax
	mulq	%r11
	orq	%r8, %rax
	movq	%rax, (%r10,%r9,8)
	movq	%rdx, %r8
	movq	16(%rdi,%r9,8), %rax
	mulq	%r11
	orq	%r8, %rax
	movq	%rax, 8(%r10,%r9,8)
	movq	%rdx, %r8
	movq	24(%rdi,%r9,8), %rax
	mulq	%r11
	orq	%r8, %rax
	movq	%rax, 16(%r10,%r9,8)
	movq	%rdx, %r8
	movq	32(%rdi,%r9,8), %rax
	mulq	%r11
	orq	%r8, %rax
	movq	%rax, 24(%r10,%r9,8)
	movq	%rdx, %r8
	addq	$4, %r9
	cmpq	%rcx, %r9
	jb	nat_shr__four
nat_shr__loop:
	cmpq	%rsi, %r9
	jae	nat_shr__top
	movq	8(%rdi,%r9,8), %rax
	mulq	%r11
	orq	%r8, %rax
	movq	%rax, (%r10,%r9,8)
	movq	%rdx, %r8
	incq	%r9
	jmp	nat_shr__loop
nat_shr__top:
	movq	%r8, (%r10,%rsi,8)
	incq	%rsi
	jmp	nat_shr__strip
nat_shr__k0:
	xorl	%r9d, %r9d
	movq	%rsi, %rcx
	subq	$3, %rcx
	jbe	nat_shr__k0_loop
nat_shr__k0_four:
	movq	(%rdi,%r9,8), %rax
	movq	%rax, (%r10,%r9,8)
	movq	8(%rdi,%r9,8), %rax
	movq	%rax, 8(%r10,%r9,8)
	movq	16(%rdi,%r9,8), %rax
	movq	%rax, 16(%r10,%r9,8)
	movq	24(%rdi,%r9,8), %rax
	movq	%rax, 24(%r10,%r9,8)
	addq	$4, %r9
	cmpq	%rcx, %r9
	jb	nat_shr__k0_four
nat_shr__k0_loop:
	cmpq	%rsi, %r9
	jae	nat_shr__strip
	movq	(%rdi,%r9,8), %rax
	movq	%rax, (%r10,%r9,8)
	incq	%r9
	jmp	nat_shr__k0_loop
nat_shr__strip:
	movq	%rsi, %rax
nat_shr__strip_loop:
	testq	%rax, %rax
	je	nat_shr__done
	cmpq	$0, -8(%r10,%rax,8)
	jne	nat_shr__done
	decq	%rax
	jmp	nat_shr__strip_loop
nat_shr__done:
	retq
nat_shr__zero:
	xorl	%eax, %eax
	retq
nat_shr__nofit:
	movq	$-1, %rax
	retq
	.size	nat_shr, .-nat_shr
