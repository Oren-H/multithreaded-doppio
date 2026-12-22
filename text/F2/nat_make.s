# @function nat_make

	.text
	.globl	nat_make
	.type	nat_make, @function
nat_make:
	subq	$8, %rsp
	testq	%rsi, %rsi
	je	nat_make__zero
	cmpq	$1, %rsi
	je	nat_make__one
	callq	st_mk_bignat
	addq	$8, %rsp
	retq
nat_make__one:
	movq	(%rdi), %rdi
	callq	st_mk_natlit
	addq	$8, %rsp
	retq
nat_make__zero:
	xorl	%edi, %edi
	callq	st_mk_natlit
	addq	$8, %rsp
	retq
	.size	nat_make, .-nat_make
