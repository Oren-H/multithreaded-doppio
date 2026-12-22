# @function nat_succ nat_pred

	.text
	.globl	nat_succ
	.type	nat_succ, @function
nat_succ:
	testl	$2048, (%r15,%rdi,4)
	jne	nat_succ__big
	movq	8(%r15,%rdi,4), %rax
	addq	$1, %rax
	jb	nat_succ__big
	subq	$8, %rsp
	movq	%rax, %rdi
	callq	st_mk_natlit
	addq	$8, %rsp
	retq
nat_succ__big:
	pushq	$1
	callq	nat_view
	movq	%rax, %rdi
	movq	%rdx, %rsi
	movq	%rsp, %rdx
	movl	$1, %ecx
	movq	712(%r14), %r8
	movq	720(%r14), %r9
	callq	pilot_nat_add
	cmpq	$-1, %rax
	je	nat_succ__exhausted
	cmpq	$16777216, %rax
	ja	nat_succ__reject
	movq	712(%r14), %rdi
	movq	%rax, %rsi
	callq	nat_make
	addq	$8, %rsp
	retq
nat_succ__reject:
	jmp	cl_reject
nat_succ__exhausted:
	jmp	cl_exhausted
	.size	nat_succ, .-nat_succ

	.globl	nat_pred
	.type	nat_pred, @function
nat_pred:
	testl	$2048, (%r15,%rdi,4)
	jne	nat_pred__big
	movq	8(%r15,%rdi,4), %rax
	decq	%rax
	subq	$8, %rsp
	movq	%rax, %rdi
	callq	st_mk_natlit
	addq	$8, %rsp
	retq
nat_pred__big:
	pushq	$1
	callq	nat_view
	movq	%rax, %rdi
	movq	%rdx, %rsi
	movq	%rsp, %rdx
	movl	$1, %ecx
	movq	712(%r14), %r8
	movq	720(%r14), %r9
	callq	nat_sub
	cmpq	$-1, %rax
	je	nat_pred__exhausted
	movq	712(%r14), %rdi
	movq	%rax, %rsi
	callq	nat_make
	addq	$8, %rsp
	retq
nat_pred__exhausted:
	jmp	cl_exhausted
	.size	nat_pred, .-nat_pred
