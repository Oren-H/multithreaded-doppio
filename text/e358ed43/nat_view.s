# @function nat_view

	.text
	.globl	nat_view
	.type	nat_view, @function
nat_view:
	testl	$2048, (%r15,%rdi,4)
	jne	nat_view__big
	leaq	8(%r15,%rdi,4), %rax
	xorl	%edx, %edx
	cmpq	$0, (%rax)
	je	nat_view__done
	movl	$1, %edx
nat_view__done:
	retq
nat_view__big:
	movq	8(%r15,%rdi,4), %rdx
	leaq	16(%r15,%rdx,4), %rax
	movq	8(%r15,%rdx,4), %rdx
	retq
	.size	nat_view, .-nat_view
