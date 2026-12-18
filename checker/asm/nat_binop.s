# @function nat_binop

	.text
	.globl	nat_binop
	.type	nat_binop, @function
nat_binop:
	cmpl	$4, %edi
	je	nat_binop__beq
	movq	(%r15,%rsi,4), %rax
	orq	(%r15,%rdx,4), %rax
	testl	$2048, %eax
	jne	nat_binop__big
	movq	%rdx, %r8
	movq	8(%r15,%rsi,4), %rax
	movq	8(%r15,%rdx,4), %rcx
	cmpl	$1, %edi
	je	nat_binop__sub
	testl	%edi, %edi
	je	nat_binop__add
	cmpl	$2, %edi
	je	nat_binop__mul
	cmpl	$5, %edi
	je	nat_binop__ble
	cmpl	$6, %edi
	je	nat_binop__div
	cmpl	$7, %edi
	je	nat_binop__mod
	cmpl	$9, %edi
	je	nat_binop__land
	cmpl	$10, %edi
	je	nat_binop__lor
	cmpl	$11, %edi
	je	nat_binop__xor
	cmpl	$12, %edi
	je	nat_binop__shl
	cmpl	$13, %edi
	je	nat_binop__shr
	cmpl	$8, %edi
	je	nat_binop__gcd
	jmp	nat_binop__pow
nat_binop__add:
	addq	%rcx, %rax
	jae	nat_binop__mk
	jmp	nat_binop__big2
nat_binop__sub:
	cmpq	%rcx, %rax
	jb	nat_binop__zero
	subq	%rcx, %rax
	jmp	nat_binop__mk
nat_binop__mul:
	mulq	%rcx
	testq	%rdx, %rdx
	je	nat_binop__mk
	jmp	nat_binop__big2
nat_binop__ble:
	cmpq	%rcx, %rax
	jbe	nat_binop__true
	jmp	nat_binop__false
nat_binop__div:
	testq	%rcx, %rcx
	je	nat_binop__zero
	xorl	%edx, %edx
	divq	%rcx
	jmp	nat_binop__mk
nat_binop__mod:
	testq	%rcx, %rcx
	je	nat_binop__h1
	xorl	%edx, %edx
	divq	%rcx
	movq	%rdx, %rax
	jmp	nat_binop__mk
nat_binop__land:
	andq	%rcx, %rax
	jmp	nat_binop__mk
nat_binop__lor:
	orq	%rcx, %rax
	jmp	nat_binop__mk
nat_binop__xor:
	xorq	%rcx, %rax
	jmp	nat_binop__mk
nat_binop__shl:
	testq	%rax, %rax
	je	nat_binop__h1
	movl	$-1, %edx
	cmpq	%rdx, %rcx
	ja	nat_binop__reject
	movq	%rcx, %rdx
	shrq	$3, %rdx
	cmpq	$134217719, %rdx
	ja	nat_binop__reject
	cmpq	$63, %rcx
	ja	nat_binop__big2
	movq	%rax, %rdx
	shlq	%cl, %rdx
	movq	%rdx, %r9
	shrq	%cl, %r9
	cmpq	%rax, %r9
	jne	nat_binop__big2
	movq	%rdx, %rax
	jmp	nat_binop__mk
nat_binop__shr:
	cmpq	$63, %rcx
	ja	nat_binop__zero
	shrq	%cl, %rax
	jmp	nat_binop__mk
nat_binop__gcd:
	testq	%rax, %rax
	je	nat_binop__gcd_done
	movq	%rax, %r9
	movq	%rcx, %rax
	xorl	%edx, %edx
	divq	%r9
	movq	%r9, %rcx
	movq	%rdx, %rax
	jmp	nat_binop__gcd
nat_binop__gcd_done:
	movq	%rcx, %rax
	jmp	nat_binop__mk
nat_binop__pow:
	movl	$-1, %edx
	cmpq	%rdx, %rcx
	ja	nat_binop__reject
	cmpq	$1, %rax
	jbe	nat_binop__pow_base01
	testq	%rcx, %rcx
	je	nat_binop__one
	movq	%rax, %r9
	movl	$134217728, %eax
	xorl	%edx, %edx
	divq	%rcx
	cmpq	$8, %rax
	jb	nat_binop__reject
	movl	$1, %r10d
nat_binop__pow_loop:
	testl	$1, %ecx
	je	nat_binop__pow_sq
	movq	%r10, %rax
	mulq	%r9
	testq	%rdx, %rdx
	jne	nat_binop__big2
	movq	%rax, %r10
nat_binop__pow_sq:
	shrq	%rcx
	testq	%rcx, %rcx
	je	nat_binop__pow_done
	movq	%r9, %rax
	mulq	%r9
	testq	%rdx, %rdx
	jne	nat_binop__big2
	movq	%rax, %r9
	jmp	nat_binop__pow_loop
nat_binop__pow_done:
	movq	%r10, %rax
	jmp	nat_binop__mk
nat_binop__pow_base01:
	testq	%rax, %rax
	jne	nat_binop__one
	testq	%rcx, %rcx
	je	nat_binop__one
	jmp	nat_binop__zero
nat_binop__one:
	movl	$1, %eax
	jmp	nat_binop__mk
nat_binop__zero:
	xorl	%eax, %eax
nat_binop__mk:
	subq	$8, %rsp
	movq	%rax, %rdi
	callq	st_mk_natlit
	addq	$8, %rsp
	retq
nat_binop__h1:
	movq	%rsi, %rax
	retq
nat_binop__beq:
	cmpq	%rdx, %rsi
	jne	nat_binop__false
nat_binop__true:
	movq	728(%r14), %rax
	retq
nat_binop__false:
	movq	736(%r14), %rax
	retq
nat_binop__reject:
	jmp	cl_reject
nat_binop__big2:
	movq	%r8, %rdx
nat_binop__big:
	subq	$8, %rsp
	callq	nat_big
	addq	$8, %rsp
	retq
	.size	nat_binop, .-nat_binop
