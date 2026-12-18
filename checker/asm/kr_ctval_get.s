# @function kr_ctval_get

.text
.globl kr_ctval_get
.type kr_ctval_get, @function
kr_ctval_get:
    movl 28(%r15,%rdi,4), %eax
    retq
.size kr_ctval_get, .-kr_ctval_get
