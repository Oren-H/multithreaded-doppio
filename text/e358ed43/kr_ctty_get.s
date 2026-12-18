# @function kr_ctty_get

.text
.globl kr_ctty_get
.type kr_ctty_get, @function
kr_ctty_get:
    movl 24(%r15,%rdi,4), %eax
    retq
.size kr_ctty_get, .-kr_ctty_get
