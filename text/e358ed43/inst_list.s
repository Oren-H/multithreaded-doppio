# @function inst_list

.text
.globl inst_list
.type inst_list, @function
inst_list:
    jmp inst_rev_range_m
.size inst_list, .-inst_list
