// pins.S: the harness's default pin buffer: con-leche's own four pin dumps (pins/ORIGIN.md), each preceded by
// its byte length as one 64-bit little-endian word, concatenated.
// Part of the harness: outside the theorems.
// Assembled with the harness directory on the include path (gcc -c -Wa,-I,<harness dir>).
        .section .rodata
        .globl  h_pins_data
        .globl  h_pins_end
        .p2align 4
h_pins_data:
        .quad   1f - 0f
0:      .incbin "pins/leanprover-lean4-nightly-nightly-2026-11-16.json"
1:      .quad   3f - 2f
2:      .incbin "pins/leanprover-lean4-nightly-nightly-2026-09-10.json"
3:      .quad   5f - 4f
4:      .incbin "pins/leanprover-lean4-v4.34.0-rc2.json"
5:      .quad   7f - 6f
6:      .incbin "pins/leanprover-lean4-v4.33.0.json"
7:
h_pins_end:
        .section .note.GNU-stack,"",@progbits
