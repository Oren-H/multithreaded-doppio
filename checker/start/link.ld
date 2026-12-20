/* link.ld: the layout of the binary (x86-64). GNU ld reads it through the maker
 * (checker/maker/mkbin.py, the list LD there):
 *     ld -static -nostdlib --build-id=none ... -T <this file> ... H_*.o W_*.o
 *
 * The written code is alone in segments of its own at fixed places:
 *   .hand.text    written code ONLY (the .text of W_*.o), its own PT_LOAD (R X) at 0x20000000
 *   .hand.rodata  read-only tables of written code ONLY (.rodata of W_*.o), its own PT_LOAD (R) at 0x30000000
 * The start code (_start.s and os.s, assembly: H_*.o) lies from 0x401000 in two PT_LOADs of its own: its code and its
 * read-only data (the texts of its messages).
 * Nothing in the binary is writable: written objects have no .data and no .bss (the maker refuses them), and the
 * ASSERT below refuses a start code that has any. */
ENTRY(_start)
PHDRS
{
  htext   PT_LOAD FLAGS(5);
  hro     PT_LOAD FLAGS(4);
  wtext   PT_LOAD FLAGS(5);
  wro     PT_LOAD FLAGS(4);
  stack   PT_GNU_STACK FLAGS(6);
}
SECTIONS
{
  . = 0x401000;
  .text : { *(EXCLUDE_FILE(*W_*.o) .text .text.*) } :htext
  . = ALIGN(0x1000);
  .rodata : { *(EXCLUDE_FILE(*W_*.o) .rodata .rodata.*) } :hro
  .hwritable : { *(.data .data.* .got .got.* .bss .bss.* COMMON) } :hro
  ASSERT(SIZEOF(.hwritable) == 0, "the start code has writable data; the binary is to have none")

  . = 0x20000000;
  .hand.text : { *W_*.o(.text .hand.text) } :wtext
  . = 0x30000000;
  .hand.rodata : { *W_*.o(.rodata .rodata.* .hand.rodata) } :wro

  /DISCARD/ : { *(.comment) *(.note.*) *(.eh_frame) *(.eh_frame_hdr) }
}
