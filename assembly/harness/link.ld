/* link.ld: the layout of every written binary (x86-64). GNU ld reads it through the maker
 * (assembly/tools/maker/mkbin.py, the list LD there):
 *     ld -static -nostdlib --build-id=none ... -T <this file> ... H_*.o W_*.o
 * The written code is alone in segments of its own at fixed places.
 *
 * The written code lies at these places:
 *   .hand.text    written code ONLY (the .text of W_*.o), its own PT_LOAD (R X) at 0x20000000
 *   .hand.rodata  read-only tables of written code ONLY (.rodata of W_*.o), its own PT_LOAD (R) at 0x30000000
 * The harness (C and start.S, no libc: H_*.o) lies at 0x400000.. in PT_LOADs of its own.
 * Written objects have no .data and no .bss (make_binary refuses them): the written code has no writable data.
 * The symbols __hand_{text,ro}_{start,end} name the two spans for the harness's overlap test (main.c
 * regions_apart); they are not written names and add no segment. */
ENTRY(_start)
PHDRS
{
  htext   PT_LOAD FLAGS(5);
  hro     PT_LOAD FLAGS(4);
  hdata   PT_LOAD FLAGS(6);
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
  . = ALIGN(0x1000);
  __hdata_start = .;
  .data : { *(EXCLUDE_FILE(*W_*.o) .data .data.* .got .got.*) } :hdata
  .bss : { *(EXCLUDE_FILE(*W_*.o) .bss .bss.* COMMON) } :hdata
  __hdata_end = .;

  . = 0x20000000;
  .hand.text : { *W_*.o(.text .hand.text) } :wtext
  . = 0x30000000;
  .hand.rodata : { *W_*.o(.rodata .rodata.* .hand.rodata) } :wro

  __hand_text_start = ADDR(.hand.text);
  __hand_text_end = ADDR(.hand.text) + SIZEOF(.hand.text);
  __hand_ro_start = ADDR(.hand.rodata);
  __hand_ro_end = ADDR(.hand.rodata) + SIZEOF(.hand.rodata);

  /DISCARD/ : { *(.comment) *(.note.*) *(.eh_frame) *(.eh_frame_hdr) }
}
