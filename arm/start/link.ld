/* link.ld: the layout of doppio-arm (AArch64). One object file with four sections, in the order in which the program of the
 * theorem has them; between them is a gap of any size (X86Arm/Process.lean, restText).
 *
 * The parts lie close together: a branch of AArch64 reaches 128 MB, and for one that does not reach, the linker would put
 * in code of its own (a veneer), of which the theorem says nothing. build.sh checks that it has not.
 * Nothing in the binary is writable. */
ENTRY(_arm_start)
PHDRS
{
  stext   PT_LOAD FLAGS(5);
  sro     PT_LOAD FLAGS(4);
  ctext   PT_LOAD FLAGS(5);
  cro     PT_LOAD FLAGS(4);
  stack   PT_GNU_STACK FLAGS(6);
}
SECTIONS
{
  . = 0x401000;
  .start.text : { *(.start.text) } :stext
  . = 0x410000;
  .start.rodata : { *(.start.rodata) } :sro
  . = 0x1000000;
  .checker.text : { *(.checker.text) } :ctext
  . = 0x2000000;
  .checker.rodata : { *(.checker.rodata) } :cro
  .other : { *(.text .data .bss) }
  ASSERT(SIZEOF(.other) == 0, "something lies outside the four parts")

  /DISCARD/ : { *(.comment) *(.note.*) *(.eh_frame) *(.eh_frame_hdr) }
}
