module

public import Doppio.Bytes.Section
public import Doppio.Bytes.Binary.Rows0
public import Doppio.Bytes.Binary.Rows1
public import Doppio.Bytes.Binary.Rows2
public import Doppio.Bytes.Binary.Rows3
public import Doppio.Bytes.Binary.Rows4
public import Doppio.Bytes.Binary.Rows5

/-!
# The binary as one file, and its sections

`Doppio.binary` holds the 4997416 bytes of the checker's binary,
sha256 `ad803a392c206e5ace44983dac0fac5e2b6b59371b280e47b41e69c58fa17bfa`
(the theorem `Doppio.binary_sha256` says so). The four sections are the four loaded segments of its program headers.

Written by `bytes_layer.py`; not to be edited.
-/

@[expose] public section

namespace Doppio

/-- **The checker's binary**: every byte of the file. -/
def binary : File where
  size := 4997416
  rows := [
    Bytes.Binary.row0, Bytes.Binary.row1, Bytes.Binary.row2, Bytes.Binary.row3, Bytes.Binary.row4,
    Bytes.Binary.row5, Bytes.Binary.row6, Bytes.Binary.row7, Bytes.Binary.row8, Bytes.Binary.row9,
    Bytes.Binary.row10, Bytes.Binary.row11, Bytes.Binary.row12, Bytes.Binary.row13, Bytes.Binary.row14,
    Bytes.Binary.row15, Bytes.Binary.row16, Bytes.Binary.row17, Bytes.Binary.row18, Bytes.Binary.row19,
    Bytes.Binary.row20, Bytes.Binary.row21, Bytes.Binary.row22, Bytes.Binary.row23, Bytes.Binary.row24,
    Bytes.Binary.row25, Bytes.Binary.row26, Bytes.Binary.row27, Bytes.Binary.row28, Bytes.Binary.row29,
    Bytes.Binary.row30, Bytes.Binary.row31, Bytes.Binary.row32, Bytes.Binary.row33, Bytes.Binary.row34,
    Bytes.Binary.row35, Bytes.Binary.row36, Bytes.Binary.row37, Bytes.Binary.row38, Bytes.Binary.row39,
    Bytes.Binary.row40, Bytes.Binary.row41, Bytes.Binary.row42, Bytes.Binary.row43, Bytes.Binary.row44,
    Bytes.Binary.row45, Bytes.Binary.row46, Bytes.Binary.row47, Bytes.Binary.row48, Bytes.Binary.row49,
    Bytes.Binary.row50, Bytes.Binary.row51, Bytes.Binary.row52, Bytes.Binary.row53, Bytes.Binary.row54,
    Bytes.Binary.row55, Bytes.Binary.row56, Bytes.Binary.row57, Bytes.Binary.row58, Bytes.Binary.row59,
    Bytes.Binary.row60, Bytes.Binary.row61, Bytes.Binary.row62, Bytes.Binary.row63, Bytes.Binary.row64,
    Bytes.Binary.row65, Bytes.Binary.row66, Bytes.Binary.row67, Bytes.Binary.row68, Bytes.Binary.row69,
    Bytes.Binary.row70, Bytes.Binary.row71, Bytes.Binary.row72, Bytes.Binary.row73, Bytes.Binary.row74,
    Bytes.Binary.row75, Bytes.Binary.row76]

namespace Bytes.Binary

/-- The segment of the section `.text`: 890 bytes at the address `0x401000`, from the offset `0x1000` of the file. -/
def startTextSegment : Segment := ⟨1, 5, 0x1000, 0x401000, 890, 890⟩

/-- The section `.text`. -/
def startText : Section := startTextSegment.section binary

/-- The segment of the section `.rodata`: 497 bytes at the address `0x402000`, from the offset `0x2000` of the file. -/
def startRodataSegment : Segment := ⟨1, 4, 0x2000, 0x402000, 497, 497⟩

/-- The section `.rodata`. -/
def startRodata : Section := startRodataSegment.section binary

/-- The segment of the section `.hand.text`: 252718 bytes at the address `0x20000000`, from the offset `0x3000` of the file. -/
def textSegment : Segment := ⟨1, 5, 0x3000, 0x20000000, 252718, 252718⟩

/-- The section `.hand.text`. -/
def text : Section := textSegment.section binary

/-- The segment of the section `.hand.rodata`: 4442672 bytes at the address `0x30000000`, from the offset `0x41000` of the file. -/
def rodataSegment : Segment := ⟨1, 4, 0x41000, 0x30000000, 4442672, 4442672⟩

/-- The section `.hand.rodata`. -/
def rodata : Section := rodataSegment.section binary

/-- Every number of the file is a number of 1024 bytes. -/
theorem binary_wf : binary.WF := File.wf_of_ok (by decide +kernel)

end Bytes.Binary

end Doppio
