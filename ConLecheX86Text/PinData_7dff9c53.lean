module

public import AsmRead
public import ConLecheX86.Check.ClosedTail

@[expose] public section

namespace ConLecheX86.Text

asm_file PinData_7dff9c53 from "../text/blocks/ae9a36d1/pn_data.s"
  sha256 "ae9a36d141aacbb741c2b9cd09db8a2d46d97bea93b18d0866d3b0e76d7b133a"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The block's four facts for `closed_text_with`. -/
theorem PinData_7dff9c53.closed :
    ConLecheX86.Check.Closed.BlockFacts PinData_7dff9c53.body (PinData_7dff9c53.labels.map Prod.fst) PinData_7dff9c53.bytes := by
  block_facts PinData_7dff9c53.body

end ConLecheX86.Text
