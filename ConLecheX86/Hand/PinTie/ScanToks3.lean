import ConLecheX86.Hand.PinTie.ScanToksCmd

/-! # The pin tie: the pieces of dump 3 -/

namespace ConLecheX86.Hand.PinTie

#scan_toks dump3

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
/-- The pieces, joined, are the dump. -/
theorem bytesOf_toks3 : bytesOf dump3.toks = dump3 := by
  delta dump3.toks dump3
  simp only [bytesOf, List.append_assoc, List.append_nil, List.append_eq, take_append_drop_append,
    List.take_append_drop]

end ConLecheX86.Hand.PinTie
