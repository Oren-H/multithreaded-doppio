import ConLecheX86.Hand.PinTie.NoStr0
import ConLecheX86.Hand.PinTie.NoStr1
import ConLecheX86.Hand.PinTie.NoStr2
import ConLecheX86.Hand.PinTie.NoStr3
import ConLecheX86.Hand.PinTie.NoStr4
import ConLecheX86.Hand.PinTie.Set0
import ConLecheX86.Hand.PinTie.Set1
import ConLecheX86.Hand.PinTie.Set2
import ConLecheX86.Hand.PinTie.Set3
import ConLecheX86.Hand.PinTie.Set4

namespace ConLecheX86.Hand.PinTie

open ConLeche ConLecheX86.Model ConLecheX86.Model.Pins

/-- **No term of con-leche's pin variants has a string literal.** -/
theorem pinsNoStr_natOpPinSets : PinsNoStr natOpPinSets := by
  intro ps hps
  unfold natOpPinSets at hps
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hps
  rcases hps with rfl | rfl | rfl | rfl | rfl
  · exact setE_noStr noStr_v0 set_v0
  · exact setE_noStr noStr_v1 set_v1
  · exact setE_noStr noStr_v2 set_v2
  · exact setE_noStr noStr_v3 set_v3
  · exact setE_noStr noStr_v4 set_v4

end ConLecheX86.Hand.PinTie
