import ConLecheX86.Hand.PinTie.Len
import ConLecheX86.Hand.PinTie.Scan0
import ConLecheX86.Hand.PinTie.Scan1
import ConLecheX86.Hand.PinTie.Scan2
import ConLecheX86.Hand.PinTie.Scan3
import ConLecheX86.Hand.PinTie.Scan4
import ConLecheX86.Hand.PinTie.Set0
import ConLecheX86.Hand.PinTie.Set1
import ConLecheX86.Hand.PinTie.Set2
import ConLecheX86.Hand.PinTie.Set3
import ConLecheX86.Hand.PinTie.Set4
import ConLecheX86.Hand.PinTie.Slices

namespace ConLecheX86.Hand.PinTie

open ConLeche ConLecheX86.Model.Pins

/-- A slice whose scan is `d` decodes to the value of `d`. -/
theorem variantL_of {bs : List UInt8} {d : PDump} {v : NatOpPinSet} (h1 : scanDumpL bs = some d)
    (h2 : setE d = some v) : variantL bs = some v := by
  simp only [variantL, h1, Option.bind_eq_bind, Option.bind_some, h2]

theorem variant_v0 : variantL dump0 = some natOpPinSet_v0 := variantL_of scan_v0 set_v0
theorem variant_v1 : variantL dump1 = some natOpPinSet_v1 := variantL_of scan_v1 set_v1
theorem variant_v2 : variantL dump2 = some natOpPinSet_v2 := variantL_of scan_v2 set_v2
theorem variant_v3 : variantL dump3 = some natOpPinSet_v3 := variantL_of scan_v3 set_v3
theorem variant_v4 : variantL dump4 = some natOpPinSet_v4 := variantL_of scan_v4 set_v4

/-- **The five pin dumps, each after its length, denote con-leche's pin list.** -/
theorem pinsOfBuf_text : pinsOfBuf ⟨(buf5 dump0 dump1 dump2 dump3 dump4).toArray⟩ = natOpPinSets :=
  pinsOfBuf_natOpPinSets variant_v0 variant_v1 variant_v2 variant_v3 variant_v4
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, len_v0, len_v1,
      len_v2, len_v3, len_v4]; decide)

end ConLecheX86.Hand.PinTie
