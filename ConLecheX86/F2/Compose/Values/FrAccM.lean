import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.Compose.Values.PartFrAcc

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (BootOK Wof Lof)

theorem ConLecheX86.F2.Prove.F0.LayoutMap.LMap.OK.tail_le {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L : Nat}
    (h : M.OK L) : M.tail + M.cPbuf ≤ M.endB :=
  h.inside (M.tail, M.cPbuf) (by
    simp only [ConLecheX86.F2.Prove.F0.LayoutMap.areas, ConLecheX86.F2.Prove.F0.LayoutMap.fixedAreas,
      List.mem_append, List.mem_cons, true_or, or_true])

namespace ConLecheX86.F2.Compose.Values.FrAccM

variable [XHost]

/-- **TAIL may be written**: the map's `cPbuf` bytes at `W' + (mapOf a).tail` lie in the work region. -/
theorem tail_wr {a : CallArgs} (hb : BootOK a) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a)
    (hw : WrOK a.work a.wlen) :
    WrOK (Wof a + BitVec.ofNat 64 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).tail)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cPbuf := by
  refine ConLecheX86.Compose.Values.PartFrAcc.work_wr hb hw ?_
  have hM := (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hok).ok
  exact Nat.le_trans hM.tail_le hM.endB_le

end ConLecheX86.F2.Compose.Values.FrAccM
