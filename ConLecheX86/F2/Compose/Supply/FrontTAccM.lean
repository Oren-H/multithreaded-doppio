import ConLecheX86.Compose.Values.PartFrAcc
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.View.WholeM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F9.ClPartsELM

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK)

namespace ConLecheX86.F2.Compose.Supply.FrontTAccM

variable [XHost]

theorem limb_wr {a : CallArgs} (hb : BootOK a) (hel : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a)
    (hw : WrOK a.work a.wlen) (n : Nat) (hn : 8 * n ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cLimb) :
    WrOK (ConLecheX86.Prove.View.WholeM.limbW (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap (Wof a))
      (8 * n) := by
  have hok := (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hel).ok
  have hin : (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).limb + (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cLimb ≤
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).endB :=
    hok.inside ((ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).limb,
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cLimb)
      (by simp only [ConLecheX86.F2.Prove.F0.LayoutMap.areas, ConLecheX86.F2.Prove.F0.LayoutMap.fixedAreas,
        List.mem_append, List.mem_cons, true_or, or_true])
  have hend := hok.endB_le
  have hle : (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).limb + 8 * n ≤ Lof a := by omega
  exact ConLecheX86.Compose.Values.PartFrAcc.work_wr hb hw hle

theorem limb_wr_full {a : CallArgs} (hb : BootOK a) (hel : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a)
    (hw : WrOK a.work a.wlen) :
    WrOK (ConLecheX86.Prove.View.WholeM.limbW (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap (Wof a))
      (8 * (List.replicate ((ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cLimb / 8) (0 : BitVec 64)).length) := by
  rw [List.length_replicate]
  exact limb_wr hb hel hw _ (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)

end ConLecheX86.F2.Compose.Supply.FrontTAccM
