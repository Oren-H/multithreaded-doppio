import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.Bridge.FrAccBiRo
import ConLecheX86.F2.Compose.Bridge.FrPreGhostM
import ConLecheX86.F2.Compose.Bridge.FrPreViM
import ConLecheX86.F2.Prove.F10.BiInit.Acc246M
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutCapM
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.HoistSpec
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check
open X86WP (XHost)
open ConLecheX86.Engine (xhostOf)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_full)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)
open ConLecheX86.F2.Model.Layout (W_END)
open ConLecheX86.F2.Prove.F10.BiInit (ArgsAcc wholeT)
open ConLecheX86.Prove.F10.BiInit (stepsA nstepsA strlenA strsA)

namespace ConLecheX86.F2.Compose.Bridge.FrAccBiM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

open ConLecheX86.Text.Version14 (rodata)
open ConLecheX86.F2.Compose.Bridge.FrAccBiRo

section Gen
variable [XHost]

/-- **`bi_init`'s access facts at the mapped entry ghost**, the four `.rodata` reads as premises. The old
`argsAcc_xg_of` with the arena base, the layout test and the ghost over the call's own map. -/
theorem argsAcc_xg_of {a : CallArgs} {e : MachineData}
    (h14 : e.regs.r14.toBitVec = Wof a)
    (h15 : e.regs.r15.toBitVec = F2.Prove.F9.ClCheck.ELM.B a)
    (hb : BootOK a) (hel : ElOK a) (hw : WrOK a.work a.wlen)
    (hst : RdOK stepsA (8 * 1686)) (hn : RdOK nstepsA 8) (hl : RdOK strlenA 8) (hs : RdOK strsA 391) :
    ArgsAcc (ConLecheX86.F2.Compose.Bridge.FrPreGhostM.xg (mapOf a) wholeT ConLecheX86.F2.Compose.Bridge.FrPreViM.xvi a).bi e := by
  refine ⟨?_, ?_, ?_, ?_, hn, hl, ?_⟩
  · rw [h15, h14, ConLecheX86.F2.Compose.Bridge.FrPreGhostM.xg_bi_img]
    exact ConLecheX86.F2.Prove.F10.BiInit.AccM.storeAcc_img0 hb hel hw a.b.size
  · rw [ConLecheX86.F2.Compose.Bridge.FrPreGhostM.xg_bi_vi]
    exact ConLecheX86.F2.Compose.Bridge.FrPreViM.xvi_acc hb hel hw _
  · rw [h14]
    exact ConLecheX86.F2.Prove.F10.BiInit.AccM.hArea_wr hb hel hw
  · show RdOK stepsA (8 * (ConLecheX86.Model.Builtin.biSteps.map (BitVec.ofNat 64)).length)
    rw [List.length_map, biSteps_length]
    exact hst
  · show RdOK strsA ConLecheX86.Model.Builtin.biStrs.length
    rw [biStrs_length]
    exact hs

end Gen

end ConLecheX86.F2.Compose.Bridge.FrAccBiM
