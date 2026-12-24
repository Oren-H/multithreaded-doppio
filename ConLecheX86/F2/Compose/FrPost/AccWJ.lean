import ConLecheX86.F2.Compose.FrPost.PostJ
import ConLecheX86.Compose.Values.PartFrAcc
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.F9.ArenaUnitsC
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.OuterF11M
import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F0.LayoutCapM
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F0.LayoutJoinM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCC16
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ClPartsELJ
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK GrantAcc)

namespace ConLecheX86.F2.Compose.FrPost.AccWJ
open_if_ns ConLecheX86.Compose.FrPost.AccWJ
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.FrPost

variable [XHost]

theorem accWJ {code ro : _root_.Kraken.X64.Program} {k0 k1 : Nat} {a : CallArgs}
    (hc : ConLecheX86.F2.Compose.FrPost.PostJ.FrCallJ code ro k0 k1 a) :
    ConLecheX86.Prove.F9.IfaceWholeM.AccW (F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap (Wof a)
      (F2.Prove.F9.ClCheck.ELM.B a) := by
  obtain ⟨hok, hb, -, -, -, -, -, hg, -⟩ := hc
  refine ConLecheX86.Prove.F9.IfaceWholeM.AccW.of_wr ?_ ((F2.Prove.F9.ClCheck.ELM.mapOf_is hok).ok.inside _ (ConLecheX86.F2.Compose.OuterF11M.ib_mem_areas _))
    (Nat.le_trans (by decide) (F2.Prove.F9.ClCheck.ELM.mapOf_is hok).small_le_endB)
    (F2.Prove.F9.ClCheck.ELM.mapOf_is hok).ok.limit_le (ConLecheX86.F2.Prove.F9.ClCheckCap.arena_words_endB (F2.Prove.F9.ClCheck.ELM.mapOf_is hok)) rfl
  have hL : (F2.Prove.F9.ClCheck.ELM.mapOf a).endB ≤ Lof a :=
    (F2.Prove.F9.ClCheck.ELM.mapOf_is hok).ok.endB_le
  have h := ConLecheX86.Compose.Values.PartFrAcc.work_wr hb hg.2.2.2.1 (off := 0)
    (n := (F2.Prove.F9.ClCheck.ELM.mapOf a).endB) (by omega)
  rwa [BitVec.add_zero] at h

end ConLecheX86.F2.Compose.FrPost.AccWJ
