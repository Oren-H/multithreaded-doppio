import ConLecheX86.F2.Compose.FrPost.HalfM
import ConLecheX86.F2.Compose.FrPost.Assemble
import ConLecheX86.F2.Compose.FrPost.HqJ5Stmt
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.OuterCap
import ConLecheX86.F2.Compose.OuterF11
import ConLecheX86.F2.Compose.OuterF11M
import ConLecheX86.F2.Compose.OuterFront
import ConLecheX86.F2.Compose.OuterPins
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Compose.ValueViewsM
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F0.LayoutCapM
import ConLecheX86.F2.Prove.F0.LayoutCellsM
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F0.LayoutJoinM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutMapInit
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCC16
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.FrMainCutsC16
import ConLecheX86.F2.Prove.F10.FrMainPureC16
import ConLecheX86.F2.Prove.F10.FrMainREC16
import ConLecheX86.F2.Prove.F10.HoistSpec
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.ReduceNatC
import ConLecheX86.F2.Prove.F7.UnfoldDefC
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.F9.ClPartsELJ
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelInit
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.Compose.Outer
import ConLecheX86.F2.Prove.PinsC16.Compose.OuterPins
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Laws.Basic
import ConLecheX86.F2.Prove.View.Laws.Geom
import ConLecheX86.F2.Prove.View.Laws.KeptStep
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeLaws
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Store.Views2
import ConLecheX86.Compose.FrPost.LoJ
import ConLecheX86.F2.Model.Layout

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model
open_if_ns ConLecheX86.F2.Model
open ConLecheX86.F2.Model.Layout (W_STACK_LO C_STACK_SLACK W_SMALL_MIN)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.FrPost.LoJ
open_if_ns ConLecheX86.Compose.FrPost.LoJ
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.FrPost

variable [XHost]

omit [XHost] in
/-- **The capped layout's own region does not wrap**: `W' + W_SMALL_MIN ≤ 2 ^ 64` at a call whose capped
`entry_layout` returned. This is `ClEnvGeom.wEnd_of_call` with `W_SMALL_MIN` in
place of `W_END` and `ELM.ElOK` in place of `EL.ElOK` - the same three fields of the call and the same script.
It is written here because no map-side form of it is on the line. -/
theorem wSmall_of_call {a : ConLecheX86.Check.CallArgs}
    (hb : ConLecheX86.Prove.F9.ClCheck.BootOK a)
    (he : F2.Prove.F9.ClCheck.ELM.ElOK a)
    (hs : ConLecheX86.Check.SliceOk a.work a.wlen) :
    (ConLecheX86.Prove.F9.ClCheck.Wof a).toNat + W_SMALL_MIN ≤ 2 ^ 64 := by
  unfold F2.Prove.F9.ClCheck.ELM.ElOK ConLecheX86.Prove.F9.ClCheck.Lof at he
  unfold ConLecheX86.Prove.F9.ClCheck.BootOK at hb
  unfold ConLecheX86.Check.SliceOk at hs
  have hW : (ConLecheX86.Prove.F9.ClCheck.Wof a).toNat =
      a.work.toNat + (ConLecheX86.Prove.F9.ClCheck.padOf a.work).toNat := by
    show (a.work + ConLecheX86.Prove.F9.ClCheck.padOf a.work).toNat = _
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by unfold W_SMALL_MIN at he; omega)]
  rw [hW]
  unfold W_SMALL_MIN at he ⊢
  omega

omit [XHost] in
/-- **`lo_slack_min`'s premise from the capped call**, with room to spare: `W_STACK_LO + C_STACK_SLACK` is
`1074790400` and `W_SMALL_MIN` is `10737418240`, a factor of ten. -/
theorem lo_slack_of_call {a : ConLecheX86.Check.CallArgs}
    (hb : ConLecheX86.Prove.F9.ClCheck.BootOK a)
    (he : F2.Prove.F9.ClCheck.ELM.ElOK a)
    (hs : ConLecheX86.Check.SliceOk a.work a.wlen) :
    (ConLecheX86.Prove.F9.ClCheck.Wof a).toNat + (W_STACK_LO + C_STACK_SLACK) < 2 ^ 64 := by
  have hsm := wSmall_of_call hb he hs
  have hle : W_STACK_LO + C_STACK_SLACK < W_SMALL_MIN := by decide
  omega

theorem loJ (code ro : _root_.Program) (k0 k1 : Nat) :
    ConLecheX86.F2.Compose.FrPost.HqJ5.LoJS code ro k0 k1 := by
  intro T c H a x g hc hxg hpf
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hkeep, -⟩ := hpf
  have hs : (g.wi : ConLecheX86.Prove.F1.PgView.LImg).c.slim =
      (x.wi : ConLecheX86.Prove.F1.PgView.LImg).c.slim := hkeep.1.1
  rw [hs, hxg.slim]
  show (ConLecheX86.Prove.F9.ClCheck.Wof a + BitVec.ofNat 64 W_STACK_LO).toNat + C_STACK_SLACK ≤ _
  exact ConLecheX86.Compose.FrPost.LoJ.lo_slack_min _ (lo_slack_of_call hc.2.1 hc.1 hc.2.2.2.2.1)

end ConLecheX86.F2.Compose.FrPost.LoJ
