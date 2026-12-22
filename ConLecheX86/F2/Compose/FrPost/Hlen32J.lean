import ConLecheX86.F2.Compose.FrPost.PostJ
import ConLecheX86.Compose.FrPost.Prem
import ConLecheX86.Prove.F1.PgViewC
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86Text.F2
import ConLecheX86.F2.Flush.Tiers2
import ConLecheX86.F2.Prove.Env.InstallW
import ConLecheX86.F2.Prove.Env.FactsOk
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.F1.PiValidate
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.F11.DepthC
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.MentionsC
import ConLecheX86.F2.Prove.F5.Wscoped2C
import ConLecheX86.F2.Prove.Kept.PmPut
import ConLecheX86.F2.Prove.Kept.TypeGet
import ConLecheX86.F2.Prove.Kept.TypePutCJ
import ConLecheX86.F2.Prove.Kept.WcorePut
import ConLecheX86.F2.Prove.Nat.Make
import ConLecheX86.F2.Prove.Nat.NatEntries
import ConLecheX86.F2.Prove.Nat.View
import ConLecheX86.F2.Prove.Pins.RefSpec
import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tpd3Hlb
import ConLecheX86.F2.Prove.F7.DefeqC
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.Infer.GuardSig
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.ProofIrrel
import ConLecheX86.F2.Prove.F7.PropPwLsubSpec
import ConLecheX86.F2.Prove.F7.RecEtaTeleC
import ConLecheX86.F2.Prove.F7.ReduceProjC
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.OuterF11
import ConLecheX86.F2.Compose.OuterFront
import ConLecheX86.F2.Compose.OuterPins
import ConLecheX86.F2.Compose.TierF11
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
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCC16
import ConLecheX86.F2.Prove.F10.FrMainCode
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
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Laws.Basic
import ConLecheX86.F2.Prove.View.Laws.Geom
import ConLecheX86.F2.Prove.View.Laws.KeptStep
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeLaws
import ConLecheX86.Compose.FrPost.PostJ
import ConLecheX86.F2.Prove.F1.PgViewC

open ConLecheX86.Model ConLecheX86.Model.Prep
open_if_ns ConLecheX86.F2.Model
open X86WP (XHost)
open ConLecheX86.Prove.F1.Decl (DeclsOK)
open ConLecheX86.F2.Prove.F1.PgView (lineFc)
open ConLecheX86.F2.Prove.F1.PgView (RestFam)

namespace ConLecheX86.F2.Compose.FrPost.Hlen32J
open_if_ns ConLecheX86.Compose.FrPost.Hlen32J
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.FrPost

variable [XHost]

/-- **The order has no more entries than DECL has records**, at the capped post and every reader. -/
theorem ord_length_leJ {T : F2.Prove.F10.BiInit.BiTabs} {F : RestFam}
    {H : F2.Prove.F10.Prep.HoistSpec} {room : ConLecheX86.Model.Parse.Room}
    {preB : List (BitVec 8)}
    (x : F2.Prove.F10.FrMainC16.Args T F H) (g : F2.Prove.F10.FrMainC16.Out T F H)
    (S B : BitVec 64) (hg : ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ room preB x g S B) :
    g.ord.length ≤ (g.p1.decls ++ g.p3.decls).size := by
  obtain ⟨-, -, -, -, -, hprep, hrange, -⟩ := hg
  have hsz := ConLecheX86.Compose.FrPost.Prem.prepH_size_le hprep
  rw [ConLecheX86.Prove.F10.Hoist.ofOrder_size _ _ hrange] at hsz
  simpa using hsz

/-- **DECL's record count is below `2 ^ 32`** at the capped post and the capped reader: `LOKc.dcap32` through
`DeclsOK.size` and `.nle`. -/
theorem decls_size_ltJ {T : F2.Prove.F10.BiInit.BiTabs} {cap : Nat}
    {H : F2.Prove.F10.Prep.HoistSpec} {room : ConLecheX86.Model.Parse.Room}
    {preB : List (BitVec 8)}
    (x : F2.Prove.F10.FrMainC16.Args T (lineFc cap) H)
    (g : F2.Prove.F10.FrMainC16.Out T (lineFc cap) H)
    (S B : BitVec 64) (hg : ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ room preB x g S B) :
    (g.p1.decls ++ g.p3.decls).size < 2 ^ 32 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hvok, -⟩ := hg
  exact hvok.1.size ▸ Nat.lt_of_le_of_lt hvok.1.nle hvok.2.dcap32

/-- **`hlen32` at the J form**: ORDER's length at the capped post's ghost is below `2 ^ 32`, with nothing left
to supply. -/
theorem hlen32J {T : F2.Prove.F10.BiInit.BiTabs} {cap : Nat}
    {H : F2.Prove.F10.Prep.HoistSpec} {room : ConLecheX86.Model.Parse.Room}
    {preB : List (BitVec 8)}
    (x : F2.Prove.F10.FrMainC16.Args T (lineFc cap) H)
    (g : F2.Prove.F10.FrMainC16.Out T (lineFc cap) H)
    (S B : BitVec 64) (hg : ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ room preB x g S B) :
    g.ord.length < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (ord_length_leJ x g S B hg) (decls_size_ltJ x g S B hg)

end ConLecheX86.F2.Compose.FrPost.Hlen32J
