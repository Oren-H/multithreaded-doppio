import ConLecheX86.F2.Compose.Bridge.MentAnyH
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Bridge.Alloc
import ConLecheX86.F2.Compose.Bridge.B17
import ConLecheX86.F2.Compose.Bridge.B17K
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Compose.Bridge.DropVars
import ConLecheX86.F2.Compose.Bridge.MakerW
import ConLecheX86.Prove.F11.G0.Contracts2
import ConLecheX86.Prove.F10.Mk0
import ConLecheX86.Prove.Store.GenMakers
import X86WP.Mech.Conseq
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.F2.Compose.Bridge.Inst1
import ConLecheX86.F2.Compose.Bridge.WkGen
import ConLecheX86.F2.Compose.Bridge.Wk
import ConLecheX86.Compose.Bridge.RappK
import ConLecheX86.F2.Compose.Bridge.MentAnyI
import ConLecheX86.Compose.Bridge.MentAnyH
import ConLecheX86.F2.Compose.Bridge.MakerLeaf
import ConLecheX86.F2.Compose.Bridge.MkProjK
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Compose.Bridge.MentAnyK
import ConLecheX86.F2.Compose.Bridge.RfvK
import ConLecheX86.F2.Pilot.NatAdd
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.F11.DepthC
import ConLecheX86.F2.Prove.F11.DpinsCallees
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.MentionsC
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamClosed
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.FreshMeets
import ConLecheX86.F2.Prove.Kept.FreshStep
import ConLecheX86.F2.Prove.Kept.FreshUse
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.PmGet
import ConLecheX86.F2.Prove.Kept.PmPut
import ConLecheX86.F2.Prove.Kept.PmPutWrite
import ConLecheX86.F2.Prove.Kept.PutLemmas
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Kept.TypeGet
import ConLecheX86.F2.Prove.Kept.TypePutC
import ConLecheX86.F2.Prove.Kept.TypePutCJ
import ConLecheX86.F2.Prove.Kept.WcorePut
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.Kept.XPut
import ConLecheX86.F2.Prove.Kept.XPutC
import ConLecheX86.F2.Prove.Kept.XPutFind
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenFix2
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.Insert
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Prove.Walk.LiftModel
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86Text.F11G0_1
import AsmRead
import ConLecheX86.Compose.Bridge.Alloc
import ConLecheX86.Compose.Bridge.B17
import ConLecheX86.Prove.F11.TierKeep
import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.M4b.Proof.Install
import ConLecheX86.Compose.Bridge.Inst1
import ConLecheX86.Compose.Bridge.MentAnyI
import ConLecheX86.Compose.Bridge.MakerKnot
import ConLecheX86.Compose.Bridge.WalkFuelK

open Kraken.X64

namespace ConLecheX86.F2.Compose.F11Edges.Part84
open_if_ns ConLecheX86.Compose.F11Edges.Part84
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.F11Edges

open Kraken.X64.Parser X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11 hiding TierI
open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

/-! ## `ib_alloc` in the native form: the field fact as it stands -/

/-- `ib_rec_fire → ib_alloc`. -/
theorem edge_ib_rec_fire__ib_alloc
    (f_alloc : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k →
      ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat) {k_al : Nat} (p_alloc : XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k_al) :
    (ConLecheX86.F2.Prove.F11.G2.allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc") :=
  F2.Compose.Bridge.allocIC_of_ibAllocC T nd (f_alloc p_alloc)

theorem edge_ib_rec_fire__ib_strip_pis_body
    (f_strip_pis_body : ∀ (σ : Type) [IndCtx σ] {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_strip_pis k →
      (F2.Prove.F11.G0.stripPisBodyC σ).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat) {k_sp : Nat} (p_strip_pis : XInfixAt ConLecheX86.Text.F2.fn.ib_strip_pis k_sp) :
    (stripPisBodyIC T nd).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body") :=
  F2.Compose.Bridge.B17.stripPisBodyIC_of_stripPisBodyC (T := T) (Nat.zero_le nd)
    (@f_strip_pis_body RState T.I k_sp p_strip_pis)

/-! ## `ib_mentions_any` in P7's H-slot `ibWC` form: bridge `MentAnyH.mentionsAnyHIC_of_mentAnyC` -/

end ConLecheX86.F2.Compose.F11Edges.Part84
