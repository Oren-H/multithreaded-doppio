import ConLecheX86Text.Version29
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Bridge.B21
import ConLecheX86.F2.Compose.Bridge.MakerKFacts
import ConLecheX86.F2.Compose.Bridge.MakerKnotIntern
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P1GetD
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Compose.Bridge.MakerLeaf
import ConLecheX86.F2.Compose.Bridge.MkProjK
import ConLecheX86.F2.Compose.Bridge.B22
import ConLecheX86.F2.Prove.F11.Leaf.CtorResid
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.G4T.FormerTy
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.F11.Iota.AnnIdentK
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Compose.Bridge.MakerStr
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4.P4SpecE
import ConLecheX86.F2.Prove.F11.G4.P4PinClose
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Compose.Supply.PartSlots
import ConLecheX86.F2.Prove.F7.KnotWc
import ConLecheX86.F2.Prove.F7.Infer.GuardSig
import AsmRead
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.F7.ProofIrrel
import ConLecheX86.F2.Prove.F7.PropIrrel
import ConLecheX86.F2.Prove.F7.RecEtaTeleC
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.PropPwLsubSpec
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.Prove.Kept.PmGet
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Store.TabsZero
import ConLecheX86.F2.Prove.F11.G4T.FormerTyText
import ConLecheX86.F2.Prove.F11.G4.P1GetDText

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Compose.Closed.Part137

variable [XHost]

/-! ## Closed: every store call discharged -/

/-! ## `ib_struct_ctor_resid` -/

/-! ## `ib_nest_holes` -/

/-! ## `ib_class_former_ty` -/

/-! ## `ib_ann_ident` -/

/-! ## `ib_class_majors` -/

theorem found_types_of_withEnv (W : ConLecheX86.F2.Prove.F7.KView) {fe st img e}
    (h : (ConLecheX86.F2.Prove.F7.KView.withEnv W).envOK fe st img e) :
    ∀ n ci, fe.findV st n = some ci → (st.decodeE ci.cv.type).isSome = true :=
  fun n ci hf => (show ConLecheX86.F2.Prove.F7.EnvOKW fe st img e from h).types n ci hf

end ConLecheX86.F2.Compose.Closed.Part137
