import ConLecheX86.Compose.Bridge.LitShapeK
import ConLecheX86.Compose.Bridge.RefineRes
import ConLecheX86.Prove.F11.G4.LsDecNs
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.M4a.PinnedLink
import ConLecheX86.F2.Compose.Bridge.PinViewWhole
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.LitShapeChain
import ConLecheX86.F2.Prove.F1.ApplyLN
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F9.PinRO.Eql2
import ConLecheX86.F2.Prove.F9.PinRO.Eqll2
import ConLecheX86.F2.Prove.F9.PinRO.EqeEntry2
import ConLecheX86.F2.Prove.F9.PinRO.EqeTwo2
import ConLecheX86.F2.Prove.F9.PinsB.LitShape

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F11
open ConLecheX86.Compose.Bridge.RefineRes (meets_refine_res)
open ConLecheX86.Compose.Bridge.LitShapeK (pre_ent post_ent resB_toNat)

namespace ConLecheX86.F2.Compose.Bridge.LitShapeK

def LsTop (T : ConLecheX86.F2.Prove.F11.TierI) : Prop :=
  ∀ {fe : EnvV} {st : Store} {hs : List (BitVec 32)} {s : RState} {cv : CValH} {v : ConLeche.ConstantVal},
    s.store.WF → ConLecheX86.Prove.View.HOKW fe st hs → st.Ext s.store → s.store.decCV cv = some v →
    ConLeche.litShapeOk (.axiomInfo v) = true →
    (@litShapeOkF2 RState T.I (.axiomInfo cv)) s = .ok (true, s)

theorem lsTop (T : ConLecheX86.F2.Prove.F11.TierI) : LsTop T :=
  ConLecheX86.F2.Prove.F11.G4.LitShapeChain.lsTop_form T

variable [XHost]

end ConLecheX86.F2.Compose.Bridge.LitShapeK

/-! Axiom guards: every theorem of this file on the three standard axioms. -/
