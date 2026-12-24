import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Compose.Bridge.Alloc
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LargeElim
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamRecsEC
import ConLecheX86.F2.Prove.F11.DpinsSpec
import ConLecheX86.F2.Prove.F11.DpinsCallees
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DgenOvlLaw
import ConLecheX86.F2.Prove.F11.DgenPopLaw
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.ConsEnvKeep
import ConLecheX86.F2.Prove.F11.G2.ConsAfterDescCheck
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P3NfsE
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.G4.P5Spec
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G4.P7Stated
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.Hand.F2.Compose.TierF11R

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Compose.Closed.Part277

theorem ib_cons_ctors_closed_of [XHost]
    (f_alloc : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat) {k k_al : Nat}
    (p_cons_ctors : XInfixAt ConLecheX86.Text.F2.fn.ib_cons_ctors k)
    (p_alloc : XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k_al)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)
    (CR : T.V.Env → BitVec 64 → CInfoH → Prop)
    (hcm : (ConLecheX86.F2.Prove.F11.G2.crecMakeECK T L CR nd).Meets 0 (Kraken.Labels.label! "ib_crec_make"))
    (hpu : (ConLecheX86.F2.Prove.F11.G2.ovlPushECK T L CR nd).Meets 0 (Kraken.Labels.label! "ovl_push")) :
    (ConLecheX86.F2.Prove.F11.G2.consEC T L nd).Meets 0 (Kraken.Labels.label! "ib_cons_ctors") :=
  ConLecheX86.F2.Prove.F11.G2.ConsAfterDescCheck.ib_cons_ctors_meets_keep T p_cons_ctors nd L CR
    (ConLecheX86.F2.Compose.Bridge.allocIC_of_ibAllocC T nd (f_alloc p_alloc)) hcm hpu

end ConLecheX86.F2.Compose.Closed.Part277
