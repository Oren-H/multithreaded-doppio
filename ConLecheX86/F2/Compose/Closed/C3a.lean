import ConLecheX86Text.Version14
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.PiDomsProof
import ConLecheX86.F2.Compose.F5Walk
import ConLecheX86.F2.Compose.Bridge.Inst1Knot
import ConLecheX86.F2.Compose.Bridge.SFitWhole
import ConLecheX86.F2.Compose.Bridge.LeafReadersB
import ConLecheX86.Compose.Bridge.MakerKnot
import ConLecheX86.Prove.F11.FamForm
import ConLecheX86.F2.Compose.Bridge.MakerLeaf
import ConLecheX86.F2.Compose.Bridge.MkProjK
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F11.NestOccC
import ConLecheX86.F2.Prove.F11.NestOccGo
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeStated
import ConLecheX86.F2.Prove.F9.PinsB.QuotHit
import ConLecheX86.F2.Prove.F9.LpsNodup
import ConLecheX86.F2.Prove.F9.PinEqe2
import ConLecheX86.F2.Prove.F9.PinEqlX2
import ConLecheX86.F2.Prove.F9.PinEqll2
import ConLecheX86.F2.Compose.Bridge.WalkWk

open Kraken.X64

section NestOccGo
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

namespace C3a

end C3a

end ConLecheX86.F2.Compose.Closed
end NestOccGo

section PiDomsWith
open X86WP (XHost XInfixAt)
open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Compose.Closed

end ConLecheX86.F2.Compose.Closed
end PiDomsWith

section CrecMake
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2

namespace ConLecheX86.F2.Compose.Closed

theorem ib_crec_make_closed_c3 {ro : Program} : ∀ [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ro]
    (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)) (nd : Nat),
    (ConLecheX86.F2.Prove.F11.Blk.crecMakeGIC W K I hI hN nd).Meets 0
      (Kraken.Labels.label! "ib_crec_make") := by
  intro _ _ W K I hI hN nd
  obtain ⟨k, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_ib_crec_make
  exact ConLecheX86.F2.Prove.F11.Blk.Stated.ib_crec_make_meets0 W K I hI hN nd hk

end ConLecheX86.F2.Compose.Closed
end CrecMake

section QuotHitAt
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

end ConLecheX86.F2.Compose.Closed
end QuotHitAt

section InstRevGo
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Closed

end ConLecheX86.F2.Compose.Closed
end InstRevGo
