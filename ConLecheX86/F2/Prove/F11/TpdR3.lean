import ConLecheX86.F2.Prove.F11.TpdLoop
import ConLecheX86.F2.Prove.F11.Tpd3Hlb
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.TpdModel
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.TpdR3
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.PartTpd
open_if_ns ConLecheX86.Prove.F11.PartTpd
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.PartTpd

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.TargetParamsDefeq
open ConLecheX86.Prove.F11.TargetParamsDefeq (Args cells regs acc sig)
open ConLecheX86.Prove.F11.Code.IbTargetParamsDefeq (code code_eq_text)
open ConLecheX86.Prove.F9 (words32RO_splitB)

variable (T : TierI) [XHost]

omit [XHost] in
theorem igeom_trans3 {x y z : KImg T.V} (h1 : IGeom T x y) (h2 : IGeom T y z) : IGeom T x z :=
  ⟨h1.1.trans h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1, T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1, T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩

omit [XHost] in
/-- **The `has_loose_bvar_in` value link at a knot state**: what `r_c1` needs of the model.  The machine's window
test answered `b` at a state the knot represents and a live handle; then the state is unchanged and the model's
`bvarB coreWalkFuel e` runs there with an answer whose `!= 0` is `b`. -/
def HlbLink : Prop :=
  ∀ {fe : EnvV} {x : KImg T.V} {σ σ' : RState} {e : Handle} {b : Bool},
    KRep T.V fe x σ → LiveE σ.store e → hasLooseBVarInH 0 4294967295 e σ = .ok (b, σ') →
      σ' = σ ∧ ∃ r : Nat, @bvarB RState T.I coreWalkFuel e σ = .ok (r, σ) ∧ (r != 0) = b

omit [XHost] in
/-- The link from the two facts of the view: the bound `≤ 65536` and the saturated walk. -/
theorem hlbLink_of_view (hbv : ConLecheX86.F2.Prove.F11.Tpd3.BvarBound65536 T.V) (hbw : ConLecheX86.F2.Prove.F11.Tpd3.SatWalkOK T) : HlbLink T :=
  fun hrep hlive h => ConLecheX86.F2.Prove.F11.Tpd3.hlb_bvarB T hbv hbw hrep hlive h

end
end ConLecheX86.F2.Prove.F11.PartTpd
