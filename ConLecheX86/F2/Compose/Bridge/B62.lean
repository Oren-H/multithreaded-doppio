import ConLecheX86.F2.Compose.Bridge.KWofRm
import ConLecheX86.F2.Prove.F9.ResolveC
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.Tier

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Bridge.B62

/-- **B62**: `all_lparams_defined` meeting `allLPDN T nd` meets `allLPRG T nd`, at the same need, reservation and
entry. -/
theorem allLPRG_of_allLPDN [XHost] {T : ConLecheX86.F2.Prove.F11.TierI} {nd d : Nat} {entry : Int64}
    (h : (ConLecheX86.F2.Prove.F9.Resolve.allLPDN T nd).Meets d entry) :
    (ConLecheX86.F2.Prove.F11.G2.allLPRG T nd).Meets d entry :=
  ConLecheX86.F2.Compose.Bridge.B70.rmC_reindex _ _ _ _
    (fun y : ConLecheX86.Prove.F11.G2.LpsRE => (⟨y.L, y.lps, y.e⟩ : ConLecheX86.Prove.F9.Resolve.LpsArg))
    (fun _ _ _ hr => hr) (fun _ _ _ hr => hr) (fun _ => rfl) (fun _ hx => hx) (Nat.le_refl _)
    (fun _ _ _ => rfl) h

end ConLecheX86.F2.Compose.Bridge.B62
