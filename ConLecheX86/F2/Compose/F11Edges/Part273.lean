import ConLecheX86.Compose.F11Edges.Part273
import ConLecheX86.F2.Prove.F11.ReplaceK
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.Nest.EFormKeep
import ConLecheX86.F2.Compose.Bridge.KWofRm
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.F2.Compose.F11Edges.Part273

open Kraken.X64.Parser X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F11 (TierI)

variable [XHost]

theorem g4ReplaceAppsEC_of_replaceAppsK (T : TierI) {nd : Nat} {entry : Int64}
    (h : (ConLecheX86.F2.Prove.F11.ReplaceK.replaceAppsK T nd).Meets 0 entry) :
    (ConLecheX86.F2.Prove.F11.G4.P3.replaceAppsEC T nd).Meets 0 entry :=
  ConLecheX86.F2.Prove.F11.ibEC_of_ibKW T
    (ConLecheX86.F2.Compose.Bridge.B70.ibKW_of_rmC_def T ConLecheX86.Prove.F11.G4.RaA.regs resH
      (fun x => ConLecheX86.Prove.F11.HsRO x.pA x.names) (fun _ => True) nd
      (fun x _ => @replaceAppsF2 RState T.I x.names x.us 0 x.n x.e) (fun _ => True)
      (ConLecheX86.F2.Compose.Bridge.B70.rmC_reindex _ _ _ _ ConLecheX86.Compose.F11Edges.Part273.toRAA
        (fun _ _ _ hr => by
          obtain ⟨h1, h2, h3, h4, h5, h6, _, h8, h9⟩ := hr
          exact ⟨h1, h2, h3, h8, h4, h9, h5, h6⟩)
        (fun _ _ _ hr => hr) (fun _ => rfl) (fun _ hx => hx) (Nat.le_refl _)
        (fun _ _ _ => rfl) h))

end ConLecheX86.F2.Compose.F11Edges.Part273
