import ConLecheX86.F2.Compose.Bridge.SFitWhole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.View.SFitM
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Compose.Bridge.Inst1KnotM

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Bridge.L38

variable [XHost]

theorem inst1C_fitM {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {Lb : Nat} (hM : M.Is Lb) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hTV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (nd : Nat) :
    ∀ a t, (ConLecheX86.F2.Prove.F11.Dread.inst1C T nd).acc a t → a.S.toNat + 468 < 2 ^ 64 := by
  obtain ⟨V, K, I, hI, hc⟩ := T
  dsimp only at hTV
  subst hTV
  intro a t hacc
  exact ConLecheX86.F2.Prove.ViewM.sfit_of_keptAccW hM (B := a.B) hacc.1.2.2.2.2

end ConLecheX86.F2.Compose.Bridge.L38
