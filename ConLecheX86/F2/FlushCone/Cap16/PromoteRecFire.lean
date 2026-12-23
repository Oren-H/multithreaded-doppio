import ConLecheX86.FlushCone.Cap16.PromoteRecFire
import ConLecheX86.F2.FlushCone.Cap16.PromoteRecRho
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false

open ConLecheX86.Model

namespace ConLecheX86.F2.Prove.Cap16.RecInv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.RecInv
open ConLecheX86.Prove.Cap16
open_if_ns ConLecheX86.F2.Prove.Cap16 ConLecheX86.Prove.Cap16.RecRho ConLecheX86.F2.Prove.Cap16.RecRho

variable [X86WP.XHost]

theorem ren_lt_sb {sb : Nat} {src st st' : Store} {hs hs' : List Handle} (hwf0 : src.WF2)
    (hl : PromotedList sb src st st' hs hs') (hwf : st.WF2)
    (hlive : ∀ u ∈ hs, sb ≤ u → (src.node? u).isSome) (rho : Handle → Handle)
    (htop : st'.top ≤ sb) {u : Handle} (hu : u ∈ hs) : rhoList rho hs hs' u < sb := by
  have hn := PromotedList.ren_new hwf0 hl hwf hlive rho hu
  by_cases hlt : u < sb
  · rw [hn.2 hlt]; exact hlt
  · exact Nat.lt_of_lt_of_le (hn.1 (Nat.le_of_not_lt hlt)).1 htop

end ConLecheX86.F2.Prove.Cap16.RecInv
