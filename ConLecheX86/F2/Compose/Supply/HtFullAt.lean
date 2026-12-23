import ConLecheX86.F2.Compose.Supply.HclImcMAt
import ConLecheX86.F2.Compose.Supply.CapTiersFam
import ConLecheX86.F2.Prove.F9.ClPartsELM

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.Flush (FlushI)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Compose.OuterCap (smallBit_full)
open ConLecheX86.F2.Compose.ValueM (mapAtOf)

variable [XHost]

namespace ConLecheX86.F2.Compose.Supply.HclImcMAt

theorem hT_fullAt (F : ∀ a : CallArgs, FlushI (MMi a).I)
    (hbnd : ∀ (a : CallArgs) (S B : BitVec 64) (σ : (MMi a).I.P.St) (g : (MMi a).I.G),
      ((F a).bnd S B σ g).small = (g.o.2).small)
    (a : CallArgs) (h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw)
    (σ : (MMi a).I.P.St) (g : (MMi a).I.G) :
    (MMi a).I.V (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) σ g ⊢
      ⌜((F a).bnd (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) σ g).small = 0 ∨
          (F a).Tiled σ g⌝ ∗
        (MMi a).I.V (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) σ g := by
  refine entails_trans (ConLecheX86.F2.Prove.F9.ClCheckJoin.vw_capPureM
    (ConLecheX86.F2.Compose.OuterF11M.outer (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M)
    ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).M (Wof a)
    (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) σ g) (pure_elim (fun hc => ?_))
  exact Entails.pure_right (Or.inl (by rw [hbnd, hc.2.1]; exact smallBit_full h)) (Entails.refl _)

end ConLecheX86.F2.Compose.Supply.HclImcMAt
