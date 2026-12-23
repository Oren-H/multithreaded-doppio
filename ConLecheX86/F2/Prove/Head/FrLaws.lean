import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Prove.Head.RFrHand

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link.Head

namespace ConLecheX86.F2.Prove.Head

theorem frKeeps (L : Lim2) (P : WmP) : FrKeeps L P where
  safe := fun h hx hr hwf hl => safe_frResF2 L (h.base.grow hx) h.at'.2 hr hwf hl
  twin := fun h hwf ht hr hx hwf' hl => by
    obtain ⟨A₂', h1, h2⟩ := twin_frResF2 L h hwf ht hr hx (decodeE_isSome hwf' hl)
    obtain ⟨E, O, tw⟩ := ht.tw (nomatch ·)
    exact ⟨A₂', fun σ => by rw [frameK_eq tw.sim (h.fr.last h.at'.2).1], h1, h2⟩

end ConLecheX86.F2.Prove.Head
