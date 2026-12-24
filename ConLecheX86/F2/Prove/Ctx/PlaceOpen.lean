import ConLecheX86.F2.Prove.Ctx.PlaceTab
import ConLecheX86.F2.Prove.Ctx.CtxOpenC
import ConLecheX86.F2.Prove.Ctx.CtxSteps

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Ctx

theorem padTo_get {l : List Handle} {d p : Nat} (hp : p < d) (hl : p < l.length) : (padTo l d)[p]? = l[p]? := by
  rcases Nat.lt_or_ge l.length d with h | h
  · unfold padTo
    rw [List.take_of_length_le (Nat.le_of_lt h), List.getElem?_append_left hl]
  · rw [padTo_le h, List.getElem?_take_of_lt hp]

/-- **A place is opened** (`d` below the depths without names): its number and those of the places filled below it are 0, the others are what they were. -/
theorem PlaceTab.opened {st st' : Store} {l : List Handle} {ser : BitVec 64} {sers sers' tab : List (BitVec 64)} (hwf : st.WF) (hx : Ext st st') (h : PlaceTab st l ser sers tab) {d : Nat} {v : Handle}
    (hd : d < 65536) (hl : sers'.length = 65536) (h0 : ∀ p, l.length ≤ p → p < d → sers'.getD p 0#64 = 0#64) (h1 : sers'.getD d 0#64 = 0#64)
    (h2 : ∀ p, p < l.length → p < d → sers'.getD p 0#64 = sers.getD p 0#64) (h3 : ∀ p, p < 65536 → (sers'.getD p 0#64).toNat ≤ ser.toNat) :
    PlaceTab st' (openedAt l d v) ser sers' tab := by
  have hop : openedAt l d v = padTo l d ++ [v] := by unfold openedAt; rw [ite_eq_left hd]
  have hlen : (padTo l d).length = d := padTo_length l d
  refine ⟨hl, h.lenT, h3, h.slot, fun i hi hk hp hn => ?_⟩
  obtain ⟨-, hnz, -⟩ := h.slot i hi hk
  rw [hop, List.length_append, hlen, List.length_singleton] at hp
  have hpd : pPlc tab i < d := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with h4 | h4
    · exact h4
    · rw [h4, h1] at hn; exact absurd hn.symm hnz
  have hpl : pPlc tab i < l.length := by
    refine Nat.lt_of_not_le fun h4 => ?_
    rw [h0 _ h4 hpd] at hn
    exact absurd hn.symm hnz
  rw [h2 _ hpl hpd] at hn
  have hs := (h.claim i hi hk hpl hn).ext hwf hx
  refine ⟨hs.live, fun w hw => ?_⟩
  rcases hs.at_ w hw with ⟨p, hp1, hp2⟩ | h5
  · refine Or.inl ⟨p, hp1, ?_⟩
    have hpp : p < d := Nat.lt_of_le_of_lt hp1 hpd
    rw [hop, List.getElem?_append_left (by rw [hlen]; exact hpp), padTo_get hpp (Nat.lt_of_le_of_lt hp1 hpl)]
    exact hp2
  · exact Or.inr h5

end ConLecheX86.F2.Prove.Ctx
