import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.Prove.Store.GenLemmas
import ConLecheX86.Prove.F11.DreadRead
import ConLecheX86.F2.Store.Facts2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F11.G4.P6

open ConLecheX86.Prove.F11
open ConLecheX86.F2.Prove.F11 (viewE_tag viewE_fields)
open ConLecheX86.Prove.F11.Dread (fvarTyP)

theorem inline_fvTy32 {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Handle}
    {v : NodeE} (hv : st.viewE? h = some v) {u : BitVec 32} (hu : u.toNat = h) :
    (if BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0)) = 2#32
      then us.getD (h + 3) 0 else u) = BitVec.ofNat 32 (fvarTyP st h) := by
  have htag : (us.getD h 0).toNat % 256 = tagOf (.e v) := viewE_tag har hv
  have hb : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0)) = BitVec.ofNat 32 (tagOf (.e v)) := by
    apply BitVec.eq_of_toNat_eq
    have hlt : tagOf (.e v) < 256 := by cases v <;> simp [tagOf]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [hb]
  split
  · next hc =>
    cases v with
    | fvar i ty =>
      have hf : u64At us (h + 2) = pack i ty := viewE_fields har hv
      have hfb : FixBounds (.e (.fvar i ty)) :=
        fixBounds_of_live hwf.toWF (ConLecheX86.Link.node?_of_viewE hv) rfl
      simp only [FixBounds] at hfb
      have ht : fvarTyP st h = ty := by simp only [fvarTyP, hv]
      have e := (u64At_pack hf hfb.1 hfb.2).2
      rw [show h + 2 + 1 = h + 3 from rfl] at e
      rw [ht, e]
    | _ => exact absurd hc (by simp only [tagOf]; decide)
  · next hc =>
    have hnf : ∀ i ty, v ≠ .fvar i ty := by
      rintro i ty rfl; exact hc rfl
    have ht : fvarTyP st h = h := by
      unfold fvarTyP; rw [hv]; split
      · next i t e => exact absurd (Option.some.inj e) (hnf i t)
      · rfl
    rw [ht]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, ← hu, Nat.mod_eq_of_lt u.isLt]

end ConLecheX86.F2.Prove.F11.G4.P6
