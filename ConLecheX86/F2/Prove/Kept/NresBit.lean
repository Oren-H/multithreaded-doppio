import ConLecheX86.F2.Prove.Kept.PutLemmas
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Kept.ResWalkLemmas

open Kraken.X64

open ConLecheX86.Model X86WP.Heap ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept

open ConLecheX86.Prove.Kept

/-- **The machine's F_NRES bit is the model's R bit negated** (bit 10 of the header unit), at a live node. -/
theorem nres_eq_resV {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hv : (st.viewE? h).isSome) : nres img.us h = !st.resBit h := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hv
  obtain ⟨ent, hent, -⟩ := Fresh.nodes_of_viewE hv
  have hn := (hok.arena.node h ent hent).1.nres
  have hf : ConLecheX86.Prove.Store.fld (hdrAt img.us h) 10 1 = (img.us.getD h 0).toNat / 1024 % 2 := by
    have hx : (img.us.getD h 0).toNat < 2 ^ 32 := (img.us.getD h 0).isLt
    simp only [ConLecheX86.Prove.Store.fld, hdrAt, BitVec.toNat_setWidth]
    omega
  rw [hf] at hn
  show ((img.us.getD h 0).toNat / 1024 % 2 == 1) = _
  have h2 := Nat.mod_lt ((img.us.getD h 0).toNat / 1024) (show 0 < 2 by decide)
  cases hr : st.resBit h
  · rw [hr] at hn
    have h1 : (img.us.getD h 0).toNat / 1024 % 2 = 1 := by simpa using hn
    rw [h1]; rfl
  · rw [hr] at hn
    have h1 : ¬ (img.us.getD h 0).toNat / 1024 % 2 = 1 := by simpa using hn
    have h0 : (img.us.getD h 0).toNat / 1024 % 2 = 0 := by omega
    rw [h0]; rfl

/-- **The machine's F_NRES bit is the model's R bit negated**. -/
theorem nres_eq_res {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hd : (st.decodeE h).isSome) : nres img.us h = !st.resBit h := by
  obtain ⟨v, hv⟩ := Fresh.viewE_of_decodeE hd
  exact nres_eq_resV hok (by rw [hv]; rfl)

end ConLecheX86.F2.Prove.Kept
