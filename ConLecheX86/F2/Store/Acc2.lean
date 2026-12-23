import ConLecheX86.F2.Store.Views2
import ConLecheX86.Prove.Store.Acc

open Kraken.X64

open ConLecheX86.Model X86WP

namespace ConLecheX86.Prove.Store

variable [XHost]

/-- The bytes every store function may access, second form. -/
def StoreAcc2 (B S : BitVec 64) (img : StoreImg2) : Prop :=
  WrOK S 4096 ∧ WrOK B (4 * img.us.length) ∧ WrOK img.tapp.base (4 * img.tapp.n) ∧
    WrOK img.tlam.base (4 * img.tlam.n) ∧ WrOK img.tpi.base (4 * img.tpi.n)

/-- The bytes of a side table (T1M or T2M): `8 * n` at its base. -/
def SideAcc (t : SideImg) : Prop := WrOK t.base (8 * t.n)

/-- The facts carry over to an image with the same arena length and the same table geometry. -/
theorem StoreAcc2.of_geom {B S : BitVec 64} {img img' : StoreImg2} (h : StoreAcc2 B S img)
    (hlen : img'.us.length = img.us.length)
    (htabs : img'.tapp.base = img.tapp.base ∧ img'.tapp.lg = img.tapp.lg ∧ img'.tlam.base = img.tlam.base ∧
      img'.tlam.lg = img.tlam.lg ∧ img'.tpi.base = img.tpi.base ∧ img'.tpi.lg = img.tpi.lg) :
    StoreAcc2 B S img' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨a1, a2, b1, b2, c1, c2⟩ := htabs
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · rw [hlen]; exact h2
  · simp only [HotImg.n, a1, a2]; exact h3
  · simp only [HotImg.n, b1, b2]; exact h4
  · simp only [HotImg.n, c1, c2]; exact h5

/-- The facts of the image with other arena units (same length, same tables). -/
theorem StoreAcc2.of_us {B S : BitVec 64} {img : StoreImg2} (h : StoreAcc2 B S img) (us : List (BitVec 32))
    (top : Nat) (hlen : us.length = img.us.length) : StoreAcc2 B S { img with us := us, top := top } :=
  h.of_geom hlen ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A `Grow2` keeps the facts. -/
theorem StoreAcc2.of_grow {B S : BitVec 64} {img img' : StoreImg2} (h : StoreAcc2 B S img) (hg : Grow2 img img') :
    StoreAcc2 B S img' := h.of_geom hg.len hg.tabs

/-- The pieces of `StoreAcc2`, in the form the stepper looks for (a fact of the context per region). -/
theorem StoreAcc2.state {B S : BitVec 64} {img : StoreImg2} (h : StoreAcc2 B S img) : WrOK S 4096 := h.1
theorem StoreAcc2.arena {B S : BitVec 64} {img : StoreImg2} (h : StoreAcc2 B S img) :
    WrOK B (4 * img.us.length) := h.2.1
theorem StoreAcc2.tapp {B S : BitVec 64} {img : StoreImg2} (h : StoreAcc2 B S img) :
    WrOK img.tapp.base (4 * img.tapp.n) := h.2.2.1

end ConLecheX86.Prove.Store
