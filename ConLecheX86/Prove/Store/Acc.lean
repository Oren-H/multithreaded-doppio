import ConLecheX86.Prove.Store.Views
import ConLecheX86.Prove.Store.BvarView
import X86WP.Policy

open Kraken.X64

open ConLecheX86.Model X86WP

namespace ConLecheX86.Prove.Store

variable [XHost]

/-- The bytes every store function may access: the state block (R0 `S_SIZE` = 4096 bytes), the arena, the
three hot tables. -/
def StoreAcc (B S : BitVec 64) (img : StoreImg) : Prop :=
  WrOK S 4096 ∧ WrOK B (8 * img.ws.length) ∧ WrOK img.tapp.base (4 * img.tapp.n) ∧
    WrOK img.tlam.base (4 * img.tlam.n) ∧ WrOK img.tpi.base (4 * img.tpi.n)

/-- The bytes of the bound-variable table. -/
def BvarAcc (bv : BvarImg) : Prop := WrOK bv.base (4 * 65536)

/-- The facts carry over to an image with the same arena length and the same table geometry. -/
theorem StoreAcc.of_geom {B S : BitVec 64} {img img' : StoreImg} (h : StoreAcc B S img)
    (hlen : img'.ws.length = img.ws.length)
    (htabs : img'.tapp.base = img.tapp.base ∧ img'.tapp.lg = img.tapp.lg ∧ img'.tlam.base = img.tlam.base ∧
      img'.tlam.lg = img.tlam.lg ∧ img'.tpi.base = img.tpi.base ∧ img'.tpi.lg = img.tpi.lg) :
    StoreAcc B S img' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨a1, a2, b1, b2, c1, c2⟩ := htabs
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · rw [hlen]; exact h2
  · simp only [HotImg.n, a1, a2]; exact h3
  · simp only [HotImg.n, b1, b2]; exact h4
  · simp only [HotImg.n, c1, c2]; exact h5

/-- The facts of the image with other arena words (same length, same tables). -/
theorem StoreAcc.of_ws {B S : BitVec 64} {img : StoreImg} (h : StoreAcc B S img) (ws : List (BitVec 64))
    (top : Nat) (hlen : ws.length = img.ws.length) : StoreAcc B S { img with ws := ws, top := top } :=
  h.of_geom hlen ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem BvarAcc.put {bv : BvarImg} (h : BvarAcc bv) (i x : Nat) : BvarAcc (bv.put i x) := h

/-- The pieces of `StoreAcc`, in the form the stepper looks for (a fact of the context per region). -/
theorem StoreAcc.state {B S : BitVec 64} {img : StoreImg} (h : StoreAcc B S img) : WrOK S 4096 := h.1
theorem StoreAcc.arena {B S : BitVec 64} {img : StoreImg} (h : StoreAcc B S img) :
    WrOK B (8 * img.ws.length) := h.2.1
theorem StoreAcc.tapp {B S : BitVec 64} {img : StoreImg} (h : StoreAcc B S img) :
    WrOK img.tapp.base (4 * img.tapp.n) := h.2.2.1
theorem StoreAcc.tlam {B S : BitVec 64} {img : StoreImg} (h : StoreAcc B S img) :
    WrOK img.tlam.base (4 * img.tlam.n) := h.2.2.2.1
theorem StoreAcc.tpi {B S : BitVec 64} {img : StoreImg} (h : StoreAcc B S img) :
    WrOK img.tpi.base (4 * img.tpi.n) := h.2.2.2.2

end ConLecheX86.Prove.Store
