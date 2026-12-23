import ConLecheX86.Prove.F11.Drv.PassRec
import ConLecheX86.Prove.F11.Iota.FlagsAtForms

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLeche (IndFlags)

namespace ConLecheX86.Prove.F11.Drv.TailFA

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv

/-- The field of a flags record that CIF bit `i` carries (bits 9 .. 13 of `cifBits`), `false` at every other bit. -/
def cifSel (f : IndFlags) (i : Nat) : Bool :=
  if i = 9 then f.isImpredicative else if i = 10 then f.isK else if i = 11 then f.hasProjections
  else if i = 12 then f.hasEta else if i = 13 then f.hasLargeElim else false

/-- The bits of `cifBits f`: under the mask 15872 (bits 9 .. 13), the field `cifSel` names. -/
theorem cif_bits_sel (f : IndFlags) :
    ∀ i, i < 32 → (BitVec.ofNat 32 (cifBits f)).getLsbD i = ((15872#32 : BitVec 32).getLsbD i && cifSel f i) := by
  obtain ⟨a, b, c, d, g⟩ := f
  cases a <;> cases b <;> cases c <;> cases d <;> cases g <;> decide

/-- The bits of the mask 15872 are 9 .. 13. -/
theorem mask_bits : ∀ i, i < 32 → (15872#32 : BitVec 32).getLsbD i = true →
    i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by
  decide

/-- **A flags word whose CIF bits are `f`'s** has `cifBits f` under the mask
(`MsFlags`, `ib_flags_at`'s form). -/
theorem cif_mask_of_flagsBits {f : IndFlags} {w : BitVec 32} (h : FlagsBits f w) :
    w &&& 15872#32 = BitVec.ofNat 32 (cifBits f) := by
  obtain ⟨h9, h10, h11, h12, h13⟩ := h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, cif_bits_sel f i hi]
  cases hM : (15872#32 : BitVec 32).getLsbD i with
  | false => simp
  | true =>
    rcases mask_bits i hi hM with rfl | rfl | rfl | rfl | rfl
    · show (w.getLsbD 9 && true) = (true && f.isImpredicative)
      rw [h9, Bool.and_true, Bool.true_and]
    · show (w.getLsbD 10 && true) = (true && f.isK)
      rw [h10, Bool.and_true, Bool.true_and]
    · show (w.getLsbD 11 && true) = (true && f.hasProjections)
      rw [h11, Bool.and_true, Bool.true_and]
    · show (w.getLsbD 12 && true) = (true && f.hasEta)
      rw [h12, Bool.and_true, Bool.true_and]
    · show (w.getLsbD 13 && true) = (true && f.hasLargeElim)
      rw [h13, Bool.and_true, Bool.true_and]

/-- **`Drv.ShapeIn` gives `faView`**: the three word lists are records of the chunks, and they stand for `p` as
`ib_flags_at` reads it. -/
theorem faView_of_shapeIn {R : RO} {a : BitVec 64} {p : BlockShape} {hdr mw cw : List (BitVec 64)}
    (h : Drv.ShapeIn R a p hdr mw cw) : Iota.FlagsAt.Forms.faView R a p := by
  refine ⟨hdr, mw, cw, h.hdrIn, h.mwIn, h.cwIn, ⟨h.hlen, h.k, h.large, h.isProp, h.flags,
    ⟨h.mlen, fun t ht => (h.mem t ht).nidx⟩, ⟨h.mlen, fun t ht => (h.mem t ht).nctors⟩, ?_, ?_⟩⟩
  · rcases hF : p.flags with _ | fl
    · simp only [MsFlags, hF]
    · obtain ⟨hl, hb⟩ := h.fl fl hF
      simp only [MsFlags, hF]
      refine ⟨hl, fun t ht => ?_⟩
      have ht' : t < fl.length := by rw [hl]; exact ht
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht', Option.getD_some]
      exact cif_mask_of_flagsBits (hb t ht')
  · show MsCtorsNF p mw cw
    unfold MsCtorsNF
    intro t ht j hj
    have he := h.mem t ht
    have hc := he.cbound
    exact ⟨by omega, (he.ctor j hj).2⟩

/-- **`hFA` at `faView`**: the pass's SHAPE as the tail holds it (`ShapeRd`) is a SHAPE as `ib_flags_at` reads it. -/
theorem faView_of_shapeRd {R : RO} {b : Blk} {a : BitVec 64} {p : BlockShape} (h : ShapeRd R b a p) :
    Iota.FlagsAt.Forms.faView R a p := by
  obtain ⟨hdr, mw, cw, hin, -⟩ := h
  exact faView_of_shapeIn hin

end ConLecheX86.Prove.F11.Drv.TailFA
