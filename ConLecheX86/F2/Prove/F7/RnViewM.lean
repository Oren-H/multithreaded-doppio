import ConLecheX86.F2.Prove.F7.ReduceNatC
import ConLecheX86.Prove.View.HFacts
import ConLecheX86.F2.Prove.View.WholeM

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLeche.Cached
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)

namespace ConLecheX86.F2.Prove.F7.ReduceNat.ViewFlagsM

variable [XHost]

/-- **The exact operation flags at the whole view over the map**: `RnFacts`' third conjunct, from the view's
environment part `wEnvOK`'s `flagsX` (the map does not move it). -/
theorem rn_flags_whole (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (fe : EnvV)
    (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (σ : RState)
    (h : ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ) :
    ∀ (c : Handle) (v : NodeN), σ.store.node? c = some (.n v) → ∀ op : NatBinOp,
      natBinOpOfH? fe c = some op ↔ (u64At x.img.us (c + 4) >>> 32).toNat % 32 = op.ctorIdx + 9 :=
  h.2.2.1.flagsX

theorem rn_byte_flags_whole (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (fe : EnvV)
    (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (σ : RState)
    (h : ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ) :
    ∀ (c : Handle) (v : NodeN), σ.store.node? c = some (.n v) →
      ((u64At x.img.us (c + 4) >>> 32).toNat % 32 = 23 ↔ c = fe.wk.get .byteArraySizeName) ∧
      ((u64At x.img.us (c + 4) >>> 32).toNat % 32 = 24 ↔ c = fe.wk.get .byteArrayGetAsNatName) := by
  intro c v hc
  have hf : ConLecheX86.Prove.F7.NFlagW fe.wk c (u64At x.img.us (c + 4)) := h.2.2.1.flags c v hc
  have e : (u64At x.img.us (c + 4) >>> 32).toNat % 32 = ConLecheX86.Prove.F7.flagNumW (u64At x.img.us (c + 4)) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  rw [e]
  exact ⟨hf.2.2.2.2.1.symm.trans beq_iff_eq, hf.2.2.2.2.2.symm.trans beq_iff_eq⟩

/-- **`RnView` at the whole view over the map**, from the H-slot conjuncts: the others are `rn_flags_whole` and
`rn_byte_flags_whole`. -/
theorem rnView_whole (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hslots : ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (σ : RState),
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
        (x.hs.getD 5 0).toNat = fe.wk.get .natSuccName ∧
        (∃ us0, σ.store.node? (x.hs.getD 70 0).toNat =
            some (.e (.const (fe.wk.get .natZeroName) us0)) ∧ σ.store.node? us0 = some (.ls [])) ∧
        (x.hs.getD 101 0).toNat = fe.wk.get .byteArraySizeName ∧ 101 < x.hs.length) :
    ConLecheX86.F2.Prove.F7.ReduceNat.RnView (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :=
  fun fe x σ h => ⟨(hslots fe x σ h).1, (hslots fe x σ h).2.1, rn_flags_whole M L fe x σ h,
    rn_byte_flags_whole M L fe x σ h, (hslots fe x σ h).2.2⟩

/-- **The H-slot conjuncts of `RnFacts` at the whole view over the map**: slot 5 is `Nat.succ`'s name, slot 70 the
node of `Nat.zero` with no levels, slot 101 `ByteArray.size`'s name. The H part of the view is `hOKW`, as at the full view. -/
theorem rn_slots_whole (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (fe : EnvV)
    (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (σ : RState)
    (h : ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ) :
    (x.hs.getD 5 0).toNat = fe.wk.get .natSuccName ∧
      (∃ us0, σ.store.node? (x.hs.getD 70 0).toNat =
          some (.e (.const (fe.wk.get .natZeroName) us0)) ∧ σ.store.node? us0 = some (.ls [])) ∧
      (x.hs.getD 101 0).toNat = fe.wk.get .byteArraySizeName ∧ 101 < x.hs.length := by
  have hH : ConLecheX86.Prove.View.HOKW fe σ.store x.hs := h.2.2.2.1
  have hwf : σ.store.WF := h.1.wf
  refine ⟨(hH.wk .natSuccName).2, ?_, (hH.wk .byteArraySizeName).2, (hH.wk .byteArraySizeName).1⟩
  have hd70 : σ.store.decodeE (x.hs.getD 70 0#32).toNat = some (.const natZeroName []) :=
    hH.bi.2 70 _ ConLecheX86.Prove.View.gH_natZero
  obtain ⟨nh, ush, hv, -, -, hn, hus⟩ := ConLecheX86.Link.decodeE_const_inv hd70
  have hwk : σ.store.decodeN (fe.wk.get .natZeroName) = some natZeroName := hH.wkOK .natZeroName
  have e : nh = fe.wk.get .natZeroName := ConLecheX86.Link.decodeN_inj hwf hn hwk
  subst e
  exact ⟨ush, ConLecheX86.Link.node?_of_viewE hv, ConLecheX86.Prove.View.ls_nil_of_decode hus⟩

/-- **`RnView` at the whole view over the map**: all conjuncts of `RnFacts` at every image that stands for a
model state, with no hypothesis beyond the laws `L`. -/
theorem rnView_of_whole (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ConLecheX86.F2.Prove.F7.ReduceNat.RnView (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :=
  rnView_whole M L (rn_slots_whole M L)

end ConLecheX86.F2.Prove.F7.ReduceNat.ViewFlagsM
