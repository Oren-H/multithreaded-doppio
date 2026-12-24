import ConLecheX86.F2.Prove.F7.Infer.BindCuts
import ConLecheX86.F2.Prove.F7.RangeCK
import ConLecheX86.F2.Models.Head.Safe
import ConLecheX86.F2.M3a.InstListLinkWF2
import ConLecheX86.F2.Prove.F5.InstListPolicy

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.Infer.Body.Bind
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

/-- **A variable's node has no loose variable by its header.** -/
theorem lbr_fvar {st : Store} (hwf : st.WF) {v i ty : Handle} (hv : st.viewE? v = some (.fvar i ty)) : st.lbr v = 0 := by
  obtain ⟨ent, he, hn⟩ := Option.map_eq_some_iff.mp (show (st.nodes[v]?).map Entry.node = some (.e (.fvar i ty)) from node?_of_viewE hv)
  have hh := hwf.hdr v ent he
  rw [hn] at hh
  unfold Store.lbr Store.hdrD Store.hdr?
  rw [he]
  show ent.hdr.lbr = 0
  rw [hh]
  rfl

/-- **The values of a nest of binders have range 0**: they are variables just opened. -/
theorem FvOK.closed {st : Store} (hwf : st.WF) {fvs : List Handle} (h : FvOK st fvs) (h32 : ∀ a ∈ fvs, a < 2 ^ 32) :
    ∀ v ∈ fvs.map (BitVec.ofNat 32), st.lbr v.toNat = 0 := by
  intro v hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h32 a ha)]
  obtain ⟨i, ty, hvw⟩ := h a ha
  exact lbr_fvar hwf hvw

/-- A live node decodes. -/
theorem dec_live {st : Store} (hwf : st.WF) {a : Handle} (hl : LiveE st a) : (st.decodeE a).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  exact ConLecheX86.Link.decodeE_isSome_of_view hwf hv

/-- **The values put in a term that names no other variable leave a term without a loose variable**, by its header. -/
theorem lbr_inst {e r : Handle} {vs : List Handle} {σ σ' : RState} (hwf : σ.store.WF2) (he : (σ.store.decodeE e).isSome)
    (hvs : ∀ a ∈ vs, (σ.store.decodeE a).isSome) (h0 : ∀ a ∈ vs, σ.store.lbr a = 0) (hr : σ.store.lbr e ≤ vs.length) (hs : σ.store.lbr e < satLbr)
    (h : instListRevHF2 e vs.toArray 0 σ = .ok (r, σ')) : σ'.store.lbr r = 0 := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 he
  have hget : ∀ a ∈ vs, σ.store.decodeE a = some ((σ.store.decodeE a).getD E) := fun a ha => by
    obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 (hvs a ha)
    rw [hA]; rfl
  have ha : ArgsDec σ.store vs.toArray (vs.map fun a => (σ.store.decodeE a).getD E).toArray := by
    refine ⟨by simp, fun i hi hi' => ?_⟩
    simp only [List.getElem_toArray, List.getElem_map]
    exact hget _ (List.getElem_mem _)
  have ha' : ArgsDec σ.store vs.toArray.reverse (vs.map fun a => (σ.store.decodeE a).getD E).reverse.toArray := by
    refine ⟨by simp, fun i hi hi' => ?_⟩
    simp only [List.reverse_toArray, List.getElem_toArray, List.getElem_reverse, List.getElem_map, List.length_map]
    exact hget _ (List.getElem_mem _)
  unfold instListRevHF2 Red.instRevF2 at h
  obtain ⟨st', hg, rfl⟩ := ConLecheX86.Link.SharedL.runW_ok.mp h
  unfold instRevWF2 at hg
  rw [ConLecheX86.F2.Prove.F5.InstList.rangeC_post_instListW_always 0 hwf.toWF ha] at hg
  obtain ⟨hwf', -, hd⟩ := ConLecheX86.F2.M3a.InstListLinkWF2.instListW_spec_ext_WF2 hwf hE ha' hg
  have hV : ∀ X ∈ (vs.map fun a => (σ.store.decodeE a).getD E).reverse, Head.GdS 0 X := by
    intro X hX
    obtain ⟨a, hav, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hX)
    have hda := hget a hav
    have hla : σ.store.lbr a < satLbr := by rw [h0 a hav]; decide
    exact ⟨Head.bounded_iff.2 (by rw [← (lbr_spec hwf.toWF hda).2 hla, h0 a hav]; exact Nat.le_refl 0), (Head.noSat_iff hwf.toWF hda).1 hla⟩
  have hG : Head.GdS 0 (E.instantiateList (vs.map fun a => (σ.store.decodeE a).getD E).reverse 0) := by
    refine Head.gdS_inst hV ⟨Head.bounded_iff.2 ?_, (Head.noSat_iff hwf.toWF hE).1 hs⟩
    rw [← (lbr_spec hwf.toWF hE).2 hs, List.length_reverse, List.length_map, Nat.zero_add]
    exact hr
  show st'.lbr r = 0
  rw [(lbr_spec hwf'.toWF hd).2 ((Head.noSat_iff hwf'.toWF hd).2 hG.2)]
  exact Nat.le_zero.1 (Head.bounded_iff.1 hG.1)

/-- **A let's children by its header**: where the let's range is at most `p` (and a true one), its type's and its value's are, and its body's is at most
one more. -/
theorem lbr_let {st : Store} (hwf : st.WF) {h ty v b : Handle} {p : Nat} (hv : st.viewE? h = some (.letE ty v b)) (hr : st.lbr h ≤ p)
    (hs : st.lbr h < satLbr) : (st.lbr ty ≤ p ∧ st.lbr ty < satLbr) ∧ (st.lbr v ≤ p ∧ st.lbr v < satLbr) ∧ (st.lbr b ≤ p + 1 ∧ st.lbr b < satLbr) := by
  have hl : ∀ a, st.lbr a = (st.hdrD a).lbr := fun _ => rfl
  rw [hl h, hdrD_of_viewE hwf hv] at hr hs
  simp only [hdrOf, lbrPred, ← hl] at hr hs
  split at hr <;> rename_i hb <;> simp only [hb, ↓reduceIte] at hs <;> omega

end ConLecheX86.F2.Prove.F7.Infer.Body.Bind
