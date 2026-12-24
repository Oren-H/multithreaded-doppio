import ConLecheX86.FlushCone.Cap16.ScratchCarry
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Prove.Store.GenChunkMkLemmas2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false

set_option hygiene false in
/-- `omega` after unfolding the `Handle` abbreviation in the hypotheses. -/
macro "hom" : tactic => `(tactic| ((try delta Handle at *); omega))

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16.Scratch

/-- Two unit lists agree on the footprint `[h, h + units)` of every node of `st`. -/
def FootAgree (st : Store) (us us' : List (BitVec 32)) : Prop :=
  ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → ∀ j, h ≤ j → j < h + ent.node.units →
    us'.getD j 0 = us.getD j 0

theorem FootAgree.node {st : Store} {us us' : List (BitVec 32)} (hag : FootAgree st us us')
    {h : Handle} {v : Node} (hv : st.node? h = some v) :
    ∀ j, h ≤ j → j < h + v.units → us'.getD j 0 = us.getD j 0 := by
  unfold Store.node? at hv
  obtain ⟨ent, hent, rfl⟩ := Option.map_eq_some_iff.mp hv
  exact hag h ent hent

/-- A 64-bit read at unit `j` agrees when units `j` and `j + 1` lie in the footprint. -/
theorem FootAgree.u64 {st : Store} {us us' : List (BitVec 32)} (hag : FootAgree st us us')
    {h : Handle} {v : Node} (hv : st.node? h = some v) {j : Nat} (h1 : h ≤ j) (h2 : j + 2 ≤ h + v.units) :
    u64At us' j = u64At us j := by
  unfold u64At
  rw [hag.node hv j h1 (by hom), hag.node hv (j + 1) (by hom) (by hom)]

/-- `ArenaOK2` reads only units 0 and 1 and the units of each node's own footprint. -/
theorem ArenaOK.of_foot {st : Store} {us us' : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us)
    (hlen : us'.length = us.length) (h0 : us'.getD 0 0 = us.getD 0 0) (h1 : us'.getD 1 0 = us.getD 1 0)
    (hag : FootAgree st us us') : ArenaOK2 st us' := by
  refine ⟨hlen.trans har.len, h0.trans har.unit0, h1.trans har.unit1, fun h ent hent => ?_,
    fun h ent hent => fvr_frame hwf.toWF
      (fun g eg hg => hag g eg hg g (Nat.le_refl _) (Nat.lt_add_of_pos_right (Node.units_pos eg.node))) hent
      (har.fvr h ent hent)⟩
  obtain ⟨hh, hf⟩ := har.node h ent hent
  have hu := Node.units_pos ent.node
  refine ⟨?_, ConLecheX86.F2.Prove.Env.fieldsOK_inside
    (fun m hm1 hm2 => hag h ent hent m (Nat.le_of_lt hm1) hm2) hf⟩
  have e : hdrAt us' h = hdrAt us h := by
    unfold hdrAt; rw [hag h ent hent h (Nat.le_refl _) (by hom)]
  rw [e]; exact hh

/-- `PayloadOK2` reads only the units of each node's own footprint. -/
theorem PayloadOK.of_foot {st : Store} {us us' : List (BitVec 32)} (hp : PayloadOK2 st us)
    (hag : FootAgree st us us') : PayloadOK2 st us' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h v hv hf
    obtain ⟨h1, h3⟩ := hp.fixW2 h v hv hf
    have h2 := gen_two_le_words v
    have hu := ConLecheX86.F2.Prove.Store.GenChunkMk.units_of_big
      (ConLecheX86.F2.Prove.Store.GenChunkMk.small_of_genFixed hf)
    refine ⟨by rw [hag.u64 hv (by hom) (by hom)]; exact h1, fun hk => ?_⟩
    have h4 := gen_key3_words hk
    rw [hag.u64 hv (by hom) (by hom)]
    exact h3 hk
  · intro h v hv hvar j hj
    have hc := gen_chunk_span hvar
    have hu := ConLecheX86.F2.Prove.Store.GenChunkMk.units_of_big
      (ConLecheX86.F2.Prove.Store.GenChunkMk.small_of_genVar hvar)
    rw [hag.u64 hv (by hom) (by hom)]
    exact hp.key2 h v hv hvar j hj
  · intro h n hv hbig
    obtain ⟨h1, h3⟩ := hp.bigLink2 h n hv hbig
    have hu := ConLecheX86.F2.Prove.Store.GenChunkMk.units_natLit_big hbig
    rw [hag.u64 hv (by hom) (by rw [hu]; hom), hag.u64 hv (by hom) (by rw [hu]; hom)]
    exact ⟨h1, h3⟩
  · intro h v hv
    have hu := Node.units_pos v
    have e : hdrAt us' h = hdrAt us h := by
      unfold hdrAt; rw [hag.node hv h (Nat.le_refl _) (by hom)]
    rw [e]
    exact hp.natBit2 h v hv

theorem getD_append_lt {a b : List (BitVec 32)} {j : Nat} (hj : j < a.length) :
    (a ++ b).getD j 0 = a.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hj]

theorem getD_append_ge {a b : List (BitVec 32)} {j : Nat} (hj : a.length ≤ j) :
    (a ++ b).getD j 0 = b.getD (j - a.length) 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right hj]

/-- **The joined lists agree on every footprint** when the first part keeps its length, agrees below `t`,
and every node that starts in the first part ends at or below `t`. -/
theorem foot_join {st : Store} {us us' sus : List (BitVec 32)} {t : Nat}
    (hlen : us'.length = us.length) (hold : ∀ j, j < t → us'.getD j 0 = us.getD j 0)
    (hlow : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → h < us.length →
      h + ent.node.units ≤ t) :
    FootAgree st (us ++ sus) (us' ++ sus) := by
  intro h ent hent j h1 h2
  by_cases hj : j < us.length
  · have hh : h < us.length := Nat.lt_of_le_of_lt h1 hj
    have ht := hlow h ent hent hh
    rw [getD_append_lt (by hom), getD_append_lt hj]
    exact hold j (by hom)
  · rw [getD_append_ge (by hom), getD_append_ge (by hom), hlen]

/-- **`ScratchOK` on the joined unit list carries across a maker call**. `hag` is the one-directional `SrcAgree src st sb`, `hlim` the args' `limit_le`, `hg` the callee's
`Grow2`. -/
theorem scratch_carry {src st : Store} {img img' : StoreImg2} {sus : List (BitVec 32)} {sb : Nat}
    (hS : src.WF2 ∧ ArenaOK2 src (img.us ++ sus) ∧ PayloadOK2 src (img.us ++ sus))
    (hok : StoreImgOK2 st img)
    (hag : (∀ (h : Handle) (ent : Entry), h < sb → src.nodes[h]? = some ent → st.nodes[h]? = some ent) ∧ st.ctx = src.ctx)
    (hlim : img.limit ≤ sb) (hg : Grow2 img img') :
    src.WF2 ∧ ArenaOK2 src (img'.us ++ sus) ∧ PayloadOK2 src (img'.us ++ sus) := by
  obtain ⟨hw, ha, hp⟩ := hS
  have hl : img.us.length = img.limit := by rw [hok.arena.len, hok.limit]
  have ht2 : 2 ≤ img.top := by rw [hok.top]; exact hok.wf2.top_two
  have htl : img.top ≤ img.us.length := by rw [hok.arena.len, hok.top]; exact hok.wf2.top_le
  have hlow : ∀ (h : Handle) (ent : Entry), src.nodes[h]? = some ent → h < img.us.length →
      h + ent.node.units ≤ img.top := by
    intro h ent hent hh
    have hs := (hok.wf2.span h ent (hag.1 h ent (by hom) hent)).2
    rw [hok.top]
    exact hs
  have hf := foot_join (sus := sus) hg.len hg.old hlow
  have hlen : (img'.us ++ sus).length = (img.us ++ sus).length := by
    simp only [List.length_append, hg.len]
  have hu : ∀ j, j < 2 → (img'.us ++ sus).getD j 0 = (img.us ++ sus).getD j 0 := by
    intro j hj
    rw [getD_append_lt (by rw [hg.len]; hom), getD_append_lt (by hom)]
    exact hg.old j (by hom)
  exact ⟨hw, ArenaOK.of_foot hw ha hlen (hu 0 (by omega)) (hu 1 (by omega)) hf, PayloadOK.of_foot hp hf⟩

/-- The same across a chain of calls: `Grow2` composes (store's `Grow2.trans`). -/
theorem grow_trans {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c :=
  Grow2.trans h1 h2

end ConLecheX86.F2.Prove.Cap16.Scratch
