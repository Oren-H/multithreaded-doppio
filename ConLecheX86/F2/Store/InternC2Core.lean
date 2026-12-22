module

public import ConLecheX86.F2.Store.Link2

@[expose] public section

open ConLeche ConLecheX86.Model

namespace ConLecheX86.Model

def Node.chunk2 : Node → Bool
  | .ls _ | .s _ | .bs _ => true
  | .e (.natLit v) => decide (2 ^ 64 ≤ v)
  | _ => false

theorem placeU_idem (top : Nat) (v : Node) : placeU (placeU top v) v = placeU top v := by
  unfold placeU; split <;> omega

namespace Store

def padTop2 (st : Store) (v : Node) : Store := { st with top := placeU st.top v }

def internP2 (st : Store) (v : Node) : Option (Handle × Store) := (st.padTop2 v).intern2 v

/-- On a miss the chunk makers' model is `intern2`. -/
theorem internP2_miss {st : Store} {v : Node} (h : st.index[v]? = none) : st.internP2 v = st.intern2 v := by
  unfold internP2 intern2 padTop2
  simp only [h, placeU_idem]
  rfl

theorem internP2_hit {st : Store} {v : Node} {g : Handle} (h : st.index[v]? = some g) :
    st.internP2 v = some (g, st.padTop2 v) := by
  unfold internP2 intern2 padTop2
  simp only [h]

/-- `padTop2` keeps `WF2` when the placement fits the capacity. -/
theorem WF2.padTop2 {st : Store} (hwf : st.WF2) (v : Node) (hc : placeU st.top v ≤ st.cap) :
    (st.padTop2 v).WF2 where
  top_two := Nat.le_trans hwf.top_two (top_le_place st.top v)
  top_le := hc
  cap_le := hwf.cap_le
  span := fun h ent he => by
    have h1 := hwf.span h ent he; have h2 := top_le_place st.top v
    exact ⟨h1.1, show h + ent.node.units ≤ placeU st.top v by ((try simp only [Handle] at *); omega)⟩
  apart := hwf.apart
  parity := hwf.parity
  decodes := fun g ent he =>
    ConLecheX86.Link.decodes_ext (st := st) (st' := st.padTop2 v) ⟨fun _ _ he => he, top_le_place st.top v, rfl⟩
      (hwf.decodes g ent he)
  fits := hwf.fits
  hdr := hwf.hdr
  index := hwf.index

/-- The handle a chunk maker returns: an old node (below the old top) or the placement. -/
theorem internP2_handle {st st' : Store} {v : Node} {g : Handle} (hwf : st.WF2)
    (hi : st.internP2 v = some (g, st')) : g < st.top ∨ g = placeU st.top v := by
  unfold internP2 intern2 padTop2 at hi
  simp only at hi
  split at hi
  · rename_i g' hg
    cases hi
    left
    have hn := (hwf.index v g).mp hg
    unfold Store.node? at hn
    obtain ⟨ent, hent, hv⟩ := Option.map_eq_some_iff.mp hn
    have hs := hwf.span g ent hent
    have hu := Node.units_pos ent.node
    simp only [Handle] at *
    omega
  · split at hi
    · cases hi; right; simp only [placeU_idem]
    · cases hi

end Store

end ConLecheX86.Model

namespace ConLecheX86.Model.Store

open ConLecheX86.Link

def internC2 (st : Store) (v : Node) : Option (Handle × Store) :=
  if v.chunk2 then
    match v, st.index[v]? with
    | .ls _, some g => some (g, st)
    | _, _ => if v.fits && decide (placeU st.top v + v.units ≤ st.cap) then st.internP2 v else none
  else st.intern2 v

/-! ## `padTop2` keeps everything but the top -/

theorem padTop2_nodes (st : Store) (v : Node) : (st.padTop2 v).nodes = st.nodes := rfl
theorem padTop2_index (st : Store) (v : Node) : (st.padTop2 v).index = st.index := rfl
theorem padTop2_top (st : Store) (v : Node) : (st.padTop2 v).top = placeU st.top v := rfl
theorem padTop2_node? (st : Store) (v : Node) (h : Handle) : (st.padTop2 v).node? h = st.node? h := rfl

/-- The pad step only grows the store (the top moves up to the placement). -/
theorem padTop2_ext (st : Store) (v : Node) : Ext st (st.padTop2 v) :=
  ⟨fun _ _ he => he, top_le_place st.top v, rfl⟩

/-- `KidsOK` is kept by every `Ext`-larger store (it reads only the children's decodes). -/
theorem KidsOK_ext {st st' : Store} (hx : Ext st st') {v : Node} (hk : st.KidsOK v) : st'.KidsOK v := by
  rcases v with (w|w|us|w|x|x)
  · cases w <;> simp only [KidsOK] at hk ⊢ <;>
      first
      | trivial
      | (split at hk
         · rename_i hm; rw [ite_eq_left hm]; exact isSome_decodeS_ext hx hk
         · rename_i hm; rw [ite_eq_right hm]; exact isSome_decodeB_ext hx hk)
      | exact isSome_decodeE_ext hx hk
      | exact isSome_decodeL_ext hx hk
      | exact isSome_decodeS_ext hx hk
      | exact ⟨isSome_decodeE_ext hx hk.1, isSome_decodeE_ext hx hk.2⟩
      | exact ⟨isSome_decodeN_ext hx hk.1, isSome_decodeLs_ext hx hk.2⟩
      | exact ⟨isSome_decodeN_ext hx hk.1, isSome_decodeE_ext hx hk.2⟩
      | exact ⟨isSome_decodeE_ext hx hk.1, isSome_decodeE_ext hx hk.2.1, isSome_decodeE_ext hx hk.2.2⟩
  · cases w <;> simp only [KidsOK] at hk ⊢ <;>
      first
      | trivial
      | exact isSome_decodeL_ext hx hk
      | exact isSome_decodeN_ext hx hk
      | exact ⟨isSome_decodeL_ext hx hk.1, isSome_decodeL_ext hx hk.2⟩
  · simp only [KidsOK] at hk ⊢
    exact fun u hu => isSome_decodeL_ext hx (hk u hu)
  · cases w <;> simp only [KidsOK] at hk ⊢ <;>
      first
      | trivial
      | exact isSome_decodeN_ext hx hk
      | exact ⟨isSome_decodeN_ext hx hk.1, isSome_decodeS_ext hx hk.2⟩
  · trivial
  · trivial

/-- `KidsOK` across the pad step (`padTop2` changes only `top`; no decode reads `top`). -/
theorem KidsOK_padTop2 {st : Store} {v w : Node} (hk : st.KidsOK w) : (st.padTop2 v).KidsOK w :=
  KidsOK_ext (padTop2_ext st v) hk

/-- Whether a node is a level list. -/
def _root_.ConLecheX86.Model.Node.isLs : Node → Bool
  | .ls _ => true
  | _ => false

def hitSt (st : Store) (v : Node) : Store := { st with top := if v.isLs then st.top else placeU st.top v }

theorem hitSt_eq (st : Store) (v : Node) : st.hitSt v = if v.isLs then st else st.padTop2 v := by
  unfold hitSt padTop2; split <;> rfl
theorem hitSt_ls (st : Store) (hs : List Handle) : st.hitSt (.ls hs) = st := rfl
theorem hitSt_nodes (st : Store) (v : Node) : (st.hitSt v).nodes = st.nodes := rfl
theorem hitSt_top (st : Store) (v : Node) : (st.hitSt v).top = if v.isLs then st.top else placeU st.top v := rfl
theorem hitSt_node? (st : Store) (v : Node) (h : Handle) : (st.hitSt v).node? h = st.node? h := rfl
theorem hitSt_ext (st : Store) (v : Node) : Ext st (st.hitSt v) := by
  rw [hitSt_eq]; split
  · exact Ext.refl _
  · exact padTop2_ext st v

/-! ## (a) and the chunk arm -/

/-- **(a)** On a fixed kind `internC2` IS `intern2`. -/
theorem internC2_fixed {st : Store} {v : Node} (hg : v.chunk2 = false) : st.internC2 v = st.intern2 v := by
  unfold internC2; rw [hg]; rfl

/-- A level list in the index: the old handle, the store unchanged (no room test). -/
theorem internC2_ls_hit {st : Store} {hs : List Handle} {g : Handle} (hh : st.index[Node.ls hs]? = some g) :
    st.internC2 (.ls hs) = some (g, st) := by
  unfold internC2; rw [if_pos (show (Node.ls hs).chunk2 = true from rfl)]; simp only [hh]

/-- A chunk that is not a level list in the index, or any chunk not in it: the room test, then `internP2`. -/
theorem internC2_chunk_room {st : Store} {v : Node} (hg : v.chunk2 = true)
    (hnl : v.isLs = false ∨ st.index[v]? = none) :
    st.internC2 v = if v.fits && decide (placeU st.top v + v.units ≤ st.cap) then st.internP2 v else none := by
  unfold internC2; rw [if_pos hg]
  rcases hnl with hnl | hm
  · cases v <;> first | rfl | cases hnl
  · rw [hm]; cases v <;> rfl

/-- On a chunk kind that fits and has room: a hit gives the old handle and `hitSt` (a list gives the pad back),
a miss is `intern2`. -/
theorem internC2_chunk_find {st : Store} {v : Node} (hg : v.chunk2 = true) (hf : v.fits = true)
    (hr : placeU st.top v + v.units ≤ st.cap) :
    st.internC2 v = (match st.index[v]? with
      | some g => some (g, st.hitSt v)
      | none => st.intern2 v) := by
  have hc : (v.fits && decide (placeU st.top v + v.units ≤ st.cap)) = true := by simp [hf, hr]
  cases hm : st.index[v]? with
  | none => rw [internC2_chunk_room hg (Or.inr hm), if_pos hc]; exact internP2_miss hm
  | some g =>
    cases v with
    | ls hs => exact internC2_ls_hit hm
    | _ => rw [internC2_chunk_room hg (Or.inl rfl), if_pos hc]; exact internP2_hit hm

/-- On a chunk kind other than a level list that fits and has room `internC2` IS `internP2` (pad first, then find or
add). -/
theorem internC2_chunk {st : Store} {v : Node} (hg : v.chunk2 = true) (hf : v.fits = true)
    (hr : placeU st.top v + v.units ≤ st.cap) (hnl : v.isLs = false := by rfl) : st.internC2 v = st.internP2 v := by
  have hc : (v.fits && decide (placeU st.top v + v.units ≤ st.cap)) = true := by simp [hf, hr]
  rw [internC2_chunk_room hg (Or.inl hnl), if_pos hc]

/-- On a miss `internC2` IS `intern2`, for every kind (for a chunk: the room test before the lookup is `intern2`'s
room test on a miss, `placeU_idem`). -/
theorem internC2_miss {st : Store} {v : Node} (hm : st.index[v]? = none) : st.internC2 v = st.intern2 v := by
  cases hgv : v.chunk2
  · exact internC2_fixed hgv
  · rw [internC2_chunk_room hgv (Or.inr hm)]
    by_cases hc : (v.fits && decide (placeU st.top v + v.units ≤ st.cap)) = true
    · rw [if_pos hc]; exact internP2_miss hm
    · rw [if_neg hc]
      have hn : v.fits = false ∨ st.cap < placeU st.top v + v.units := by
        cases hf : v.fits
        · exact Or.inl rfl
        · right; rw [hf] at hc; simp only [Bool.true_and, decide_eq_true_eq] at hc; omega
      unfold intern2; rw [hm]
      rcases hn with h | h
      · simp [h]
      · simp only [placeU_idem]
        have : ¬ (placeU st.top v + v.units ≤ st.cap) := by omega
        simp [this]

/-! ## (b) the hit law -/

/-- **(b) The hit law, all kinds in one equation.** A fixed node: the old handle, the state unchanged. A level list:
the old handle, the state unchanged (`hitSt` of a list). Another chunk that fits and has room: the old handle, the
state `hitSt` (`padTop2`) of the old one; without room or when it does not fit: `none` (the text gives up before the
lookup). -/
theorem internC2_hit {st : Store} {v : Node} {g : Handle} (hh : st.index[v]? = some g) :
    st.internC2 v =
      if v.chunk2 then
        (if v.isLs || (v.fits && decide (placeU st.top v + v.units ≤ st.cap)) then some (g, st.hitSt v) else none)
      else some (g, st) := by
  cases hgv : v.chunk2
  · rw [internC2_fixed hgv]; unfold intern2; rw [hh]; rfl
  · simp only [ite_true]
    cases v with
    | ls hs => rw [internC2_ls_hit hh]; rfl
    | _ =>
      simp only [Node.isLs, Bool.false_or]
      rw [internC2_chunk_room hgv (Or.inl rfl)]
      split
      · rw [internP2_hit hh]; rfl
      · rfl

/-! ## The outcomes -/

/-- The two outcomes of a successful `internC2` (the analogue of `intern2_cases`): found (a fixed node: the store
unchanged; a chunk: a level list, or it fits and has room, and the store is `hitSt` of the old one), or added at the
placement. -/
theorem internC2_cases {st st' : Store} {v : Node} {h : Handle} (hi : st.internC2 v = some (h, st')) :
    (st.index[v]? = some h ∧
      ((v.chunk2 = false ∧ st' = st) ∨
        (v.chunk2 = true ∧ (v.isLs = true ∨ v.fits = true) ∧
          (v.isLs = true ∨ placeU st.top v + v.units ≤ st.cap) ∧ st' = st.hitSt v))) ∨
    (st.index[v]? = none ∧ v.fits = true ∧ placeU st.top v + v.units ≤ st.cap ∧ h = placeU st.top v ∧
      st' = addNode2 st v) := by
  cases hm : st.index[v]? with
  | none =>
    rw [internC2_miss hm] at hi
    rcases intern2_cases hi with ⟨h1, -⟩ | h2
    · rw [hm] at h1; cases h1
    · exact Or.inr ⟨rfl, h2.2⟩
  | some g =>
    rw [internC2_hit hm] at hi
    left
    cases hgv : v.chunk2
    · rw [hgv] at hi
      simp only [Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · rw [hgv] at hi
      simp only [ite_true] at hi
      cases hc : (v.isLs || (v.fits && decide (placeU st.top v + v.units ≤ st.cap)))
      · rw [hc] at hi; cases hi
      · rw [hc] at hi
        simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
        refine ⟨rfl, Or.inr ⟨rfl, ?_, ?_, rfl⟩⟩
        · rcases hc with h | h
          · exact Or.inl h
          · exact Or.inr h.1
        · rcases hc with h | h
          · exact Or.inl h
          · exact Or.inr h.2

/-- The two models a successful `internC2` is: `intern2` (a fixed kind; or a level list that is found, the store
unchanged), or `internP2` (a chunk kind that fits and has room, every case but a level list that is found). -/
theorem internC2_or {st st' : Store} {v : Node} {h : Handle} (hi : st.internC2 v = some (h, st')) :
    (st.intern2 v = some (h, st') ∧
      (v.chunk2 = false ∨ (v.chunk2 = true ∧ v.isLs = true ∧ st' = st ∧ st.index[v]? = some h))) ∨
    (v.chunk2 = true ∧ v.fits = true ∧ placeU st.top v + v.units ≤ st.cap ∧ st.internP2 v = some (h, st')) := by
  cases hgv : v.chunk2
  · left; rw [internC2_fixed hgv] at hi; exact ⟨hi, Or.inl rfl⟩
  · by_cases hlh : v.isLs = true ∧ ∃ g, st.index[v]? = some g
    · obtain ⟨hl, g, hm⟩ := hlh
      left
      cases v with
      | ls hs =>
        rw [internC2_ls_hit hm] at hi
        simp only [Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        exact ⟨by unfold intern2; simp only [hm], Or.inr ⟨rfl, rfl, rfl, hm⟩⟩
      | _ => simp [Node.isLs] at hl
    · have hnl : v.isLs = false ∨ st.index[v]? = none := by
        cases hl : v.isLs
        · exact Or.inl rfl
        · right
          cases hm : st.index[v]? with
          | none => rfl
          | some g => exact absurd ⟨hl, g, hm⟩ hlh
      rw [internC2_chunk_room hgv hnl] at hi
      split at hi
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact Or.inr ⟨rfl, hc.1, hc.2, hi⟩
      · cases hi

/-! ## The intern spec under `WF2` -/

theorem internC2_spec_WF2 {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF2) (hk : st.KidsOK v)
    (hi : st.internC2 v = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.node? h = some v ∧ (st'.nodes = st.nodes ∨ h = placeU st.top v) := by
  rcases internC2_cases hi with ⟨hm, ⟨-, rfl⟩ | ⟨-, -, hr, rfl⟩⟩ | ⟨hm, -, -, rfl, -⟩
  · exact ⟨hwf, Ext.refl _, (hwf.index v h).mp hm, Or.inl rfl⟩
  · have hwf' : (st.hitSt v).WF2 := by
      by_cases hl : v.isLs = true
      · rw [hitSt_eq, ite_eq_left hl]; exact hwf
      · have hc : placeU st.top v ≤ st.cap := by
          rcases hr with h | h
          · exact absurd h hl
          · have := Node.units_pos v; omega
        rw [hitSt_eq, ite_eq_right hl]; exact hwf.padTop2 v hc
    exact ⟨hwf', hitSt_ext st v, by rw [hitSt_node?]; exact (hwf.index v h).mp hm,
      Or.inl (hitSt_nodes st v)⟩
  · rw [internC2_miss hm] at hi
    obtain ⟨hwf', hX, hN, -⟩ := intern2_spec_WF2 hwf hk hi
    exact ⟨hwf', hX, hN, Or.inr rfl⟩

/-! ## Top, parity, old nodes, pads, F_RES bits -/

/-! ## The chunk makers' model functions (`internLs2`, `internS2`, `mkNatLit2` with `internC2`) -/

@[inline] def internEC2 (st : Store) (v : NodeE) : Option (Handle × Store) := st.internC2 (.e v)
@[inline] def internLsC2 (st : Store) (us : List Handle) : Option (Handle × Store) := st.internC2 (.ls us)
@[inline] def internSC2 (st : Store) (x : String) : Option (Handle × Store) := st.internC2 (.s x)
@[inline] def internBC2 (st : Store) (b : ByteArray) : Option (Handle × Store) := st.internC2 (bytesNode b)
@[inline] def mkNatLitC2 (st : Store) (v : Nat) := st.internEC2 (.natLit v)

/-- A natural literal below `2^64` is a fixed node: `mkNatLitC2` IS `mkNatLit2` there. -/
theorem mkNatLitC2_small {st : Store} {v : Nat} (hv : v < 2 ^ 64) : st.mkNatLitC2 v = st.mkNatLit2 v := by
  unfold mkNatLitC2 internEC2 mkNatLit2 internE2
  exact internC2_fixed (by simp only [Node.chunk2, decide_eq_false_iff_not, Nat.not_le]; exact hv)

end ConLecheX86.Model.Store

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

theorem internLsC2_spec_WF2 {st st' : Store} {hs : List Handle} {h : Handle} {lus : List Level}
    (hwf : st.WF2) (hd : st.decodeLList hs = some lus) (hi : st.internLsC2 hs = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decodeLs h = some lus := by
  have hk : st.KidsOK (.ls hs) := by
    have h0 := decodeLList_isSome st hs
    rw [hd] at h0
    exact List.all_eq_true.mp h0.symm
  obtain ⟨hwf', hX, hN, -⟩ := internC2_spec_WF2 (v := .ls hs) hwf hk hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeLs_view_lt (viewLs_of_node hN) (hwf'.toWF.kids_lt hN)]
  exact decodeLList_ext hX hd

theorem internSC2_spec_WF2 {st st' : Store} {x : String} {h : Handle} (hwf : st.WF2)
    (hi : st.internSC2 x = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decodeS h = some x := by
  obtain ⟨hwf', hX, hN, -⟩ := internC2_spec_WF2 (v := .s x) hwf trivial hi
  exact ⟨hwf', hX, viewS_of_node hN⟩

theorem internBC2_spec_WF2 {st st' : Store} {b : ByteArray} {h : Handle} (hwf : st.WF2)
    (hi : st.internBC2 b = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decodeB h = some b := by
  obtain ⟨hwf', hX, hN, -⟩ := internC2_spec_WF2 hwf (kidsOK_bytes st b) hi
  exact ⟨hwf', hX, viewB_of_node hN⟩

theorem mkNatLitC2_spec_WF2 {st st' : Store} {v h : Nat} (hwf : st.WF2)
    (hi : st.mkNatLitC2 v = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.decodeE h = some (.lit (.natVal v)) := by
  obtain ⟨hwf', hX, hN, -⟩ := internC2_spec_WF2 (v := .e (.natLit v)) hwf
    trivial hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.toWF.kids_lt hN)]

/-- `padTop2` keeps M1's `WF` when the placement fits the capacity. -/
theorem _root_.ConLecheX86.Model.Store.WF.padTop2 {st : Store} (hwf : st.WF) (v : Node)
    (hc : placeU st.top v ≤ st.cap) : (st.padTop2 v).WF where
  top_pos := Nat.le_trans hwf.top_pos (top_le_place st.top v)
  top_le := hc
  cap_le := hwf.cap_le
  span := fun h ent he => by
    have h1 := hwf.span h ent he; have h2 := top_le_place st.top v
    exact ⟨h1.1, show h + ent.node.words ≤ placeU st.top v by ((try simp only [Handle] at *); omega)⟩
  apart := hwf.apart
  decodes := fun g ent he =>
    ConLecheX86.Link.decodes_ext (st := st) (st' := st.padTop2 v) ⟨fun _ _ he => he, top_le_place st.top v, rfl⟩
      (hwf.decodes g ent he)
  fits := hwf.fits
  hdr := hwf.hdr
  index := hwf.index

theorem internC2_spec {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hk : st.KidsOK v)
    (hi : st.internC2 v = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.node? h = some v ∧
      (st' = st ∨ (v.chunk2 = true ∧ st' = st.padTop2 v) ∨ h = placeU st.top v) := by
  rcases internC2_cases hi with ⟨hm, ⟨-, rfl⟩ | ⟨hgv, -, hr, rfl⟩⟩ | ⟨hm, -, -, rfl, -⟩
  · exact ⟨hwf, Ext.refl _, (hwf.index v h).mp hm, Or.inl rfl⟩
  · have hN : (st.hitSt v).node? h = some v := by rw [hitSt_node?]; exact (hwf.index v h).mp hm
    by_cases hl : v.isLs = true
    · rw [hitSt_eq, ite_eq_left hl] at hN ⊢
      exact ⟨hwf, Ext.refl _, hN, Or.inl rfl⟩
    · have hc : placeU st.top v ≤ st.cap := by
        rcases hr with h | h
        · exact absurd h hl
        · have := Node.units_pos v; omega
      rw [hitSt_eq, ite_eq_right hl] at hN ⊢
      exact ⟨hwf.padTop2 v hc, padTop2_ext st v, hN, Or.inr (Or.inl ⟨hgv, rfl⟩)⟩
  · rw [internC2_miss hm] at hi
    obtain ⟨hwf', hX, hN, -⟩ := intern2_spec hwf hk hi
    exact ⟨hwf', hX, hN, Or.inr (Or.inr rfl)⟩

theorem internLsC2_spec {st st' : Store} {hs : List Handle} {h : Handle} {lus : List Level}
    (hwf : st.WF) (hd : st.decodeLList hs = some lus) (hi : st.internLsC2 hs = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeLs h = some lus := by
  have hk : st.KidsOK (.ls hs) := by
    have h0 := decodeLList_isSome st hs
    rw [hd] at h0
    exact List.all_eq_true.mp h0.symm
  obtain ⟨hwf', hX, hN, -⟩ := internC2_spec (v := .ls hs) hwf hk hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeLs_view_lt (viewLs_of_node hN) (hwf'.kids_lt hN)]
  exact decodeLList_ext hX hd

theorem internSC2_spec {st st' : Store} {x : String} {h : Handle} (hwf : st.WF)
    (hi : st.internSC2 x = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeS h = some x := by
  obtain ⟨hwf', hX, hN, -⟩ := internC2_spec (v := .s x) hwf trivial hi
  exact ⟨hwf', hX, viewS_of_node hN⟩

theorem internBC2_spec {st st' : Store} {b : ByteArray} {h : Handle} (hwf : st.WF)
    (hi : st.internBC2 b = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeB h = some b := by
  obtain ⟨hwf', hX, hN, -⟩ := internC2_spec hwf (kidsOK_bytes st b) hi
  exact ⟨hwf', hX, viewB_of_node hN⟩

theorem mkNatLitC2_spec {st st' : Store} {v h : Nat} (hwf : st.WF)
    (hi : st.mkNatLitC2 v = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.lit (.natVal v)) := by
  obtain ⟨hwf', hX, hN, -⟩ := internC2_spec (v := .e (.natLit v)) hwf
    trivial hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.kids_lt hN)]

end ConLecheX86.Link
