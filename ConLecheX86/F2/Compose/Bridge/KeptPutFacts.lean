import ConLecheX86.Compose.Bridge.KeptPutFacts
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.BehindKeep

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Kept ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Compose.Bridge.Kept
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.Kept

/-! ## 1. The cache-unit writes keep the store image -/

/-- A 64-bit load at unit `j` reads units `j` and `j + 1` only. -/
private theorem u64At_congr' {us us' : List (BitVec 32)} {j : Nat} (h0 : us'.getD j 0 = us.getD j 0)
    (h1 : us'.getD (j + 1) 0 = us.getD (j + 1) 0) : u64At us' j = u64At us j := by
  unfold u64At; rw [h0, h1]

/-- `FieldsOK2` reads only units strictly inside the node. -/
theorem fieldsOK_in {us us' : List (BitVec 32)} {h : Nat} {v : Node}
    (H : ∀ m, h < m → m < h + v.units → us'.getD m 0 = us.getD m 0) (hf : FieldsOK2 us h v) :
    FieldsOK2 us' h v := by
  have hU : ∀ j, h < j → j + 1 < h + v.units → u64At us' j = u64At us j := fun j h1 h2 =>
    u64At_congr' (H j h1 (by omega)) (H (j + 1) (by omega) h2)
  cases v with
  | e v =>
    cases v <;> delta FieldsOK2 at hf ⊢ <;> dsimp only at hf ⊢ <;>
      first
        | (rw [H (h + 1) (by omega) (by show h + 1 < h + 3; omega),
            H (h + 2) (by omega) (by show h + 2 < h + 3; omega)]; exact hf)
        | (rw [hU (h + 2) (by omega) (by show h + 2 + 1 < h + 2 * 4; omega),
            hU (h + 6) (by omega) (by show h + 6 + 1 < h + 2 * 4; omega)]; exact hf)
        | (rw [hU (h + 2) (by omega) (by show h + 2 + 1 < h + 2 * 4; omega)]; exact hf)
        | (rw [hU (h + 2) (by omega) (by show h + 2 + 1 < h + 2 * 3; omega)]; exact hf)
        | (intro hv
           rw [hU (h + 2) (by omega)
             (by show h + 2 + 1 < h + 2 * (if _ < 2 ^ 64 then 3 else 5 + limbs _); split <;> omega)]
           exact hf hv)
  | l v =>
    cases v <;> delta FieldsOK2 at hf ⊢ <;> dsimp only at hf ⊢ <;>
      first
        | (rw [hU (h + 2) (by omega) (by show h + 2 + 1 < h + 2 * 3; omega)]; exact hf)
        | exact True.intro
  | ls hs =>
    delta FieldsOK2 at hf ⊢; dsimp only at hf ⊢
    have hu : (Node.ls hs).units = 2 * (2 + (hs.length + 1) / 2) := rfl
    refine ⟨by rw [hU (h + 2) (by omega) (by rw [hu]; omega)]; exact hf.1, fun i hi => ?_⟩
    rw [H (h + 4 + i) (by omega) (by rw [hu]; omega)]
    exact hf.2 i hi
  | n v =>
    cases v <;> delta FieldsOK2 at hf ⊢ <;> dsimp only at hf ⊢ <;>
      first
        | exact True.intro
        | (rw [hU (h + 2) (by omega) (by show h + 2 + 1 < h + 2 * 4; omega),
            hU (h + 6) (by omega) (by show h + 6 + 1 < h + 2 * 4; omega)]; exact hf)
        | (rw [hU (h + 2) (by omega) (by show h + 2 + 1 < h + 2 * 3; omega)]; exact hf)
  | s x =>
    delta FieldsOK2 at hf ⊢; dsimp only at hf ⊢
    have hu : (Node.s x).units = 2 * (2 + (x.utf8ByteSize + 7) / 8) := rfl
    refine ⟨by rw [hU (h + 2) (by omega) (by rw [hu]; omega)]; exact hf.1, fun j hj => ?_⟩
    rw [hU (h + 4 + 2 * j) (by omega) (by rw [hu]; omega)]
    exact hf.2 j hj
  | bs x =>
    delta FieldsOK2 at hf ⊢; dsimp only at hf ⊢
    have hu : (Node.bs x).units = 2 * (2 + (x.size + 7) / 8) := rfl
    refine ⟨by rw [hU (h + 2) (by omega) (by rw [hu]; omega)]; exact hf.1, fun j hj => ?_⟩
    rw [hU (h + 4 + 2 * j) (by omega) (by rw [hu]; omega)]
    exact hf.2 j hj

/-- The fields of an expression node do not read its units `h + 4`, `h + 5` (its T1 / T2 cache units). -/
theorem fieldsOK_e_w2 {us us' : List (BitVec 32)} {h : Nat} {n : NodeE}
    (hother : ∀ j, j ≠ h + 4 → j ≠ h + 5 → us'.getD j 0 = us.getD j 0) (hf : FieldsOK2 us h (.e n)) :
    FieldsOK2 us' h (.e n) := by
  have h1 : us'.getD (h + 1) 0 = us.getD (h + 1) 0 := hother _ (by omega) (by omega)
  have h2 : us'.getD (h + 2) 0 = us.getD (h + 2) 0 := hother _ (by omega) (by omega)
  have u2 : u64At us' (h + 2) = u64At us (h + 2) :=
    u64At_congr' h2 (hother _ (by omega) (by omega))
  have u6 : u64At us' (h + 6) = u64At us (h + 6) :=
    u64At_congr' (hother _ (by omega) (by omega)) (hother _ (by omega) (by omega))
  cases n <;> delta FieldsOK2 at hf ⊢ <;> dsimp only at hf ⊢ <;>
    first
      | (rw [h1, h2]; exact hf)
      | (rw [u2, u6]; exact hf)
      | (rw [u2]; exact hf)
      | (intro hv; rw [u2]; exact hf hv)

/-- An expression node that is not 12 bytes takes at least six units. -/
private theorem six_le_units_e {n : NodeE} (hs : (Node.e n).small = false) : 6 ≤ (Node.e n).units := by
  have h3 := three_le_words_e n
  have hu : (Node.e n).units = 2 * (Node.e n).words := by unfold Node.units; rw [hs]; rfl
  omega

/-- **The arena view after a write of units `h + 4` / `h + 5` of an expression node `h` that is not 12 bytes** (its
T1 / T2 cache units: no node's header and no node's field). -/
theorem ArenaOK.w2 {st : Store} {us us' : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Nat}
    (hE : IsE st h) (hs : st.smallAt h = false) (hlen : us'.length = us.length)
    (hother : ∀ j, j ≠ h + 4 → j ≠ h + 5 → us'.getD j 0 = us.getD j 0) :
    ArenaOK2 st us' := by
  obtain ⟨n, hn⟩ := hE
  obtain ⟨en, hen, hen'⟩ := node?_eq_some hn
  have hsn : (Node.e n).small = false := by
    have : st.smallAt h = (Node.e n).small := by unfold Store.smallAt; rw [hn]
    rw [← this]; exact hs
  have hu6 : 6 ≤ en.node.units := by rw [hen']; exact six_le_units_e hsn
  have hspan := hwf.span h en hen
  have hfvr' : ∀ (j : Handle) (ej : Entry), st.nodes[j]? = some ej → FvrW (hdrAt us' j) us' ej.node := by
    intro j ej hj
    refine fvr_frame hwf.toWF (fun g eg hg => ?_) hj (har.fvr j ej hj)
    have hnot : ∀ d : Nat, 0 < d → d < 6 → (g : Nat) ≠ h + d := by
      intro d hd0 hd6 e
      subst e
      have := hwf.apart h en (h + d) eg hen hg (Nat.lt_add_of_pos_right hd0)
      simp only [Handle] at this
      omega
    exact hother g (hnot 4 (by omega) (by omega)) (hnot 5 (by omega) (by omega))
  refine ⟨by rw [hlen]; exact har.len, ?_, ?_, ?_, hfvr'⟩
  · rw [hother 0 (by omega) (by omega)]; exact har.unit0
  · rw [hother 1 (by omega) (by omega)]; exact har.unit1
  intro j ej hj
  obtain ⟨hH, hF⟩ := har.node j ej hj
  have hnot : ∀ d : Nat, 0 < d → d < 6 → (j : Nat) ≠ h + d := by
    intro d hd0 hd6 e
    subst e
    have := hwf.apart h en (h + d) ej hen hj (Nat.lt_add_of_pos_right hd0)
    simp only [Handle] at this
    omega
  have hj45 : j ≠ h + 4 ∧ j ≠ h + 5 := ⟨hnot 4 (by omega) (by omega), hnot 5 (by omega) (by omega)⟩
  refine ⟨by unfold hdrAt; rw [hother j hj45.1 hj45.2]; unfold hdrAt at hH; exact hH, ?_⟩
  by_cases hjh : j = h
  · subst hjh
    rw [hen] at hj
    cases hj
    rw [hen'] at hF ⊢
    exact fieldsOK_e_w2 hother hF
  · apply fieldsOK_in _ hF
    intro m hjm hm
    have hj2 := hwf.span j ej hj
    apply hother <;>
    · intro e
      subst e
      rcases Nat.lt_or_gt_of_ne hjh with hlt | hgt
      · have := hwf.apart j ej h en hj hen hlt
        simp only [Handle] at this
        omega
      · have := hwf.apart h en j ej hen hj hgt
        simp only [Handle] at this
        omega

/-- Units 4 and 5 of an expression node that is not 12 bytes lie inside it. -/
theorem inside_e {st : Store} {h : Nat} (hE : IsE st h) (hs : st.smallAt h = false) {j : Nat} (h1 : h < j) (h2 : j < h + 6) :
    ∃ (g : Handle) (e : Entry), st.nodes[g]? = some e ∧ g < j ∧ j < g + e.node.units := by
  obtain ⟨n, hn⟩ := hE
  obtain ⟨e, he, hen⟩ := node?_eq_some hn
  have hsm : (Node.e n).small = false := by
    unfold Store.smallAt at hs
    rw [hn] at hs
    exact hs
  have h6 : 6 ≤ e.node.units := by
    rw [hen]
    unfold Node.units
    rw [hsm]
    have : 3 ≤ (Node.e n).words := by
      cases n <;> simp only [Node.words] <;> first | omega | (split <;> omega)
    simp only [Bool.false_eq_true, ite_false]
    omega
  exact ⟨h, e, he, h1, Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left h6 _)⟩

theorem StoreImgOK.putT1 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hE : IsE st h)
    (hs : st.smallAt h = false) (v : Nat) :
    StoreImgOK2 st { img with us := img.us.set (h + 4) (BitVec.ofNat 32 v) } :=
  { wf2 := hok.wf2
    arena := ArenaOK.w2 hok.wf2 hok.arena hE hs (List.length_set ..) fun j hj _ => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
      split
      · omega
      · rfl
    top := hok.top
    limit := hok.limit
    tapp := hok.tapp
    tlam := hok.tlam
    tpi := hok.tpi
    behind := hok.behind.write_in hok.wf2 (List.length_set ..) (inside_e hE hs (by omega) (by omega))
      (fun m hm => getD_set_ne2 (Ne.symm hm))
    floor := hok.floor
    tie := hok.tie }

theorem StoreImgOK.putT2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hE : IsE st h)
    (hs : st.smallAt h = false) (v : Nat) :
    StoreImgOK2 st { img with us := img.us.set (h + 5) (BitVec.ofNat 32 v) } :=
  { wf2 := hok.wf2
    arena := ArenaOK.w2 hok.wf2 hok.arena hE hs (List.length_set ..) fun j _ hj => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
      split
      · omega
      · rfl
    top := hok.top
    limit := hok.limit
    tapp := hok.tapp
    tlam := hok.tlam
    tpi := hok.tpi
    behind := hok.behind.write_in hok.wf2 (List.length_set ..) (inside_e hE hs (by omega) (by omega))
      (fun m hm => getD_set_ne2 (Ne.symm hm))
    floor := hok.floor
    tie := hok.tie }

/-! ## 2. The memo liveness after a write -/

private theorem get?_put2 {st : Store} {lim : Nat} {t : Memo Handle Handle} {h v k w : Handle}
    (hg : (t.put2 st lim h v).get? k = some w) : (h = k ∧ v = w) ∨ t.get? k = some w := by
  unfold Memo.put2 at hg
  split at hg
  · exact Or.inr hg
  · exact Memo.get?_put hg

theorem liveU_putURaw {L : Lim2} {σ : RState} (hl : LiveU σ) {v : Handle} (hv : LiveE σ.store v) (e : Bool)
    (sl : Slot) (h : Handle) : LiveU (σ.putURaw2 L e sl h v) := by
  cases e <;> cases sl
  · rw [ConLecheX86.F2.Prove.Kept.M.putURaw_ff_whnfCore]
    refine liveU_of_parts (fun k w hg => hl.t1 k w hg) ?_ (fun k x hx => hl.xrec k x hx)
    intro k w hg
    show LiveE σ.store w
    change (σ.t2.put2 σ.store L.t2 h v).get? k = some w at hg
    rcases get?_put2 hg with ⟨-, rfl⟩ | hold
    · exact hv
    · exact hl.t2 k w hold
  · exact ConLecheX86.Compose.Bridge.Kept.liveU_putURaw hl hv false _ h
  · exact ConLecheX86.Compose.Bridge.Kept.liveU_putURaw hl hv false _ h
  · rw [ConLecheX86.F2.Prove.Kept.M.putURaw_ff_infer]
    refine liveU_of_parts ?_ (fun k w hg => hl.t2 k w hg) (fun k x hx => hl.xrec k x hx)
    intro k w hg
    show LiveE σ.store w
    change (σ.t1.put2 σ.store L.t1 h v).get? k = some w at hg
    rcases get?_put2 hg with ⟨-, rfl⟩ | hold
    · exact hv
    · exact hl.t1 k w hold
  all_goals exact ConLecheX86.Compose.Bridge.Kept.liveU_putURaw hl hv _ _ h

theorem liveU_putU {L : Lim2} {σ : RState} (hl : LiveU σ) {v : Handle} (hv : LiveE σ.store v) (fe : EnvV)
    (e : Bool) (sl : Slot) (h : Handle) : LiveU (σ.putUF2 L fe e sl h v) := by
  rw [ConLecheX86.F2.Prove.Kept.M.putU_def]
  split
  · exact liveU_putURaw hl hv e sl h
  · split
    · exact hl
    · exact hl

theorem putU_store (L : Lim2) (s : RState) (fe : EnvV) (e : Bool) (sl : Slot) (k v : Handle) :
    (s.putUF2 L fe e sl k v).store = s.store := by
  rw [ConLecheX86.F2.Prove.Kept.M.putU_def]
  split
  · cases e <;> cases sl <;> first
      | rfl
      | (simp only [RState.putURaw2, RState.putURaw, RState.xPut]; split <;> (try split) <;> rfl)
  · split
    · rfl
    · rfl

/-- A unary put writes no kept head form. -/
theorem getW_putU2 {L : Lim2} {σ : RState} {fe : EnvV} {e : Bool} {sl : Slot} {h v p q : Handle} (hw : (σ.putUF2 L fe e sl h v).getW p = some q) : σ.getW p = some q := by
  rw [ConLecheX86.F2.Prove.Kept.M.putU_def] at hw
  split at hw
  · cases e <;> cases sl <;>
      first
      | exact ConLecheX86.Link.RState.getW_putURaw hw
      | exact hw
  · split at hw
    · exact hw
    · exact hw

theorem live'_putU {L : Lim2} {σ : RState} (hl : Live' σ) {v : Handle} (hv : LiveE σ.store v) (fe : EnvV)
    (e : Bool) (sl : Slot) (h : Handle) : Live' (σ.putUF2 L fe e sl h v) :=
  ⟨liveU_putU hl.1 hv fe e sl h, hl.2.mono (fun _ _ h => getW_putU2 h) (by rw [putU_store]; exact Store.Ext.refl _)⟩

end ConLecheX86.F2.Compose.Bridge.Kept
