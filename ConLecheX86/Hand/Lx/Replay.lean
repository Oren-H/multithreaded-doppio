import ConLecheX86.F2.Prove.F5c.LPModelG

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Prove.F5c (isSomeL_ext lp_hasLP_ext lp_ls_kids)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F5c (LvOK lvOK_ext lp_hasLP_ext lp_ls_kids)
open ConLecheX86.F2.Prove.F5c

namespace ConLecheX86.Hand.Lx

/-- `st'` grew from `st`: both well formed, every node of `st` kept. -/
def Grown (st st' : Store) : Prop := st.WF2 ∧ st'.WF2 ∧ Ext st st'

/-- Two pair lists look every name up alike. -/
def SameLookup (ks us ks' us' : List Handle) : Prop := ∀ n, lpLookupS ks us n = lpLookupS ks' us' n

/-! ## Growth along a run -/

/-- Every node of the store starts below its top. -/
def NodesBelowTop (s : Store) : Prop := ∀ (h : Handle) (e : Entry), s.nodes[h]? = some e → (h : Nat) < s.top

/-- `s'` keeps every node and every index entry of `s` (and its capacity). -/
def KeepsIndex (s s' : Store) : Prop :=
  Ext s s' ∧ ∀ (w : Node) (h : Handle), s.index[w]? = some h → s'.index[w]? = some h

theorem KeepsIndex.refl (s : Store) : KeepsIndex s s := ⟨Ext.refl s, fun _ _ h => h⟩

theorem KeepsIndex.trans {a b c : Store} (h1 : KeepsIndex a b) (h2 : KeepsIndex b c) : KeepsIndex a c :=
  ⟨h1.1.trans h2.1, fun w h hw => h2.2 w h (h1.2 w h hw)⟩

theorem nodesBelowTop_of_WF2 {s : Store} (hwf : s.WF2) : NodesBelowTop s :=
  fun _ _ he => hwf.toWF.lt_top he

/-- Adding an absent node at its placement keeps every node and index entry and indexes the new node. -/
theorem addNode2_keeps {s : Store} {v : Node} (hb : NodesBelowTop s) (hidx : s.index[v]? = none) :
    NodesBelowTop (addNode2 s v) ∧ KeepsIndex s (addNode2 s v) ∧
      (addNode2 s v).index[v]? = some (placeU s.top v) := by
  have hp := top_le_place s.top v
  have hu := Node.units_pos v
  refine ⟨?_, ⟨⟨?_, ?_, rfl, rfl⟩, ?_⟩, ?_⟩
  · intro g e he
    rw [addNode2_nodes] at he
    show (g : Nat) < placeU s.top v + v.units
    split at he
    · rename_i heq
      subst heq
      exact Nat.lt_add_of_pos_right hu
    · exact Nat.lt_of_lt_of_le (hb g e he) (Nat.le_trans hp (Nat.le_add_right _ _))
  · intro g e he
    have hne : placeU s.top v ≠ g := fun heq => by
      have h1 := Nat.lt_of_lt_of_le (hb g e he) hp
      rw [heq] at h1
      exact Nat.lt_irrefl _ h1
    rw [addNode2_nodes, ite_eq_right hne]; exact he
  · show s.top ≤ placeU s.top v + v.units
    omega
  · intro w g hw
    have hne : v ≠ w := by rintro rfl; rw [hidx] at hw; cases hw
    rw [addNode2_index, ite_eq_right hne]; exact hw
  · rw [addNode2_index, ite_eq_left rfl]

/-- A successful `intern2` keeps every node and index entry and indexes its node at its answer. -/
theorem intern2_keeps {s s' : Store} {v : Node} {r : Handle} (hb : NodesBelowTop s)
    (hi : s.intern2 v = some (r, s')) :
    NodesBelowTop s' ∧ KeepsIndex s s' ∧ s'.index[v]? = some r := by
  rcases intern2_cases hi with ⟨hidx, rfl⟩ | ⟨hidx, -, -, rfl, rfl⟩
  · exact ⟨hb, KeepsIndex.refl _, hidx⟩
  · exact addNode2_keeps hb hidx

/-- A successful `internLsC2` keeps every node and index entry and indexes its list at its answer. -/
theorem internLsC2_keeps {s s' : Store} {hs : List Handle} {r : Handle} (hb : NodesBelowTop s)
    (hi : s.internLsC2 hs = some (r, s')) :
    NodesBelowTop s' ∧ KeepsIndex s s' ∧ s'.index[Node.ls hs]? = some r := by
  rcases internC2_cases hi with ⟨hidx, ⟨hg, -⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨hidx, -, -, rfl, rfl⟩
  · simp [Node.chunk2] at hg
  · rw [hitSt_ls]; exact ⟨hb, KeepsIndex.refl _, hidx⟩
  · exact addNode2_keeps hb hidx

/-- A node indexed by a store that a well-formed store keeps is found, store unchanged, by `intern2` in every
well-formed store that grew from it. -/
theorem intern2_found {s' st1 st2 : Store} {v : Node} {r : Handle} (hk : KeepsIndex s' st1) (hw1 : st1.WF2)
    (hx : Ext st1 st2) (hw2 : st2.WF2) (hr : s'.index[v]? = some r) : st2.intern2 v = some (r, st2) := by
  have h1 : st1.node? r = some v := (hw1.index v r).mp (hk.2 v r hr)
  have h2 : st2.index[v]? = some r := (hw2.index v r).mpr (hx.node? h1)
  unfold intern2; rw [h2]

/-- The same for a level list and `internLsC2`. -/
theorem internLsC2_found {s' st1 st2 : Store} {hs : List Handle} {r : Handle} (hk : KeepsIndex s' st1)
    (hw1 : st1.WF2) (hx : Ext st1 st2) (hw2 : st2.WF2) (hr : s'.index[Node.ls hs]? = some r) :
    st2.internLsC2 hs = some (r, st2) := by
  have h1 : st1.node? r = some (.ls hs) := (hw1.index _ r).mp (hk.2 _ r hr)
  have h2 : st2.index[Node.ls hs]? = some r := (hw2.index _ r).mpr (hx.node? h1)
  exact internC2_ls_hit h2

/-! ## Level side -/

/-- An interned expression node is found again, at the same handle, in every grown store. -/
theorem internE2_replay {st st1 st2 : Store} {v : NodeE} {h : Handle} (hwf : st.WF2)
    (hi : st.internE2 v = some (h, st1)) (hg : Grown st1 st2) : st2.internE2 v = some (h, st2) := by
  obtain ⟨-, -, hr⟩ := intern2_keeps (nodesBelowTop_of_WF2 hwf) hi
  exact intern2_found (KeepsIndex.refl _) hg.1 hg.2.2 hg.2.1 hr

/-- A run of `substLWF2` on a decoding level grows the store keeping every node and index entry, and runs again,
answer unchanged and store unchanged, on every well-formed store grown from a well-formed store that keeps the
store it left. -/
theorem substLWF2_replay_aux {ks us : List Handle} :
    ∀ (U : Level) (u : Handle) (s : Store) (r : Handle) (s1 : Store), NodesBelowTop s → s.decodeL u = some U →
      substLWF2 s ks us u = some (r, s1) →
      NodesBelowTop s1 ∧ KeepsIndex s s1 ∧
      ∀ st1 st2 : Store, KeepsIndex s1 st1 → st1.WF2 → Ext st1 st2 → st2.WF2 →
        substLWF2 st2 ks us u = some (r, st2) := by
  intro U
  induction U with
  | zero =>
    intro u s r s1 hb hd hrun
    have hv := decodeL_inv hd
    simp only at hv
    rw [substLWF2.eq_def] at hrun
    split at hrun
    · rename_i hcut
      cases hrun
      refine ⟨hb, KeepsIndex.refl _, fun st1 st2 hk hw1 hx hw2 => ?_⟩
      rw [substLWF2.eq_def, lp_hasLP_ext (hk.1.trans hx) (node?_of_viewL hv), ite_eq_left hcut]
    · rename_i hcut
      simp only [hv, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      refine ⟨hb, KeepsIndex.refl _, fun st1 st2 hk hw1 hx hw2 => ?_⟩
      have hx02 : Ext s st2 := hk.1.trans hx
      rw [substLWF2.eq_def, lp_hasLP_ext hx02 (node?_of_viewL hv), ite_eq_right hcut, hx02.viewL? hv]
  | succ U' ih =>
    intro u s r s1 hb hd hrun
    obtain ⟨a, hv, hlt, ha⟩ := decodeL_inv hd
    rw [substLWF2.eq_def] at hrun
    split at hrun
    · rename_i hcut
      cases hrun
      refine ⟨hb, KeepsIndex.refl _, fun st1 st2 hk hw1 hx hw2 => ?_⟩
      rw [substLWF2.eq_def, lp_hasLP_ext (hk.1.trans hx) (node?_of_viewL hv), ite_eq_left hcut]
    · rename_i hcut
      simp only [hv, dite_eq_left hlt] at hrun
      split at hrun
      · cases hrun
      · rename_i a' sa hr₁
        obtain ⟨hba, hka, hra⟩ := ih a s a' sa hb ha hr₁
        obtain ⟨hb1, hk1, hi1⟩ := intern2_keeps hba hrun
        refine ⟨hb1, hka.trans hk1, fun st1 st2 hk hw1 hx hw2 => ?_⟩
        have hx02 : Ext s st2 := ((hka.trans hk1).trans hk).1.trans hx
        rw [substLWF2.eq_def, lp_hasLP_ext hx02 (node?_of_viewL hv), ite_eq_right hcut, hx02.viewL? hv]
        simp only [dite_eq_left hlt]
        rw [hra st1 st2 (hk1.trans hk) hw1 hx hw2]
        exact intern2_found hk hw1 hx hw2 hi1
  | max U₁ U₂ ih₁ ih₂ =>
    intro u s r s1 hb hd hrun
    obtain ⟨a, b, hv, hla, hlb, ha, hbd⟩ := decodeL_inv hd
    rw [substLWF2.eq_def] at hrun
    split at hrun
    · rename_i hcut
      cases hrun
      refine ⟨hb, KeepsIndex.refl _, fun st1 st2 hk hw1 hx hw2 => ?_⟩
      rw [substLWF2.eq_def, lp_hasLP_ext (hk.1.trans hx) (node?_of_viewL hv), ite_eq_left hcut]
    · rename_i hcut
      simp only [hv, dite_eq_left hla, dite_eq_left hlb] at hrun
      split at hrun
      · cases hrun
      · rename_i a' sa hr₁
        obtain ⟨hba, hka, hra⟩ := ih₁ a s a' sa hb ha hr₁
        split at hrun
        · cases hrun
        · rename_i b' sb hr₂
          obtain ⟨hbb, hkb, hrb⟩ := ih₂ b sa b' sb hba (decodeL_ext hka.1 hbd) hr₂
          obtain ⟨hb1, hk1, hi1⟩ := intern2_keeps hbb hrun
          refine ⟨hb1, (hka.trans hkb).trans hk1, fun st1 st2 hk hw1 hx hw2 => ?_⟩
          have hx02 : Ext s st2 := (((hka.trans hkb).trans hk1).trans hk).1.trans hx
          rw [substLWF2.eq_def, lp_hasLP_ext hx02 (node?_of_viewL hv), ite_eq_right hcut, hx02.viewL? hv]
          simp only [dite_eq_left hla, dite_eq_left hlb]
          rw [hra st1 st2 ((hkb.trans hk1).trans hk) hw1 hx hw2]
          simp only
          rw [hrb st1 st2 (hk1.trans hk) hw1 hx hw2]
          exact intern2_found hk hw1 hx hw2 hi1
  | imax U₁ U₂ ih₁ ih₂ =>
    intro u s r s1 hb hd hrun
    obtain ⟨a, b, hv, hla, hlb, ha, hbd⟩ := decodeL_inv hd
    rw [substLWF2.eq_def] at hrun
    split at hrun
    · rename_i hcut
      cases hrun
      refine ⟨hb, KeepsIndex.refl _, fun st1 st2 hk hw1 hx hw2 => ?_⟩
      rw [substLWF2.eq_def, lp_hasLP_ext (hk.1.trans hx) (node?_of_viewL hv), ite_eq_left hcut]
    · rename_i hcut
      simp only [hv, dite_eq_left hla, dite_eq_left hlb] at hrun
      split at hrun
      · cases hrun
      · rename_i a' sa hr₁
        obtain ⟨hba, hka, hra⟩ := ih₁ a s a' sa hb ha hr₁
        split at hrun
        · cases hrun
        · rename_i b' sb hr₂
          obtain ⟨hbb, hkb, hrb⟩ := ih₂ b sa b' sb hba (decodeL_ext hka.1 hbd) hr₂
          obtain ⟨hb1, hk1, hi1⟩ := intern2_keeps hbb hrun
          refine ⟨hb1, (hka.trans hkb).trans hk1, fun st1 st2 hk hw1 hx hw2 => ?_⟩
          have hx02 : Ext s st2 := (((hka.trans hkb).trans hk1).trans hk).1.trans hx
          rw [substLWF2.eq_def, lp_hasLP_ext hx02 (node?_of_viewL hv), ite_eq_right hcut, hx02.viewL? hv]
          simp only [dite_eq_left hla, dite_eq_left hlb]
          rw [hra st1 st2 ((hkb.trans hk1).trans hk) hw1 hx hw2]
          simp only
          rw [hrb st1 st2 (hk1.trans hk) hw1 hx hw2]
          exact intern2_found hk hw1 hx hw2 hi1
  | param N =>
    intro u s r s1 hb hd hrun
    obtain ⟨nh, hv, -, -⟩ := decodeL_inv hd
    rw [substLWF2.eq_def] at hrun
    split at hrun
    · rename_i hcut
      cases hrun
      refine ⟨hb, KeepsIndex.refl _, fun st1 st2 hk hw1 hx hw2 => ?_⟩
      rw [substLWF2.eq_def, lp_hasLP_ext (hk.1.trans hx) (node?_of_viewL hv), ite_eq_left hcut]
    · rename_i hcut
      simp only [hv, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      refine ⟨hb, KeepsIndex.refl _, fun st1 st2 hk hw1 hx hw2 => ?_⟩
      have hx02 : Ext s st2 := hk.1.trans hx
      rw [substLWF2.eq_def, lp_hasLP_ext hx02 (node?_of_viewL hv), ite_eq_right hcut, hx02.viewL? hv]

/-- `lvl_subst`'s model replays on a grown store. -/
theorem substLWF2_replay {st st1 st2 : Store} {ks us : List Handle} {u u' : Handle} (hwf : st.WF2)
    (hd : (st.decodeL u).isSome)
    (hs : substLWF2 st ks us u = some (u', st1)) (hg : Grown st1 st2) :
    substLWF2 st2 ks us u = some (u', st2) := by
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hd
  exact (substLWF2_replay_aux U u st u' st1 (nodesBelowTop_of_WF2 hwf) hU hs).2.2 st1 st2
    (KeepsIndex.refl _) hg.1 hg.2.2 hg.2.1

/-- The list form of `substLWF2_replay_aux`. -/
theorem substLsWF2_replay_aux {ks us : List Handle} :
    ∀ (hs : List Handle) (s : Store) (hs' : List Handle) (s1 : Store), NodesBelowTop s →
      (∀ v ∈ hs, (s.decodeL v).isSome) → substLsWF2 ks us s hs = some (hs', s1) →
      NodesBelowTop s1 ∧ KeepsIndex s s1 ∧
      ∀ st1 st2 : Store, KeepsIndex s1 st1 → st1.WF2 → Ext st1 st2 → st2.WF2 →
        substLsWF2 ks us st2 hs = some (hs', st2) := by
  intro hs
  induction hs with
  | nil =>
    intro s hs' s1 hb _ h
    rw [ConLecheX86.F2.Prove.F5c.substLsW_nil] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hb, KeepsIndex.refl _, fun _ st2 _ _ _ _ => ConLecheX86.F2.Prove.F5c.substLsW_nil st2⟩
  | cons x xs ih =>
    intro s hs' s1 hb hd h
    rw [ConLecheX86.F2.Prove.F5c.lp_substLsW_cons] at h
    split at h
    · cases h
    · rename_i x' sa hx
      split at h
      · cases h
      · rename_i xs' sb hxs
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp (hd x (by simp))
        obtain ⟨hba, hka, hra⟩ := substLWF2_replay_aux U x s x' sa hb hU hx
        have hd' : ∀ v ∈ xs, (sa.decodeL v).isSome := fun v hv => isSomeL_ext hka.1 (hd v (by simp [hv]))
        obtain ⟨hbb, hkb, hrb⟩ := ih sa xs' sb hba hd' hxs
        refine ⟨hbb, hka.trans hkb, fun st1 st2 hk hw1 hx2 hw2 => ?_⟩
        rw [ConLecheX86.F2.Prove.F5c.lp_substLsW_cons, hra st1 st2 (hkb.trans hk) hw1 hx2 hw2]
        simp only
        rw [hrb st1 st2 hk hw1 hx2 hw2]

/-- The level-list node's remap replays on a grown store. -/
theorem substLsNodeWMkF2_replay {st st1 st2 : Store} {ks us : List Handle} {vs vs' : Handle} (hwf : st.WF2)
    (hd : (st.decodeLs vs).isSome)
    (hs : substLsNodeWMkF2 st ks us vs = some (vs', st1)) (hg : Grown st1 st2) :
    substLsNodeWMkF2 st2 ks us vs = some (vs', st2) := by
  obtain ⟨hs0, hv, hall⟩ := lp_ls_kids hd
  rw [ConLecheX86.F2.Prove.F5c.lp_lsnode_def] at hs
  rw [ConLecheX86.F2.Prove.F5c.lp_lsnode_def]
  split at hs
  · rename_i hcut
    cases hs
    rw [lp_hasLP_ext hg.2.2 (node?_of_viewLs hv), ite_eq_left hcut]
  · rename_i hcut
    simp only [hv] at hs
    split at hs
    · cases hs
    · rename_i hs' sa hr₁
      obtain ⟨hba, hka, hra⟩ := substLsWF2_replay_aux hs0 st hs' sa (nodesBelowTop_of_WF2 hwf) hall hr₁
      obtain ⟨-, hk1, hi1⟩ := internLsC2_keeps hba hs
      have hx02 : Ext st st2 := (hka.trans hk1).1.trans hg.2.2
      rw [lp_hasLP_ext hx02 (node?_of_viewLs hv), ite_eq_right hcut, hx02.viewLs? hv]
      simp only
      rw [hra st1 st2 hk1 hg.1 hg.2.2 hg.2.1]
      exact internLsC2_found (KeepsIndex.refl _) hg.1 hg.2.2 hg.2.1 hi1

/-- `lvl_subst`'s model reads the pairs only through `lpLookupS`. -/
theorem substLWF2_congr {st : Store} {ks us ks' us' : List Handle} (hl : SameLookup ks us ks' us') (u : Handle) :
    substLWF2 st ks us u = substLWF2 st ks' us' u := by
  induction u using Nat.strongRecOn generalizing st with
  | _ u ih =>
    rw [substLWF2.eq_def st ks us u, substLWF2.eq_def st ks' us' u]
    by_cases hc : (!st.hasLP u) = true
    · rw [ite_eq_left hc, ite_eq_left hc]
    · rw [ite_eq_right hc, ite_eq_right hc]
      cases hv : st.viewL? u with
      | none => rfl
      | some w =>
        cases w with
        | zero => rfl
        | succ a =>
          dsimp only
          by_cases ha : a < u
          · simp only [dite_eq_left ha, ih a ha]
          · simp only [dite_eq_right ha]
        | max a b =>
          dsimp only
          by_cases ha : a < u
          · by_cases hb : b < u
            · simp only [dite_eq_left ha, dite_eq_left hb, ih a ha, ih b hb]
            · simp only [dite_eq_left ha, dite_eq_right hb]
          · simp only [dite_eq_right ha]
        | imax a b =>
          dsimp only
          by_cases ha : a < u
          · by_cases hb : b < u
            · simp only [dite_eq_left ha, dite_eq_left hb, ih a ha, ih b hb]
            · simp only [dite_eq_left ha, dite_eq_right hb]
          · simp only [dite_eq_right ha]
        | param n =>
          dsimp only
          rw [hl n]

/-- The level list's map reads the pairs only through `lpLookupS`. -/
theorem substLsWF2_congr {st : Store} {ks us ks' us' : List Handle} (hl : SameLookup ks us ks' us')
    (hs : List Handle) : substLsWF2 ks us st hs = substLsWF2 ks' us' st hs := by
  induction hs generalizing st with
  | nil => rfl
  | cons x xs ih =>
    rw [ConLecheX86.F2.Prove.F5c.lp_substLsW_cons, ConLecheX86.F2.Prove.F5c.lp_substLsW_cons,
      substLWF2_congr hl x]
    simp only [ih]

/-- `lpLookupS` reads the pairs only up to the shorter list's length. -/
theorem lpLookupS_take : ∀ (ks us : List Handle) (x : Handle),
    lpLookupS ks us x =
      lpLookupS (ks.take (min ks.length us.length)) (us.take (min ks.length us.length)) x
  | [], us, x => by
    simp only [List.length_nil, Nat.zero_min, List.take_zero]
    rfl
  | k :: ks, [], x => by
    simp only [List.length_nil, Nat.min_zero, List.take_zero]
    rfl
  | k :: ks, u :: us, x => by
    have hm : min (ks.length + 1) (us.length + 1) = min ks.length us.length + 1 := by omega
    rw [List.length_cons, List.length_cons, hm, List.take_succ_cons, List.take_succ_cons]
    simp only [lpLookupS]
    rw [← lpLookupS_take ks us x]

/-- The first `n` pairs look up alike when `n` is the shorter list's length. -/
theorem sameLookup_take {ks us : List Handle} {n : Nat} (hn : n = min ks.length us.length) :
    SameLookup ks us (ks.take n) (us.take n) := by
  intro x
  subst hn
  exact lpLookupS_take ks us x

/-! ## Congruence -/

/-- The level-list node's remap reads the pairs only through `lpLookupS`. -/
theorem substLsNodeWMkF2_congr {st : Store} {ks us ks' us' : List Handle} (hl : SameLookup ks us ks' us')
    (vs : Handle) : substLsNodeWMkF2 st ks us vs = substLsNodeWMkF2 st ks' us' vs := by
  rw [ConLecheX86.F2.Prove.F5c.lp_lsnode_def st ks us vs, ConLecheX86.F2.Prove.F5c.lp_lsnode_def st ks' us' vs]
  simp only [substLsWF2_congr hl]

/-- The walk reads the pairs only through `lpLookupS`. -/
theorem instLPGoTF2_congr {ks us ks' us' : List Handle} (hl : SameLookup ks us ks' us') (h : Handle) (s : ILPS) :
    instLPGoTF2 ks us h s = instLPGoTF2 ks' us' h s := by
  induction h using Nat.strongRecOn generalizing s with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ s : ILPS, instLPEnterTF2 ks us x s = instLPEnterTF2 ks' us' x s := by
    intro x hx s
    rw [instLPEnterTF2.eq_def ks us x s, instLPEnterTF2.eq_def ks' us' x s, ih x hx s]
  rw [instLPGoTF2.eq_def ks us h s, instLPGoTF2.eq_def ks' us' h s]
  cases hh : s.hit h with
  | some r => rfl
  | none =>
    cases hv : s.st.viewE? h with
    | none => rfl
    | some v =>
      cases v with
      | bvar _ => rfl
      | natLit _ => rfl
      | strLit _ => rfl
      | sort u =>
        dsimp only
        rw [substLWF2_congr hl u]
      | const n vs =>
        dsimp only
        rw [substLsNodeWMkF2_congr hl vs]
      | fvar idx ty =>
        dsimp only
        by_cases ht : ty < h
        · simp only [dite_eq_left ht, henter ty ht]
        · simp only [dite_eq_right ht]
      | app f a =>
        dsimp only
        by_cases hf : f < h
        · by_cases ha : a < h
          · simp only [dite_eq_left hf, dite_eq_left ha, henter f hf, henter a ha]
          · simp only [dite_eq_left hf, dite_eq_right ha]
        · simp only [dite_eq_right hf]
      | lam ty b =>
        dsimp only
        by_cases ht : ty < h
        · by_cases hb : b < h
          · simp only [dite_eq_left ht, dite_eq_left hb, henter ty ht, henter b hb]
          · simp only [dite_eq_left ht, dite_eq_right hb]
        · simp only [dite_eq_right ht]
      | forallE ty b =>
        dsimp only
        by_cases ht : ty < h
        · by_cases hb : b < h
          · simp only [dite_eq_left ht, dite_eq_left hb, henter ty ht, henter b hb]
          · simp only [dite_eq_left ht, dite_eq_right hb]
        · simp only [dite_eq_right ht]
      | letE ty x b =>
        dsimp only
        by_cases ht : ty < h
        · by_cases hx : x < h
          · by_cases hb : b < h
            · simp only [dite_eq_left ht, dite_eq_left hx, dite_eq_left hb, henter ty ht, henter x hx,
                henter b hb]
            · simp only [dite_eq_left ht, dite_eq_left hx, dite_eq_right hb]
          · simp only [dite_eq_left ht, dite_eq_right hx]
        · simp only [dite_eq_right ht]
      | proj sn i e =>
        dsimp only
        by_cases he : e < h
        · simp only [dite_eq_left he, henter e he]
        · simp only [dite_eq_right he]

/-! ## Expression side -/

section ExprSide

/-! ## Store facts -/

theorem node?_extE {st st' : Store} (hx : Ext st st') {h : Handle} {v : Node} (hv : st.node? h = some v) :
    st'.node? h = some v := by
  unfold Store.node? at *
  cases hn : st.nodes[h]? with
  | none => rw [hn] at hv; cases hv
  | some ent => rw [hx.nodes h ent hn]; rw [hn] at hv; exact hv

theorem viewE_extE {st st' : Store} (hx : Ext st st') {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    st'.viewE? h = some v := by
  unfold Store.viewE? at *
  cases hn : st.node? h with
  | none => rw [hn] at hv; cases hv
  | some w => rw [node?_extE hx hn]; rw [hn] at hv; exact hv

theorem node_of_viewE {st : Store} {c : Handle} {w : NodeE} (hw : st.viewE? c = some w) :
    st.node? c = some (.e w) := by
  unfold Store.viewE? at hw
  cases hn : st.node? c with
  | none => rw [hn] at hw; cases hw
  | some n =>
    rw [hn] at hw
    cases n with
    | e x => simp only [Option.some.injEq] at hw; rw [hw]
    | _ => simp at hw

/-- The `hasLP` bit of an expression that decodes is the same in every larger store. -/
theorem hasLP_ext_dec {st st' : Store} (hx : Ext st st') {c : Handle} (hd : (st.decodeE c).isSome) :
    st'.hasLP c = st.hasLP c := by
  obtain ⟨w, hw⟩ := view_of_isSome hd
  exact lp_hasLP_ext hx (node_of_viewE hw)

variable {ks us : List Handle}

/-! ## The walk's state -/

theorem hit_st (s : ILPS) (st : Store) (h : Handle) : ({ st := st, tab := s.tab } : ILPS).hit h = s.hit h := rfl

theorem put_eq {st : Store} {t : Nat → Option (Handle × Handle)} {s2 : ILPS} (h r : Handle) (ht : s2.tab = t) :
    (({ st := st, tab := t } : ILPS).put h r) = { st := st, tab := (s2.put h r).tab } := by
  simp only [ILPS.put, ht]

theorem hit_tab {s : ILPS} {h r : Handle} (hh : s.hit h = some r) : s.tab (ilpSlot h) = some (h, r) := by
  unfold ILPS.hit at hh
  split at hh
  · rename_i k r1 heq
    split at hh
    · rename_i hk; cases hh; rw [heq, hk]
    · cases hh
  · cases hh

theorem empty_miss (st : Store) (h : Handle) : ({ st := st } : ILPS).hit h = none := rfl

/-- A run that does not hit at `h` reads a node at `h`, which decodes. -/
theorem walk_dec {s : ILPS} {h r : Handle} {s1 : ILPS} (hwf : s.st.WF2) (hm : s.hit h = none)
    (hw : instLPGoTF2 ks us h s = some (r, s1)) : (s.st.decodeE h).isSome := by
  rw [instLPGoTF2.eq_def] at hw
  simp only [hm] at hw
  cases hv : s.st.viewE? h with
  | none => rw [hv] at hw; cases hw
  | some v => exact decodeE_isSome_view hwf.toWF hv

/-! ## The replay on a grown store -/

/-- **A run succeeds again on every grown store**, with the same answer and the same table. -/
theorem walk_grow : ∀ (h : Handle) (s : ILPS) (r : Handle) (s1 : ILPS),
    s.st.WF2 → LvOK ks us s.st = true → LPTabDec s.st s.tab →
    instLPGoTF2 ks us h s = some (r, s1) → ∀ st2 : Store, Grown s1.st st2 →
    instLPGoTF2 ks us h { st := st2, tab := s.tab } = some (r, { st := st2, tab := s1.tab }) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ (s : ILPS) (r : Handle) (s1 : ILPS),
      s.st.WF2 → LvOK ks us s.st = true → (s.st.decodeE x).isSome → LPTabDec s.st s.tab →
      instLPEnterTF2 ks us x s = some (r, s1) → ∀ st2 : Store, Grown s1.st st2 →
      instLPEnterTF2 ks us x { st := st2, tab := s.tab } = some (r, { st := st2, tab := s1.tab }) := by
    intro x hx s r s1 hwf hl hd ht hrun st2 hg
    obtain ⟨-, x1, -, -⟩ := instLPEnterTF2_grows hwf hl hd ht hrun
    have hlp : st2.hasLP x = s.st.hasLP x := hasLP_ext_dec (x1.trans hg.2.2) hd
    cases hc : s.st.hasLP x with
    | false =>
      rw [enter_cut hc] at hrun
      simp only [Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact enter_cut (s := { st := st2, tab := s.tab }) (hlp.trans hc)
    | true =>
      rw [enter_go hc] at hrun
      rw [enter_go (s := { st := st2, tab := s.tab }) (hlp.trans hc)]
      exact ih x hx s r s1 hwf hl ht hrun st2 hg
  intro s r s1 hwf hl ht hrun st2 hg
  cases hh : s.hit h with
  | some r0 =>
    rw [go_hit hh] at hrun
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact go_hit ((hit_st s st2 h).trans hh)
  | none =>
  have hm := (hit_st s st2 h).trans hh
  have hrun0 := hrun
  rw [instLPGoTF2.eq_def] at hrun
  simp only [hh] at hrun
  obtain ⟨-, hxs, -, -⟩ := instLPGoTF2_grows h s r s1 hwf hl (walk_dec hwf hh hrun0) ht hrun0
  have hx2 : Ext s.st st2 := hxs.trans hg.2.2
  cases hv : s.st.viewE? h with
  | none => rw [hv] at hrun; cases hrun
  | some v =>
  rw [hv] at hrun
  have hv2 := viewE_extE hx2 hv
  cases v with
  | bvar _ => cases hrun; exact go_bvar hm hv2
  | natLit _ => cases hrun; exact go_lit hm hv2 (Or.inl ⟨_, rfl⟩)
  | strLit _ => cases hrun; exact go_lit hm hv2 (Or.inr ⟨_, rfl⟩)
  | sort u =>
    have ku := ConLecheX86.Prove.F5c.lp_kids_sort hwf.toWF hv
    simp only at hrun
    obtain ⟨s2, ho, rfl⟩ := ilpOut_inv hrun
    split at ho
    · cases ho
    · rename_i u' st₁ h1
      obtain ⟨w1, x1, d1⟩ := substLW_grows u s.st u' st₁ hwf hl ku h1
      obtain ⟨-, x3, -, -⟩ := lp_fin (s := { st := st₁, tab := s.tab }) (Ext.refl _) w1 (ht.ext x1) ho d1
      obtain ⟨hi', htab⟩ := internF2_inv ho
      have e1 : substLWF2 st2 ks us u = some (u', st2) :=
        substLW_rewalk u s.st u' st₁ hwf hl ku h1 st2 (x3.trans hg.2.2) hg.2.1
      have ei : ({ st := st2, tab := s.tab } : ILPS).internF2 (.sort u') = some (r, { st := st2, tab := s.tab }) :=
        internF2_of (internE2_replay w1 hi' hg)
      rw [go_sort_run (s := { st := st2, tab := s.tab }) (st1 := st2) hm hv2 e1 ei, put_eq h r htab]
  | const n vs =>
    obtain ⟨kn, kvs⟩ := ConLecheX86.Prove.F5c.lp_kids_const hwf.toWF hv
    simp only at hrun
    obtain ⟨s2, ho, rfl⟩ := ilpOut_inv hrun
    split at ho
    · cases ho
    · rename_i vs' st₁ h1
      obtain ⟨w1, x1, d1⟩ := substLsNodeW_grows hwf hl kvs h1
      obtain ⟨-, x3, -, -⟩ := lp_fin (s := { st := st₁, tab := s.tab }) (Ext.refl _) w1 (ht.ext x1) ho
        ⟨isSomeN_ext x1 kn, d1⟩
      obtain ⟨hi', htab⟩ := internF2_inv ho
      have e1 : substLsNodeWMkF2 st2 ks us vs = some (vs', st2) :=
        substLsNodeWMkF2_replay hwf kvs h1 ⟨w1, hg.2.1, x3.trans hg.2.2⟩
      have ei : ({ st := st2, tab := s.tab } : ILPS).internF2 (.const n vs') =
          some (r, { st := st2, tab := s.tab }) :=
        internF2_of (internE2_replay w1 hi' hg)
      rw [go_const_run (s := { st := st2, tab := s.tab }) (st1 := st2) hm hv2 e1 ei, put_eq h r htab]
  | fvar idx ty =>
    have kt := ConLecheX86.Prove.F5c.lp_kids_fvar hwf.toWF hv
    simp only at hrun
    split at hrun
    · rename_i hty
      obtain ⟨s2, ho, rfl⟩ := ilpOut_inv hrun
      cases h1 : instLPEnterTF2 ks us ty s with
      | none => rw [h1] at ho; cases ho
      | some p1 =>
        obtain ⟨ty', sA⟩ := p1
        rw [h1] at ho
        simp only at ho
        split at ho
        case isFalse => cases ho
        rename_i hix
        obtain ⟨w1, x1, d1, t1⟩ := instLPEnterTF2_grows hwf hl kt ht h1
        obtain ⟨-, x3, -, -⟩ := lp_fin (Ext.refl _) w1 t1 ho d1
        obtain ⟨hi', htab⟩ := internF2_inv ho
        have e1 := henter ty hty s ty' sA hwf hl kt ht h1 st2 ⟨w1, hg.2.1, x3.trans hg.2.2⟩
        have ei : ({ st := st2, tab := sA.tab } : ILPS).internF2 (.fvar idx ty') =
            some (r, { st := st2, tab := sA.tab }) :=
          internF2_of (internE2_replay w1 hi' hg)
        rw [go_fvar_run (s := { st := st2, tab := s.tab }) hm hv2 hty hix e1 ei, put_eq h r htab]
    · cases hrun
  | app f a =>
    obtain ⟨kf, ka⟩ := kids_app hwf.toWF hv
    simp only at hrun
    split at hrun
    · rename_i hf
      split at hrun
      · rename_i ha
        obtain ⟨s3, ho, rfl⟩ := ilpOut_inv hrun
        cases h1 : instLPEnterTF2 ks us f s with
        | none => rw [h1] at ho; cases ho
        | some p1 =>
          obtain ⟨f', sA⟩ := p1
          rw [h1] at ho
          simp only at ho
          obtain ⟨w1, x1, d1, t1⟩ := instLPEnterTF2_grows hwf hl kf ht h1
          cases h2 : instLPEnterTF2 ks us a sA with
          | none => rw [h2] at ho; cases ho
          | some p2 =>
            obtain ⟨a', sB⟩ := p2
            rw [h2] at ho
            simp only at ho
            obtain ⟨w2, x2, d2, t2⟩ := instLPEnterTF2_grows w1 (lvOK_ext x1 hl) (isSome_ext x1 ka) t1 h2
            obtain ⟨-, x3, -, -⟩ := lp_fin (Ext.refl _) w2 t2 ho ⟨isSome_ext x2 d1, d2⟩
            obtain ⟨hi', htab⟩ := internF2_inv ho
            have e1 := henter f hf s f' sA hwf hl kf ht h1 st2 ⟨w1, hg.2.1, (x2.trans x3).trans hg.2.2⟩
            have e2 := henter a ha sA a' sB w1 (lvOK_ext x1 hl) (isSome_ext x1 ka) t1 h2 st2
              ⟨w2, hg.2.1, x3.trans hg.2.2⟩
            have ei : ({ st := st2, tab := sB.tab } : ILPS).internF2 (.app f' a') =
                some (r, { st := st2, tab := sB.tab }) :=
              internF2_of (internE2_replay w2 hi' hg)
            rw [go_app_run (s := { st := st2, tab := s.tab }) hm hv2 hf ha e1 e2 ei, put_eq h r htab]
      · cases hrun
    · cases hrun
  | lam t b =>
    obtain ⟨kt, kb⟩ := kids_lam hwf.toWF hv
    simp only at hrun
    split at hrun
    · rename_i htt
      split at hrun
      · rename_i hb
        obtain ⟨s3, ho, rfl⟩ := ilpOut_inv hrun
        cases h1 : instLPEnterTF2 ks us t s with
        | none => rw [h1] at ho; cases ho
        | some p1 =>
          obtain ⟨t', sA⟩ := p1
          rw [h1] at ho
          simp only at ho
          obtain ⟨w1, x1, d1, t1⟩ := instLPEnterTF2_grows hwf hl kt ht h1
          cases h2 : instLPEnterTF2 ks us b sA with
          | none => rw [h2] at ho; cases ho
          | some p2 =>
            obtain ⟨b', sB⟩ := p2
            rw [h2] at ho
            simp only at ho
            obtain ⟨w2, x2, d2, t2⟩ := instLPEnterTF2_grows w1 (lvOK_ext x1 hl) (isSome_ext x1 kb) t1 h2
            obtain ⟨-, x3, -, -⟩ := lp_fin (Ext.refl _) w2 t2 ho ⟨isSome_ext x2 d1, d2⟩
            obtain ⟨hi', htab⟩ := internF2_inv ho
            have e1 := henter t htt s t' sA hwf hl kt ht h1 st2 ⟨w1, hg.2.1, (x2.trans x3).trans hg.2.2⟩
            have e2 := henter b hb sA b' sB w1 (lvOK_ext x1 hl) (isSome_ext x1 kb) t1 h2 st2
              ⟨w2, hg.2.1, x3.trans hg.2.2⟩
            have ei : ({ st := st2, tab := sB.tab } : ILPS).internF2 (.lam t' b') =
                some (r, { st := st2, tab := sB.tab }) :=
              internF2_of (internE2_replay w2 hi' hg)
            rw [go_lam_run (s := { st := st2, tab := s.tab }) hm hv2 htt hb e1 e2 ei, put_eq h r htab]
      · cases hrun
    · cases hrun
  | forallE t b =>
    obtain ⟨kt, kb⟩ := kids_forallE hwf.toWF hv
    simp only at hrun
    split at hrun
    · rename_i htt
      split at hrun
      · rename_i hb
        obtain ⟨s3, ho, rfl⟩ := ilpOut_inv hrun
        cases h1 : instLPEnterTF2 ks us t s with
        | none => rw [h1] at ho; cases ho
        | some p1 =>
          obtain ⟨t', sA⟩ := p1
          rw [h1] at ho
          simp only at ho
          obtain ⟨w1, x1, d1, t1⟩ := instLPEnterTF2_grows hwf hl kt ht h1
          cases h2 : instLPEnterTF2 ks us b sA with
          | none => rw [h2] at ho; cases ho
          | some p2 =>
            obtain ⟨b', sB⟩ := p2
            rw [h2] at ho
            simp only at ho
            obtain ⟨w2, x2, d2, t2⟩ := instLPEnterTF2_grows w1 (lvOK_ext x1 hl) (isSome_ext x1 kb) t1 h2
            obtain ⟨-, x3, -, -⟩ := lp_fin (Ext.refl _) w2 t2 ho ⟨isSome_ext x2 d1, d2⟩
            obtain ⟨hi', htab⟩ := internF2_inv ho
            have e1 := henter t htt s t' sA hwf hl kt ht h1 st2 ⟨w1, hg.2.1, (x2.trans x3).trans hg.2.2⟩
            have e2 := henter b hb sA b' sB w1 (lvOK_ext x1 hl) (isSome_ext x1 kb) t1 h2 st2
              ⟨w2, hg.2.1, x3.trans hg.2.2⟩
            have ei : ({ st := st2, tab := sB.tab } : ILPS).internF2 (.forallE t' b') =
                some (r, { st := st2, tab := sB.tab }) :=
              internF2_of (internE2_replay w2 hi' hg)
            rw [go_forallE_run (s := { st := st2, tab := s.tab }) hm hv2 htt hb e1 e2 ei, put_eq h r htab]
      · cases hrun
    · cases hrun
  | letE t x b =>
    obtain ⟨kt, kx, kb⟩ := kids_letE hwf.toWF hv
    simp only at hrun
    split at hrun
    · rename_i htt
      split at hrun
      · rename_i hx
        split at hrun
        · rename_i hb
          obtain ⟨s4, ho, rfl⟩ := ilpOut_inv hrun
          cases h1 : instLPEnterTF2 ks us t s with
          | none => rw [h1] at ho; cases ho
          | some p1 =>
            obtain ⟨t', sA⟩ := p1
            rw [h1] at ho
            simp only at ho
            obtain ⟨w1, x1, d1, t1⟩ := instLPEnterTF2_grows hwf hl kt ht h1
            cases h2 : instLPEnterTF2 ks us x sA with
            | none => rw [h2] at ho; cases ho
            | some p2 =>
              obtain ⟨x', sB⟩ := p2
              rw [h2] at ho
              simp only at ho
              obtain ⟨w2, x2, d2, t2⟩ := instLPEnterTF2_grows w1 (lvOK_ext x1 hl) (isSome_ext x1 kx) t1 h2
              cases h3 : instLPEnterTF2 ks us b sB with
              | none => rw [h3] at ho; cases ho
              | some p3 =>
                obtain ⟨b', sC⟩ := p3
                rw [h3] at ho
                simp only at ho
                obtain ⟨w3, x3, d3, t3⟩ := instLPEnterTF2_grows w2 (lvOK_ext (x1.trans x2) hl)
                  (isSome_ext (x1.trans x2) kb) t2 h3
                obtain ⟨-, x4, -, -⟩ := lp_fin (Ext.refl _) w3 t3 ho
                  ⟨isSome_ext (x2.trans x3) d1, isSome_ext x3 d2, d3⟩
                obtain ⟨hi', htab⟩ := internF2_inv ho
                have e1 := henter t htt s t' sA hwf hl kt ht h1 st2
                  ⟨w1, hg.2.1, ((x2.trans x3).trans x4).trans hg.2.2⟩
                have e2 := henter x hx sA x' sB w1 (lvOK_ext x1 hl) (isSome_ext x1 kx) t1 h2 st2
                  ⟨w2, hg.2.1, (x3.trans x4).trans hg.2.2⟩
                have e3 := henter b hb sB b' sC w2 (lvOK_ext (x1.trans x2) hl) (isSome_ext (x1.trans x2) kb) t2 h3
                  st2 ⟨w3, hg.2.1, x4.trans hg.2.2⟩
                have ei : ({ st := st2, tab := sC.tab } : ILPS).internF2 (.letE t' x' b') =
                    some (r, { st := st2, tab := sC.tab }) :=
                  internF2_of (internE2_replay w3 hi' hg)
                rw [go_letE_run (s := { st := st2, tab := s.tab }) hm hv2 htt hx hb e1 e2 e3 ei, put_eq h r htab]
        · cases hrun
      · cases hrun
    · cases hrun
  | proj sn i e =>
    obtain ⟨kn, ke⟩ := kids_proj hwf.toWF hv
    simp only at hrun
    split at hrun
    · rename_i he
      obtain ⟨s2, ho, rfl⟩ := ilpOut_inv hrun
      cases h1 : instLPEnterTF2 ks us e s with
      | none => rw [h1] at ho; cases ho
      | some p1 =>
        obtain ⟨e', sA⟩ := p1
        rw [h1] at ho
        simp only at ho
        obtain ⟨w1, x1, d1, t1⟩ := instLPEnterTF2_grows hwf hl ke ht h1
        obtain ⟨-, x3, -, -⟩ := lp_fin (Ext.refl _) w1 t1 ho ⟨isSomeN_ext x1 kn, d1⟩
        obtain ⟨hi', htab⟩ := internF2_inv ho
        have e1 := henter e he s e' sA hwf hl ke ht h1 st2 ⟨w1, hg.2.1, x3.trans hg.2.2⟩
        have ei : ({ st := st2, tab := sA.tab } : ILPS).internF2 (.proj sn i e') =
            some (r, { st := st2, tab := sA.tab }) :=
          internF2_of (internE2_replay w1 hi' hg)
        rw [go_proj_run (s := { st := st2, tab := s.tab }) hm hv2 he e1 ei, put_eq h r htab]
    · cases hrun

/-! ## The definitions of the statements -/

/-- The walk of `h` replays at `st` with the answer `r`: from `st` and the empty table it answers `r` and leaves the
store `st`. -/
def Replays (ks us : List Handle) (st : Store) (h r : Handle) : Prop :=
  ∃ t, instLPGoTF2 ks us h { st := st } = some (r, { st := st, tab := t })

/-- Every entry of a T14 table replays at `st`. -/
def TabR (ks us : List Handle) (st : Store) (tab : Nat → Option (Handle × Handle)) : Prop :=
  ∀ i k r, tab i = some (k, r) → Replays ks us st k r

theorem TabR.empty (ks us : List Handle) (st : Store) : TabR ks us st (fun _ => none) := by
  intro i k r h; cases h

/-- A replaying walk replays on a grown store. -/
theorem replays_grow {ks us : List Handle} {st st' : Store} {h r : Handle} (hl : LvOK ks us st = true)
    (hr : Replays ks us st h r) (hg : Grown st st') : Replays ks us st' h r := by
  obtain ⟨t, hw⟩ := hr
  exact ⟨t, walk_grow h { st := st } r { st := st, tab := t } hg.1 hl (LPTabDec.empty st) hw st' hg⟩

/-! ## Tables of replaying entries -/

/-- A replaying entry's answer decodes. -/
theorem replays_dec {st : Store} {h r : Handle} (hwf : st.WF2) (hl : LvOK ks us st = true)
    (hr : Replays ks us st h r) : (st.decodeE r).isSome := by
  obtain ⟨t, hw⟩ := hr
  have hd := walk_dec hwf (empty_miss st h) hw
  exact (instLPGoTF2_grows h { st := st } r { st := st, tab := t } hwf hl hd (LPTabDec.empty st) hw).2.2.1

theorem TabR.dec {st : Store} {t : Nat → Option (Handle × Handle)} (hwf : st.WF2) (hl : LvOK ks us st = true)
    (ht : TabR ks us st t) : LPTabDec st t :=
  fun i k r hi => replays_dec hwf hl (ht i k r hi)

theorem TabR.grow {st st' : Store} {t : Nat → Option (Handle × Handle)} (hl : LvOK ks us st = true)
    (ht : TabR ks us st t) (hg : Grown st st') : TabR ks us st' t :=
  fun i k r hi => replays_grow hl (ht i k r hi) hg

/-- The slot write of a replaying answer keeps a table of replaying entries. -/
theorem TabR.put {st : Store} {t : Nat → Option (Handle × Handle)} {h r : Handle} (ht : TabR ks us st t)
    (hr : Replays ks us st h r) (s : ILPS) (hs : s.tab = t) : TabR ks us st (s.put h r).tab := by
  intro i k r' hi
  simp only [ILPS.put] at hi
  split at hi
  · simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact hr
  · rw [hs] at hi; exact ht i k r' hi

/-! ## The walk from a table of replaying entries -/

/-- **A run from a table of replaying entries** leaves a table of replaying entries, its answer replays at the store
it leaves, and every other table of replaying entries gives the same answer and the same store. -/
theorem walk_main : ∀ (h : Handle) (s : ILPS) (r : Handle) (s1 : ILPS),
    s.st.WF2 → LvOK ks us s.st = true → TabR ks us s.st s.tab →
    instLPGoTF2 ks us h s = some (r, s1) →
    TabR ks us s1.st s1.tab ∧ Replays ks us s1.st h r ∧
      ∀ t2, TabR ks us s.st t2 →
        ∃ t2', instLPGoTF2 ks us h { st := s.st, tab := t2 } = some (r, { st := s1.st, tab := t2' }) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ (s : ILPS) (r : Handle) (s1 : ILPS),
      s.st.WF2 → LvOK ks us s.st = true → TabR ks us s.st s.tab →
      instLPEnterTF2 ks us x s = some (r, s1) →
      TabR ks us s1.st s1.tab ∧ ∀ t2, TabR ks us s.st t2 →
        ∃ t2', instLPEnterTF2 ks us x { st := s.st, tab := t2 } = some (r, { st := s1.st, tab := t2' }) := by
    intro x hx s r s1 hwf hl ht hrun
    cases hc : s.st.hasLP x with
    | false =>
      rw [enter_cut hc] at hrun
      simp only [Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨ht, fun t2 _ => ⟨t2, enter_cut (s := { st := s.st, tab := t2 }) hc⟩⟩
    | true =>
      rw [enter_go hc] at hrun
      obtain ⟨a1, -, a3⟩ := ih x hx s r s1 hwf hl ht hrun
      refine ⟨a1, fun t2 h2 => ?_⟩
      obtain ⟨t2', e⟩ := a3 t2 h2
      exact ⟨t2', (enter_go (s := { st := s.st, tab := t2 }) hc).trans e⟩
  have hboth : ∀ (s : ILPS) (r : Handle) (s1 : ILPS),
      s.st.WF2 → LvOK ks us s.st = true → TabR ks us s.st s.tab → s.hit h = none →
      instLPGoTF2 ks us h s = some (r, s1) →
      (s1 = s ∨ ∃ sX : ILPS, s1 = sX.put h r ∧ TabR ks us s1.st sX.tab) ∧
      ∀ t2, TabR ks us s.st t2 → ({ st := s.st, tab := t2 } : ILPS).hit h = none →
        ∃ t2', instLPGoTF2 ks us h { st := s.st, tab := t2 } = some (r, { st := s1.st, tab := t2' }) := by
    intro s r s1 hwf hl ht hh hrun
    have hT := ht.dec hwf hl
    rw [instLPGoTF2.eq_def] at hrun
    simp only [hh] at hrun
    cases hv : s.st.viewE? h with
    | none => rw [hv] at hrun; cases hrun
    | some v =>
    rw [hv] at hrun
    cases v with
    | bvar _ => cases hrun; exact ⟨Or.inl rfl, fun t2 _ hm2 => ⟨t2, go_bvar hm2 hv⟩⟩
    | natLit _ => cases hrun; exact ⟨Or.inl rfl, fun t2 _ hm2 => ⟨t2, go_lit hm2 hv (Or.inl ⟨_, rfl⟩)⟩⟩
    | strLit _ => cases hrun; exact ⟨Or.inl rfl, fun t2 _ hm2 => ⟨t2, go_lit hm2 hv (Or.inr ⟨_, rfl⟩)⟩⟩
    | sort u =>
      have ku := ConLecheX86.Prove.F5c.lp_kids_sort hwf.toWF hv
      simp only at hrun
      obtain ⟨s2, ho, rfl⟩ := ilpOut_inv hrun
      split at ho
      · cases ho
      · rename_i u' st₁ h1
        obtain ⟨w1, x1, d1⟩ := substLW_grows u s.st u' st₁ hwf hl ku h1
        obtain ⟨w3, x3, -, -⟩ := lp_fin (s := { st := st₁, tab := s.tab }) (Ext.refl _) w1 (hT.ext x1) ho d1
        obtain ⟨hi', htab⟩ := internF2_inv ho
        refine ⟨Or.inr ⟨s2, rfl, ?_⟩, fun t2 _ hm2 => ?_⟩
        · rw [htab]; exact ht.grow hl ⟨hwf, w3, x1.trans x3⟩
        · exact ⟨_, go_sort_run (s := { st := s.st, tab := t2 }) (s2 := { st := s2.st, tab := t2 }) (st1 := st₁) hm2 hv h1
            (internF2_of (s := { st := st₁, tab := t2 }) hi')⟩
    | const n vs =>
      obtain ⟨kn, kvs⟩ := ConLecheX86.Prove.F5c.lp_kids_const hwf.toWF hv
      simp only at hrun
      obtain ⟨s2, ho, rfl⟩ := ilpOut_inv hrun
      split at ho
      · cases ho
      · rename_i vs' st₁ h1
        obtain ⟨w1, x1, d1⟩ := substLsNodeW_grows hwf hl kvs h1
        obtain ⟨w3, x3, -, -⟩ := lp_fin (s := { st := st₁, tab := s.tab }) (Ext.refl _) w1 (hT.ext x1) ho
          ⟨isSomeN_ext x1 kn, d1⟩
        obtain ⟨hi', htab⟩ := internF2_inv ho
        refine ⟨Or.inr ⟨s2, rfl, ?_⟩, fun t2 _ hm2 => ?_⟩
        · rw [htab]; exact ht.grow hl ⟨hwf, w3, x1.trans x3⟩
        · exact ⟨_, go_const_run (s := { st := s.st, tab := t2 }) (s2 := { st := s2.st, tab := t2 }) (st1 := st₁) hm2 hv h1
            (internF2_of (s := { st := st₁, tab := t2 }) hi')⟩
    | fvar idx ty =>
      have kt := ConLecheX86.Prove.F5c.lp_kids_fvar hwf.toWF hv
      simp only at hrun
      split at hrun
      · rename_i hty
        obtain ⟨s2, ho, rfl⟩ := ilpOut_inv hrun
        cases h1 : instLPEnterTF2 ks us ty s with
        | none => rw [h1] at ho; cases ho
        | some p1 =>
          obtain ⟨ty', sA⟩ := p1
          rw [h1] at ho
          simp only at ho
          split at ho
          case isFalse => cases ho
          rename_i hix
          obtain ⟨w1, x1, d1, q1⟩ := instLPEnterTF2_grows hwf hl kt hT h1
          obtain ⟨w3, x3, -, -⟩ := lp_fin (Ext.refl _) w1 q1 ho d1
          obtain ⟨hi', htab⟩ := internF2_inv ho
          obtain ⟨r1, c1⟩ := henter ty hty s ty' sA hwf hl ht h1
          refine ⟨Or.inr ⟨s2, rfl, ?_⟩, fun t2 h2 hm2 => ?_⟩
          · rw [htab]; exact r1.grow (lvOK_ext x1 hl) ⟨w1, w3, x3⟩
          · obtain ⟨tA, eA⟩ := c1 t2 h2
            exact ⟨_, go_fvar_run (s := { st := s.st, tab := t2 }) (s1 := { st := sA.st, tab := tA })
              (s2 := { st := s2.st, tab := tA }) hm2 hv hty hix eA (internF2_of (s := { st := sA.st, tab := tA }) hi')⟩
      · cases hrun
    | app f a =>
      obtain ⟨kf, ka⟩ := kids_app hwf.toWF hv
      simp only at hrun
      split at hrun
      · rename_i hf
        split at hrun
        · rename_i ha
          obtain ⟨s3, ho, rfl⟩ := ilpOut_inv hrun
          cases h1 : instLPEnterTF2 ks us f s with
          | none => rw [h1] at ho; cases ho
          | some p1 =>
            obtain ⟨f', sA⟩ := p1
            rw [h1] at ho
            simp only at ho
            obtain ⟨w1, x1, d1, q1⟩ := instLPEnterTF2_grows hwf hl kf hT h1
            cases h2 : instLPEnterTF2 ks us a sA with
            | none => rw [h2] at ho; cases ho
            | some p2 =>
              obtain ⟨a', sB⟩ := p2
              rw [h2] at ho
              simp only at ho
              obtain ⟨w2, x2, d2, q2⟩ := instLPEnterTF2_grows w1 (lvOK_ext x1 hl) (isSome_ext x1 ka) q1 h2
              obtain ⟨w3, x3, -, -⟩ := lp_fin (Ext.refl _) w2 q2 ho ⟨isSome_ext x2 d1, d2⟩
              obtain ⟨hi', htab⟩ := internF2_inv ho
              obtain ⟨r1, c1⟩ := henter f hf s f' sA hwf hl ht h1
              obtain ⟨r2, c2⟩ := henter a ha sA a' sB w1 (lvOK_ext x1 hl) r1 h2
              refine ⟨Or.inr ⟨s3, rfl, ?_⟩, fun t2 h2' hm2 => ?_⟩
              · rw [htab]; exact r2.grow (lvOK_ext (x1.trans x2) hl) ⟨w2, w3, x3⟩
              · obtain ⟨tA, eA⟩ := c1 t2 h2'
                have rA := (henter f hf { st := s.st, tab := t2 } f' { st := sA.st, tab := tA } hwf hl h2' eA).1
                obtain ⟨tB, eB⟩ := c2 tA rA
                exact ⟨_, go_app_run (s := { st := s.st, tab := t2 }) (s1 := { st := sA.st, tab := tA })
                  (s2 := { st := sB.st, tab := tB }) (s3 := { st := s3.st, tab := tB }) hm2 hv hf ha eA eB
                  (internF2_of (s := { st := sB.st, tab := tB }) hi')⟩
        · cases hrun
      · cases hrun
    | lam t b =>
      obtain ⟨kt, kb⟩ := kids_lam hwf.toWF hv
      simp only at hrun
      split at hrun
      · rename_i htt
        split at hrun
        · rename_i hb
          obtain ⟨s3, ho, rfl⟩ := ilpOut_inv hrun
          cases h1 : instLPEnterTF2 ks us t s with
          | none => rw [h1] at ho; cases ho
          | some p1 =>
            obtain ⟨t', sA⟩ := p1
            rw [h1] at ho
            simp only at ho
            obtain ⟨w1, x1, d1, q1⟩ := instLPEnterTF2_grows hwf hl kt hT h1
            cases h2 : instLPEnterTF2 ks us b sA with
            | none => rw [h2] at ho; cases ho
            | some p2 =>
              obtain ⟨b', sB⟩ := p2
              rw [h2] at ho
              simp only at ho
              obtain ⟨w2, x2, d2, q2⟩ := instLPEnterTF2_grows w1 (lvOK_ext x1 hl) (isSome_ext x1 kb) q1 h2
              obtain ⟨w3, x3, -, -⟩ := lp_fin (Ext.refl _) w2 q2 ho ⟨isSome_ext x2 d1, d2⟩
              obtain ⟨hi', htab⟩ := internF2_inv ho
              obtain ⟨r1, c1⟩ := henter t htt s t' sA hwf hl ht h1
              obtain ⟨r2, c2⟩ := henter b hb sA b' sB w1 (lvOK_ext x1 hl) r1 h2
              refine ⟨Or.inr ⟨s3, rfl, ?_⟩, fun t2 h2' hm2 => ?_⟩
              · rw [htab]; exact r2.grow (lvOK_ext (x1.trans x2) hl) ⟨w2, w3, x3⟩
              · obtain ⟨tA, eA⟩ := c1 t2 h2'
                have rA := (henter t htt { st := s.st, tab := t2 } t' { st := sA.st, tab := tA } hwf hl h2' eA).1
                obtain ⟨tB, eB⟩ := c2 tA rA
                exact ⟨_, go_lam_run (s := { st := s.st, tab := t2 }) (s1 := { st := sA.st, tab := tA })
                  (s2 := { st := sB.st, tab := tB }) (s3 := { st := s3.st, tab := tB }) hm2 hv htt hb eA eB
                  (internF2_of (s := { st := sB.st, tab := tB }) hi')⟩
        · cases hrun
      · cases hrun
    | forallE t b =>
      obtain ⟨kt, kb⟩ := kids_forallE hwf.toWF hv
      simp only at hrun
      split at hrun
      · rename_i htt
        split at hrun
        · rename_i hb
          obtain ⟨s3, ho, rfl⟩ := ilpOut_inv hrun
          cases h1 : instLPEnterTF2 ks us t s with
          | none => rw [h1] at ho; cases ho
          | some p1 =>
            obtain ⟨t', sA⟩ := p1
            rw [h1] at ho
            simp only at ho
            obtain ⟨w1, x1, d1, q1⟩ := instLPEnterTF2_grows hwf hl kt hT h1
            cases h2 : instLPEnterTF2 ks us b sA with
            | none => rw [h2] at ho; cases ho
            | some p2 =>
              obtain ⟨b', sB⟩ := p2
              rw [h2] at ho
              simp only at ho
              obtain ⟨w2, x2, d2, q2⟩ := instLPEnterTF2_grows w1 (lvOK_ext x1 hl) (isSome_ext x1 kb) q1 h2
              obtain ⟨w3, x3, -, -⟩ := lp_fin (Ext.refl _) w2 q2 ho ⟨isSome_ext x2 d1, d2⟩
              obtain ⟨hi', htab⟩ := internF2_inv ho
              obtain ⟨r1, c1⟩ := henter t htt s t' sA hwf hl ht h1
              obtain ⟨r2, c2⟩ := henter b hb sA b' sB w1 (lvOK_ext x1 hl) r1 h2
              refine ⟨Or.inr ⟨s3, rfl, ?_⟩, fun t2 h2' hm2 => ?_⟩
              · rw [htab]; exact r2.grow (lvOK_ext (x1.trans x2) hl) ⟨w2, w3, x3⟩
              · obtain ⟨tA, eA⟩ := c1 t2 h2'
                have rA := (henter t htt { st := s.st, tab := t2 } t' { st := sA.st, tab := tA } hwf hl h2' eA).1
                obtain ⟨tB, eB⟩ := c2 tA rA
                exact ⟨_, go_forallE_run (s := { st := s.st, tab := t2 }) (s1 := { st := sA.st, tab := tA })
                  (s2 := { st := sB.st, tab := tB }) (s3 := { st := s3.st, tab := tB }) hm2 hv htt hb eA eB
                  (internF2_of (s := { st := sB.st, tab := tB }) hi')⟩
        · cases hrun
      · cases hrun
    | letE t x b =>
      obtain ⟨kt, kx, kb⟩ := kids_letE hwf.toWF hv
      simp only at hrun
      split at hrun
      · rename_i htt
        split at hrun
        · rename_i hx
          split at hrun
          · rename_i hb
            obtain ⟨s4, ho, rfl⟩ := ilpOut_inv hrun
            cases h1 : instLPEnterTF2 ks us t s with
            | none => rw [h1] at ho; cases ho
            | some p1 =>
              obtain ⟨t', sA⟩ := p1
              rw [h1] at ho
              simp only at ho
              obtain ⟨w1, x1, d1, q1⟩ := instLPEnterTF2_grows hwf hl kt hT h1
              cases h2 : instLPEnterTF2 ks us x sA with
              | none => rw [h2] at ho; cases ho
              | some p2 =>
                obtain ⟨x', sB⟩ := p2
                rw [h2] at ho
                simp only at ho
                obtain ⟨w2, x2, d2, q2⟩ := instLPEnterTF2_grows w1 (lvOK_ext x1 hl) (isSome_ext x1 kx) q1 h2
                cases h3 : instLPEnterTF2 ks us b sB with
                | none => rw [h3] at ho; cases ho
                | some p3 =>
                  obtain ⟨b', sC⟩ := p3
                  rw [h3] at ho
                  simp only at ho
                  obtain ⟨w3, x3, d3, q3⟩ := instLPEnterTF2_grows w2 (lvOK_ext (x1.trans x2) hl)
                    (isSome_ext (x1.trans x2) kb) q2 h3
                  obtain ⟨w4, x4, -, -⟩ := lp_fin (Ext.refl _) w3 q3 ho
                    ⟨isSome_ext (x2.trans x3) d1, isSome_ext x3 d2, d3⟩
                  obtain ⟨hi', htab⟩ := internF2_inv ho
                  obtain ⟨r1, c1⟩ := henter t htt s t' sA hwf hl ht h1
                  obtain ⟨r2, c2⟩ := henter x hx sA x' sB w1 (lvOK_ext x1 hl) r1 h2
                  obtain ⟨r3, c3⟩ := henter b hb sB b' sC w2 (lvOK_ext (x1.trans x2) hl) r2 h3
                  refine ⟨Or.inr ⟨s4, rfl, ?_⟩, fun t2 h2' hm2 => ?_⟩
                  · rw [htab]; exact r3.grow (lvOK_ext ((x1.trans x2).trans x3) hl) ⟨w3, w4, x4⟩
                  · obtain ⟨tA, eA⟩ := c1 t2 h2'
                    have rA := (henter t htt { st := s.st, tab := t2 } t' { st := sA.st, tab := tA } hwf hl h2'
                      eA).1
                    obtain ⟨tB, eB⟩ := c2 tA rA
                    have rB := (henter x hx { st := sA.st, tab := tA } x' { st := sB.st, tab := tB } w1
                      (lvOK_ext x1 hl) rA eB).1
                    obtain ⟨tC, eC⟩ := c3 tB rB
                    exact ⟨_, go_letE_run (s := { st := s.st, tab := t2 }) (s1 := { st := sA.st, tab := tA })
                      (s2 := { st := sB.st, tab := tB }) (s3 := { st := sC.st, tab := tC })
                      (s4 := { st := s4.st, tab := tC }) hm2 hv htt hx hb eA eB eC
                      (internF2_of (s := { st := sC.st, tab := tC }) hi')⟩
          · cases hrun
        · cases hrun
      · cases hrun
    | proj sn i e =>
      obtain ⟨kn, ke⟩ := kids_proj hwf.toWF hv
      simp only at hrun
      split at hrun
      · rename_i he
        obtain ⟨s2, ho, rfl⟩ := ilpOut_inv hrun
        cases h1 : instLPEnterTF2 ks us e s with
        | none => rw [h1] at ho; cases ho
        | some p1 =>
          obtain ⟨e', sA⟩ := p1
          rw [h1] at ho
          simp only at ho
          obtain ⟨w1, x1, d1, q1⟩ := instLPEnterTF2_grows hwf hl ke hT h1
          obtain ⟨w3, x3, -, -⟩ := lp_fin (Ext.refl _) w1 q1 ho ⟨isSomeN_ext x1 kn, d1⟩
          obtain ⟨hi', htab⟩ := internF2_inv ho
          obtain ⟨r1, c1⟩ := henter e he s e' sA hwf hl ht h1
          refine ⟨Or.inr ⟨s2, rfl, ?_⟩, fun t2 h2 hm2 => ?_⟩
          · rw [htab]; exact r1.grow (lvOK_ext x1 hl) ⟨w1, w3, x3⟩
          · obtain ⟨tA, eA⟩ := c1 t2 h2
            exact ⟨_, go_proj_run (s := { st := s.st, tab := t2 }) (s1 := { st := sA.st, tab := tA })
              (s2 := { st := s2.st, tab := tA }) hm2 hv he eA (internF2_of (s := { st := sA.st, tab := tA }) hi')⟩
      · cases hrun
  have hmiss : ∀ (s : ILPS) (r : Handle) (s1 : ILPS),
      s.st.WF2 → LvOK ks us s.st = true → TabR ks us s.st s.tab → s.hit h = none →
      instLPGoTF2 ks us h s = some (r, s1) →
      ∀ t2, TabR ks us s.st t2 →
        ∃ t2', instLPGoTF2 ks us h { st := s.st, tab := t2 } = some (r, { st := s1.st, tab := t2' }) := by
    intro s r s1 hwf hl ht hh hrun t2 h2
    cases hm2 : ({ st := s.st, tab := t2 } : ILPS).hit h with
    | none => exact (hboth s r s1 hwf hl ht hh hrun).2 t2 h2 hm2
    | some r2 =>
      obtain ⟨t0, e0⟩ := h2 _ _ _ (hit_tab hm2)
      obtain ⟨t', e'⟩ := (hboth s r s1 hwf hl ht hh hrun).2 (fun _ => none) (TabR.empty ks us s.st)
        (empty_miss s.st h)
      have he := e0.symm.trans e'
      simp only [Option.some.injEq, Prod.mk.injEq, ILPS.mk.injEq] at he
      obtain ⟨rfl, hst, -⟩ := he
      exact ⟨t2, by rw [go_hit hm2, hst]⟩
  intro s r s1 hwf hl ht hrun
  cases hh : s.hit h with
  | some r0 =>
    rw [go_hit hh] at hrun
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    have hr0 : Replays ks us s.st h r0 := ht _ _ _ (hit_tab hh)
    refine ⟨ht, hr0, fun t2 h2 => ?_⟩
    obtain ⟨t0, e0⟩ := hr0
    exact hmiss { st := s.st } r0 { st := s.st, tab := t0 } hwf hl (TabR.empty ks us s.st) (empty_miss s.st h) e0
      t2 h2
  | none =>
    have hT := ht.dec hwf hl
    obtain ⟨w9, x9, -, -⟩ := instLPGoTF2_grows h s r s1 hwf hl (walk_dec hwf hh hrun) hT hrun
    have hl9 := lvOK_ext x9 hl
    have eG := walk_grow h s r s1 hwf hl hT hrun s1.st ⟨w9, w9, Ext.refl _⟩
    have hR : Replays ks us s1.st h r := by
      obtain ⟨t', e'⟩ := hmiss { st := s1.st, tab := s.tab } r { st := s1.st, tab := s1.tab } w9 hl9
        (ht.grow hl ⟨hwf, w9, x9⟩) ((hit_st s s1.st h).trans hh) eG (fun _ => none) (TabR.empty ks us s1.st)
      exact ⟨t', e'⟩
    refine ⟨?_, hR, hmiss s r s1 hwf hl ht hh hrun⟩
    rcases (hboth s r s1 hwf hl ht hh hrun).1 with rfl | ⟨sX, rfl, hX⟩
    · exact ht
    · exact TabR.put hX hR sX rfl

/-! ## The statements -/

/-- The answer of a walk replays at the store it leaves, and so does every entry of the table it leaves. -/
theorem walk_replays {ks us : List Handle} {s s' : ILPS} {h r : Handle} (hwf : s.st.WF2)
    (hl : LvOK ks us s.st = true) (ht : TabR ks us s.st s.tab) (hw : instLPGoTF2 ks us h s = some (r, s')) :
    Replays ks us s'.st h r ∧ TabR ks us s'.st s'.tab := by
  obtain ⟨a, b, -⟩ := walk_main h s r s' hwf hl ht hw
  exact ⟨b, a⟩

/-- **A table of replaying entries changes neither the walk's answer nor its store.** -/
theorem walk_tab_indep {ks us : List Handle} {st : Store} {t1 t2 : Nat → Option (Handle × Handle)} {h r : Handle}
    {s1 : ILPS} (hwf : st.WF2) (hl : LvOK ks us st = true) (h1 : TabR ks us st t1) (h2 : TabR ks us st t2)
    (hw : instLPGoTF2 ks us h { st := st, tab := t1 } = some (r, s1)) :
    ∃ t2', instLPGoTF2 ks us h { st := st, tab := t2 } = some (r, { st := s1.st, tab := t2' }) :=
  (walk_main h { st := st, tab := t1 } r s1 hwf hl h1 hw).2.2 t2 h2


end ExprSide

end ConLecheX86.Hand.Lx
