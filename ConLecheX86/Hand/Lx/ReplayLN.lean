import ConLecheX86.Hand.Lx.Replay

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Prove.F5c (isSomeL_ext lp_hasLP_ext lp_ls_kids)

namespace ConLecheX86.Hand.Lx

/-- Every node of `st1` is a node of `st2`, with its entry. -/
def NodesKept (st1 st2 : Store) : Prop :=
  ∀ (g : Handle) (ent : Entry), st1.nodes[g]? = some ent → st2.nodes[g]? = some ent

theorem nk_of {a b c : Store} (hk : KeepsIndex a b) (hx : NodesKept b c) : NodesKept a c :=
  fun g e he => hx g e (hk.1.nodes g e he)

theorem NodesKept.node? {a b : Store} (hk : NodesKept a b) {h : Handle} {v : Node} (hv : a.node? h = some v) :
    b.node? h = some v := by
  simp only [Store.node?, Option.map_eq_some_iff] at hv ⊢
  obtain ⟨ent, he, rfl⟩ := hv
  exact ⟨ent, hk h ent he, rfl⟩

theorem NodesKept.viewL? {a b : Store} (hk : NodesKept a b) {h : Handle} {v : NodeL}
    (hv : a.viewL? h = some v) : b.viewL? h = some v := by
  unfold Store.viewL? at hv ⊢; split at hv
  · rename_i w hn; rw [hk.node? hn]; exact hv
  · cases hv

theorem NodesKept.viewLs? {a b : Store} (hk : NodesKept a b) {h : Handle} {v : List Handle}
    (hv : a.viewLs? h = some v) : b.viewLs? h = some v := by
  unfold Store.viewLs? at hv ⊢; split at hv
  · rename_i w hn; rw [hk.node? hn]; exact hv
  · cases hv

/-- The header flag of a present node is kept. -/
theorem NodesKept.hasLP {a b : Store} (hk : NodesKept a b) {x : Handle} {v : Node} (hn : a.node? x = some v) :
    b.hasLP x = a.hasLP x := by
  have hn' : (a.nodes[x]?).map Entry.node = some v := hn
  cases he : a.nodes[x]? with
  | none => rw [he] at hn'; cases hn'
  | some ent =>
    have e : b.hdrD x = a.hdrD x := by
      delta Store.hdrD Store.hdr?
      rw [hk x ent he, he]
    exact congrArg (fun d => d.lp) e

/-- A node indexed by a store that a well-formed store keeps is found, store unchanged, by `intern2` in every
well-formed store that grew from it. -/
theorem intern2_foundN {s' st1 st2 : Store} {v : Node} {r : Handle} (hk : KeepsIndex s' st1) (hw1 : st1.WF2)
    (hx : NodesKept st1 st2) (hw2 : st2.WF2) (hr : s'.index[v]? = some r) : st2.intern2 v = some (r, st2) := by
  have h1 : st1.node? r = some v := (hw1.index v r).mp (hk.2 v r hr)
  have h2 : st2.index[v]? = some r := (hw2.index v r).mpr (hx.node? h1)
  unfold intern2; rw [h2]

/-- The same for a level list and `internLsC2`. -/
theorem internLsC2_foundN {s' st1 st2 : Store} {hs : List Handle} {r : Handle} (hk : KeepsIndex s' st1)
    (hw1 : st1.WF2) (hx : NodesKept st1 st2) (hw2 : st2.WF2) (hr : s'.index[Node.ls hs]? = some r) :
    st2.internLsC2 hs = some (r, st2) := by
  have h1 : st1.node? r = some (.ls hs) := (hw1.index _ r).mp (hk.2 _ r hr)
  have h2 : st2.index[Node.ls hs]? = some r := (hw2.index _ r).mpr (hx.node? h1)
  exact internC2_ls_hit h2

/-- An interned expression node is found again, at the same handle, in every well-formed store that keeps every
node of the store it left. -/
theorem internE2_replayN {st st1 st2 : Store} {v : NodeE} {h : Handle} (hwf : st.WF2)
    (hi : st.internE2 v = some (h, st1)) (h1 : st1.WF2) (h2 : st2.WF2) (hk : NodesKept st1 st2) :
    st2.internE2 v = some (h, st2) := by
  obtain ⟨-, -, hr⟩ := intern2_keeps (nodesBelowTop_of_WF2 hwf) hi
  exact intern2_foundN (KeepsIndex.refl _) h1 hk h2 hr

/-- A run of `substLWF2` on a decoding level grows the store keeping every node and index entry, and runs again,
answer unchanged and store unchanged, on every well-formed store that keeps every node of a well-formed store that
keeps the store it left. -/
theorem substLWF2_replayN_aux {ks us : List Handle} :
    ∀ (U : Level) (u : Handle) (s : Store) (r : Handle) (s1 : Store), NodesBelowTop s → s.decodeL u = some U →
      substLWF2 s ks us u = some (r, s1) →
      NodesBelowTop s1 ∧ KeepsIndex s s1 ∧
      ∀ st1 st2 : Store, KeepsIndex s1 st1 → st1.WF2 → NodesKept st1 st2 → st2.WF2 →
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
      rw [substLWF2.eq_def, NodesKept.hasLP (nk_of hk hx) (node?_of_viewL hv), ite_eq_left hcut]
    · rename_i hcut
      simp only [hv, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      refine ⟨hb, KeepsIndex.refl _, fun st1 st2 hk hw1 hx hw2 => ?_⟩
      have hx02 : NodesKept s st2 := nk_of hk hx
      rw [substLWF2.eq_def, NodesKept.hasLP hx02 (node?_of_viewL hv), ite_eq_right hcut, hx02.viewL? hv]
  | succ U' ih =>
    intro u s r s1 hb hd hrun
    obtain ⟨a, hv, hlt, ha⟩ := decodeL_inv hd
    rw [substLWF2.eq_def] at hrun
    split at hrun
    · rename_i hcut
      cases hrun
      refine ⟨hb, KeepsIndex.refl _, fun st1 st2 hk hw1 hx hw2 => ?_⟩
      rw [substLWF2.eq_def, NodesKept.hasLP (nk_of hk hx) (node?_of_viewL hv), ite_eq_left hcut]
    · rename_i hcut
      simp only [hv, dite_eq_left hlt] at hrun
      split at hrun
      · cases hrun
      · rename_i a' sa hr₁
        obtain ⟨hba, hka, hra⟩ := ih a s a' sa hb ha hr₁
        obtain ⟨hb1, hk1, hi1⟩ := intern2_keeps hba hrun
        refine ⟨hb1, hka.trans hk1, fun st1 st2 hk hw1 hx hw2 => ?_⟩
        have hx02 : NodesKept s st2 := nk_of ((hka.trans hk1).trans hk) hx
        rw [substLWF2.eq_def, NodesKept.hasLP hx02 (node?_of_viewL hv), ite_eq_right hcut, hx02.viewL? hv]
        simp only [dite_eq_left hlt]
        rw [hra st1 st2 (hk1.trans hk) hw1 hx hw2]
        exact intern2_foundN hk hw1 hx hw2 hi1
  | max U₁ U₂ ih₁ ih₂ =>
    intro u s r s1 hb hd hrun
    obtain ⟨a, b, hv, hla, hlb, ha, hbd⟩ := decodeL_inv hd
    rw [substLWF2.eq_def] at hrun
    split at hrun
    · rename_i hcut
      cases hrun
      refine ⟨hb, KeepsIndex.refl _, fun st1 st2 hk hw1 hx hw2 => ?_⟩
      rw [substLWF2.eq_def, NodesKept.hasLP (nk_of hk hx) (node?_of_viewL hv), ite_eq_left hcut]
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
          have hx02 : NodesKept s st2 := nk_of (((hka.trans hkb).trans hk1).trans hk) hx
          rw [substLWF2.eq_def, NodesKept.hasLP hx02 (node?_of_viewL hv), ite_eq_right hcut, hx02.viewL? hv]
          simp only [dite_eq_left hla, dite_eq_left hlb]
          rw [hra st1 st2 ((hkb.trans hk1).trans hk) hw1 hx hw2]
          simp only
          rw [hrb st1 st2 (hk1.trans hk) hw1 hx hw2]
          exact intern2_foundN hk hw1 hx hw2 hi1
  | imax U₁ U₂ ih₁ ih₂ =>
    intro u s r s1 hb hd hrun
    obtain ⟨a, b, hv, hla, hlb, ha, hbd⟩ := decodeL_inv hd
    rw [substLWF2.eq_def] at hrun
    split at hrun
    · rename_i hcut
      cases hrun
      refine ⟨hb, KeepsIndex.refl _, fun st1 st2 hk hw1 hx hw2 => ?_⟩
      rw [substLWF2.eq_def, NodesKept.hasLP (nk_of hk hx) (node?_of_viewL hv), ite_eq_left hcut]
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
          have hx02 : NodesKept s st2 := nk_of (((hka.trans hkb).trans hk1).trans hk) hx
          rw [substLWF2.eq_def, NodesKept.hasLP hx02 (node?_of_viewL hv), ite_eq_right hcut, hx02.viewL? hv]
          simp only [dite_eq_left hla, dite_eq_left hlb]
          rw [hra st1 st2 ((hkb.trans hk1).trans hk) hw1 hx hw2]
          simp only
          rw [hrb st1 st2 (hk1.trans hk) hw1 hx hw2]
          exact intern2_foundN hk hw1 hx hw2 hi1
  | param N =>
    intro u s r s1 hb hd hrun
    obtain ⟨nh, hv, -, -⟩ := decodeL_inv hd
    rw [substLWF2.eq_def] at hrun
    split at hrun
    · rename_i hcut
      cases hrun
      refine ⟨hb, KeepsIndex.refl _, fun st1 st2 hk hw1 hx hw2 => ?_⟩
      rw [substLWF2.eq_def, NodesKept.hasLP (nk_of hk hx) (node?_of_viewL hv), ite_eq_left hcut]
    · rename_i hcut
      simp only [hv, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      refine ⟨hb, KeepsIndex.refl _, fun st1 st2 hk hw1 hx hw2 => ?_⟩
      have hx02 : NodesKept s st2 := nk_of hk hx
      rw [substLWF2.eq_def, NodesKept.hasLP hx02 (node?_of_viewL hv), ite_eq_right hcut, hx02.viewL? hv]

/-- `lvl_subst`'s model replays on every well-formed store that keeps every node of the store it left. -/
theorem substLWF2_replayN {st st1 st2 : Store} {ks us : List Handle} {u u' : Handle} (hwf : st.WF2)
    (hd : (st.decodeL u).isSome)
    (hs : substLWF2 st ks us u = some (u', st1)) (h1 : st1.WF2) (h2 : st2.WF2) (hk : NodesKept st1 st2) :
    substLWF2 st2 ks us u = some (u', st2) := by
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hd
  exact (substLWF2_replayN_aux U u st u' st1 (nodesBelowTop_of_WF2 hwf) hU hs).2.2 st1 st2
    (KeepsIndex.refl _) h1 hk h2

/-- The list form of `substLWF2_replayN_aux`. -/
theorem substLsWF2_replayN_aux {ks us : List Handle} :
    ∀ (hs : List Handle) (s : Store) (hs' : List Handle) (s1 : Store), NodesBelowTop s →
      (∀ v ∈ hs, (s.decodeL v).isSome) → substLsWF2 ks us s hs = some (hs', s1) →
      NodesBelowTop s1 ∧ KeepsIndex s s1 ∧
      ∀ st1 st2 : Store, KeepsIndex s1 st1 → st1.WF2 → NodesKept st1 st2 → st2.WF2 →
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
        obtain ⟨hba, hka, hra⟩ := substLWF2_replayN_aux U x s x' sa hb hU hx
        have hd' : ∀ v ∈ xs, (sa.decodeL v).isSome := fun v hv => isSomeL_ext hka.1 (hd v (by simp [hv]))
        obtain ⟨hbb, hkb, hrb⟩ := ih sa xs' sb hba hd' hxs
        refine ⟨hbb, hka.trans hkb, fun st1 st2 hk hw1 hx2 hw2 => ?_⟩
        rw [ConLecheX86.F2.Prove.F5c.lp_substLsW_cons, hra st1 st2 (hkb.trans hk) hw1 hx2 hw2]
        simp only
        rw [hrb st1 st2 hk hw1 hx2 hw2]

/-- The level-list node's remap replays on every well-formed store that keeps every node of the store it left. -/
theorem substLsNodeWMkF2_replayN {st st1 st2 : Store} {ks us : List Handle} {vs vs' : Handle} (hwf : st.WF2)
    (hd : (st.decodeLs vs).isSome)
    (hs : substLsNodeWMkF2 st ks us vs = some (vs', st1)) (h1 : st1.WF2) (h2 : st2.WF2) (hk : NodesKept st1 st2) :
    substLsNodeWMkF2 st2 ks us vs = some (vs', st2) := by
  obtain ⟨hs0, hv, hall⟩ := lp_ls_kids hd
  rw [ConLecheX86.F2.Prove.F5c.lp_lsnode_def] at hs
  rw [ConLecheX86.F2.Prove.F5c.lp_lsnode_def]
  split at hs
  · rename_i hcut
    cases hs
    rw [NodesKept.hasLP hk (node?_of_viewLs hv), ite_eq_left hcut]
  · rename_i hcut
    simp only [hv] at hs
    split at hs
    · cases hs
    · rename_i hs' sa hr₁
      obtain ⟨hba, hka, hra⟩ := substLsWF2_replayN_aux hs0 st hs' sa (nodesBelowTop_of_WF2 hwf) hall hr₁
      obtain ⟨-, hk1, hi1⟩ := internLsC2_keeps hba hs
      have hx02 : NodesKept st st2 := nk_of (hka.trans hk1) hk
      rw [NodesKept.hasLP hx02 (node?_of_viewLs hv), ite_eq_right hcut, hx02.viewLs? hv]
      simp only
      rw [hra st1 st2 hk1 h1 hk h2]
      exact internLsC2_foundN (KeepsIndex.refl _) h1 hk h2 hi1

end ConLecheX86.Hand.Lx
