import ConLecheX86.Hand.Kept.LrSlot
import ConLecheX86.Hand.Kept.FlushKeep
import ConLecheX86.Hand.Kept.ExtN
import ConLecheX86.M3k.Model
import ConLecheX86.M4a.Env
import ConLecheX86.F2.Prove.Walk.LrTopF

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Prove.F5c (u32Of)
open ConLecheX86.F2.Prove.Walk.Lr (topF Stays)

namespace ConLecheX86.Hand.Kept.LrTab

/-- The twelve cells of the key: `L`, zeros, the entries `v 0 .. v (k - 1)`; `upto` of them are there (the loop that writes them counts
it up to `k`). -/
def KeyCells (L k : Nat) (v : Nat → Nat) (upto : Nat) (W : List (BitVec 64)) : Prop :=
  W.length = 6 ∧ ∀ c, c < 12 → u32Of W c =
    if c = 0 then L else if c < 12 - k then 0 else if c - (12 - k) < upto then v (c - (12 - k)) else 0

/-- The seven words are the key of the term `e`, the values `vs` and the constant node `L`. -/
def IsKey (e : Handle) (vs : List (BitVec 32)) (L : Handle) (key : List (BitVec 64)) : Prop :=
  ∃ w0 w1 w2 w3 w5 w6 w7 : BitVec 64, key = [w0, w1, w2, w3, w5, w6, w7] ∧ w0.toNat = (vs.length + 2 ^ 23) * 2 ^ 32 + e ∧
    KeyCells L vs.length (fun i => (vs.getD i 0).toNat) vs.length [w7, w6, w5, w3, w2, w1]

theorem word0_inj {a b e e' : Nat} (he : e < 2 ^ 32) (he' : e' < 2 ^ 32)
    (h : (a + 2 ^ 23) * 2 ^ 32 + e = (b + 2 ^ 23) * 2 ^ 32 + e') : a = b ∧ e = e' := by omega

/-- **A key is of one term, one list of values and one node.** -/
theorem IsKey.inj {e e' : Handle} {vs vs' : List (BitVec 32)} {L L' : Handle} {key : List (BitVec 64)} (h : IsKey e vs L key)
    (h' : IsKey e' vs' L' key) (he : e < 2 ^ 32) (he' : e' < 2 ^ 32) (hk : vs.length ≤ 11) (hk' : vs'.length ≤ 11) :
    e = e' ∧ vs = vs' ∧ L = L' := by
  obtain ⟨w0, w1, w2, w3, w5, w6, w7, rfl, h0, -, hc⟩ := h
  obtain ⟨w0', w1', w2', w3', w5', w6', w7', hw, h0', -, hc'⟩ := h'
  simp only [List.cons.injEq, and_true] at hw
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hw
  obtain ⟨hl, hee⟩ := word0_inj he he' (h0.symm.trans h0')
  refine ⟨hee, List.ext_getElem hl fun i hi hi' => ?_, ?_⟩
  · have a := hc (12 - vs.length + i) (by omega)
    have b := hc' (12 - vs.length + i) (by omega)
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show 12 - vs.length + i - (12 - vs.length) = i by omega,
      ite_eq_left hi] at a
    rw [a, ← hl, ite_eq_right (by omega), ite_eq_right (by omega), show 12 - vs.length + i - (12 - vs.length) = i by omega,
      ite_eq_left hi] at b
    simp only at b
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
      Option.getD_some, Option.getD_some] at b
    exact BitVec.eq_of_toNat_eq b
  · have a := hc 0 (by decide)
    have b := hc' 0 (by decide)
    rw [a] at b
    simpa using b

/-- The values as the walk takes them. -/
def valsOf (vs : List (BitVec 32)) : Array Handle := (vs.map fun v => v.toNat).toArray

/-- **The meaning of an entry**: its key words, its answer word. -/
def Means (fe : EnvV) (st : Store) (key : List (BitVec 64)) (r : BitVec 64) : Prop :=
  ∃ (e : Handle) (vs : List (BitVec 32)) (L cn usn : Handle) (c : CInfoH) (us : List Handle),
    IsKey e vs L key ∧ e < 2 ^ 32 ∧ vs.length ≤ 11 ∧ st.viewE? L = some (.const cn usn) ∧ fe.base.findH st cn = some c ∧
      st.viewLs? usn = some us ∧ Stays (topF false c.cv.lps us (valsOf vs) e) st r.toNat

/-- A record is found again when the constants' numbers and the records there are kept. -/
theorem findH_keep {st st' : Store} {E E' : EnvT} {n : Handle} {c : CInfoH} (h : E.findH st n = some c)
    (hd : ∀ i, st.declOf n = i + 1 → st'.declOf n = i + 1) (hc : ∀ i : Nat, E.consts[i]? = some c → E'.consts[i]? = some c) :
    E'.findH st' n = some c := by
  unfold EnvT.findH at h ⊢
  split at h
  · rename_i i hi
    rw [hd i hi]
    exact hc i h
  · cases h

/-- The meaning is kept when the store keeps its entries and the table of constants its records. -/
theorem Means.keep {fe fe' : EnvV} {st st' : Store} {key : List (BitVec 64)} {r : BitVec 64} (h : Means fe st key r) (hx : ExtN st st')
    (hf : ∀ L n u c, st.viewE? L = some (.const n u) → fe.base.findH st n = some c → fe'.base.findH st' n = some c) : Means fe' st' key r := by
  obtain ⟨e, vs, L, cn, usn, c, us, hk, he, hl, hv, hc, hu, hs⟩ := h
  exact ⟨e, vs, L, cn, usn, c, us, hk, he, hl, hx.viewE? hv, hf _ _ _ _ hv hc, ConLecheX86.Hand.Lx.viewLs_keptN hx hu, hs.mono hx⟩

theorem Means.ext {fe : EnvV} {st st' : Store} {key : List (BitVec 64)} {r : BitVec 64} (h : Means fe st key r) (_hwf : st.WF)
    (hx : Ext st st') (hd : st'.decl = st.decl) : Means fe st' key r :=
  h.keep (Ext.toN hx) fun _ _ _ _ _ hc => findH_keep hc (fun _ hi => by rw [← hi]; unfold Store.declOf; rw [hd]) fun _ h => h

/-- An install of one constant (its name not declared before). -/
theorem Means.install {fe : EnvV} {st : Store} {c : CInfoH} {key : List (BitVec 64)} {r : BitVec 64} (h : Means fe st key r)
    (hn : st.declOf c.cv.name = 0) :
    Means { fe with base := (EnvT.pushConst st fe.base c).2 } (EnvT.pushConst st fe.base c).1 key r := by
  refine h.keep (fun _ _ he => he) fun _ n _ c' _ hc => findH_keep hc (fun i hi => ?_) fun i h => ?_
  · have hne : c.cv.name ≠ n := fun heq => by rw [heq, hi] at hn; cases hn
    show (st.setDecl c.cv.name (fe.base.consts.size + 1)).declOf n = i + 1
    rw [← hi]
    unfold Store.declOf Store.setDecl
    simp only [Std.HashMap.getD_insert, beq_iff_eq, hne, ite_false]
  · show (fe.base.consts.push c)[i]? = some c'
    have hi : i < fe.base.consts.size := by
      rcases Nat.lt_or_ge i fe.base.consts.size with h' | h'
      · exact h'
      · rw [Array.getElem?_eq_none h'] at h; cases h
    rw [Array.getElem?_push_lt hi, ← Array.getElem?_eq_getElem hi]; exact h

/-- A change of the overlay, the table unchanged. -/
theorem Means.view {fe fe' : EnvV} {st : Store} {key : List (BitVec 64)} {r : BitVec 64} (hb : fe'.base = fe.base)
    (h : Means fe st key r) : Means fe' st key r :=
  h.keep (ExtN.refl _) fun _ _ _ _ _ hc => by rw [hb]; exact hc

/-- An append of projection tables to the base. -/
theorem Means.tables {fe : EnvV} {st : Store} {key : List (BitVec 64)} {r : BitVec 64} (Q : List ProjTableH)
    (h : Means fe st key r) :
    Means { fe with base := { fe.base with tables := fe.base.tables ++ Q.toArray } } st key r :=
  h.keep (ExtN.refl _) fun _ _ _ _ _ hc => hc

/-- The meaning of a slot says nothing of what is open now. -/
theorem Means.withCtx {fe : EnvV} {st : Store} {key : List (BitVec 64)} {r : BitVec 64} (h : Means fe st key r) (G : List Handle) :
    Means fe (st.withCtx G) key r := h.keep (fun _ _ he => he) fun _ _ _ _ _ hc => hc

/-- A retop. -/
theorem Means.retop {fe : EnvV} {st : Store} {key : List (BitVec 64)} {r : BitVec 64} (t c : Nat) (hwf : st.WF)
    (h : Means fe st key r) : Means fe (st.restrict (fun g => decide (g < st.top)) t c) key r :=
  h.keep (extN_retop hwf t c) fun L n u _ hv hc => findH_keep hc (fun i hi => by
    have hn : st.node? L = some (.e (.const n u)) := ConLecheX86.Hand.Lx.node_of_viewE hv
    have h1 : n < L := hwf.kids_lt hn n (by simp [Node.kids])
    have h2 : L < st.top := by
      unfold Store.node? at hn
      cases he : st.nodes[L]? with
      | none => rw [he] at hn; cases hn
      | some ent => exact hwf.lt_top he
    rw [restrict_declOf, ite_eq_left (decide_eq_true (Nat.lt_trans h1 h2))]
    exact hi) fun _ h => h

end ConLecheX86.Hand.Kept.LrTab
