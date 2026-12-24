import ConLecheX86.Hand.Kept.FlushKeep
import ConLecheX86.Hand.Kept.ExtN
import ConLecheX86.Hand.Lx.Contracts
import ConLecheX86.Hand.Lx.PoolImage
import ConLecheX86.Hand.Lx.Sim
import ConLecheX86.Hand.Lx.Na
import ConLecheX86.M3k.Model
import ConLecheX86.M4a.Env
import ConLecheX86.Prove.F0.LayoutSpec

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.F2.Prove.Kept.MemoTable (FlushKeep)
open ConLecheX86.Hand.Lx

namespace ConLecheX86.Hand.Kept.FrLx

/-- The tenant's window: the second window of the free range: 288 MiB to 320 MiB, as a word offset from `S` and a word count. -/
def WIN_BASE : Nat := 301989888
def WIN_WORDS : Nat := 2 ^ 22

theorem win_words : WIN_WORDS = lxWordsN := rfl

/-- LX's base: the window's first byte. -/
abbrev lxBase (S : BitVec 64) : BitVec 64 := ConLecheX86.Prove.F0.Layout.at' S WIN_BASE

/-- The cells besides the window that the entry gives this tenant: LX's base word. -/
def entryExtra (S : BitVec 64) : SepProp := (S + oLxBase) ↦₆₄ lxBase S

/-- The tenant's image: LX's words, and the base they mean at. -/
structure Img where
  lxws : List (BitVec 64)
  lxb : BitVec 64
  deriving Inhabited

/-- The image's base is LX's base at the state block `S`, or its words are all 0. -/
def Tie (S : BitVec 64) (f : Img) : Prop := f.lxws = List.replicate f.lxws.length 0#64 ∨ f.lxb = lxBase S

/-- The tenant's cells: LX's base word and LX's words, and the image's `Tie`. -/
def cells (S : BitVec 64) (f : Img) : SepProp := ⌜Tie S f⌝ ∗ LxCells S (lxBase S) f.lxws

theorem cells_def (S : BitVec 64) (f : Img) : cells S f = ⌜Tie S f⌝ ∗ LxCells S (lxBase S) f.lxws := rfl

theorem Tie.base (S : BitVec 64) (ws : List (BitVec 64)) : Tie S ⟨ws, lxBase S⟩ := Or.inr rfl

theorem cells_noro (S : BitVec 64) (f : Img) : (cells S f).NoRO :=
  NoRO.sepConj (NoRO.pure _) (NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.pointsToWords64 _ _))

/-- A knot call keeps the place (the base is a function of `S`). -/
def Same (_a _b : Img) : Prop := True

/-- **The installed constants' level names**, by the handle of the constant's name. -/
def nmOf (E : EnvT) (st : Store) : Handle → Option (List Handle) := fun nm =>
  if (st.node? nm).isSome then (EnvT.findH st E nm).map fun c => c.cv.lps else none

/-- **The tenant's clause**: `2^22` words; `LxOK` at the image's base at every well-formed store that keeps
every entry of the state's store; the places of the installed constants' level names (`NaOK`). -/
def OK (fe : EnvV) (σ : RState) (f : Img) : Prop :=
  f.lxws.length = lxWordsN ∧ (∀ st : Store, st.WF2 → ExtN σ.store st → LxOK st f.lxb f.lxws) ∧ NaOK (nmOf fe.base σ.store) f.lxb f.lxws

/-- The flush's zero side: every word of LX 0. -/
def zero (f : Img) : Img := { f with lxws := List.replicate f.lxws.length 0#64 }

/-- The entry's image: every word of LX 0. -/
def entry : Img := ⟨List.replicate lxWordsN 0#64, 0#64⟩

/-! ## The laws -/

/-- **The entry's zero window and LX's base word are the entry image's cells**, the rest to `anyHeap`. -/
theorem cells_entry (S : BitVec 64) :
    (ConLecheX86.Prove.F0.Layout.at' S WIN_BASE ↦₆₄* List.replicate WIN_WORDS (0 : BitVec 64)) ∗ entryExtra S ⊢ cells S FrLx.entry ∗ anyHeap := by
  have ht : Tie S FrLx.entry := Or.inl (by simp only [FrLx.entry, List.length_replicate])
  have he : cells S FrLx.entry =
      ((ConLecheX86.Prove.F0.Layout.at' S WIN_BASE ↦₆₄* List.replicate WIN_WORDS (0 : BitVec 64)) ∗ entryExtra S) := by
    rw [cells_def, pure_sepConj_of_true ht]
    show ((S + oLxBase) ↦₆₄ lxBase S) ∗ (lxBase S ↦₆₄* List.replicate lxWordsN 0#64) = _
    exact sepConj_comm _ _
  rw [he]
  exact entails_trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right (entails_anyHeap _))

/-- A store with the same declaration words, the nodes kept. -/
theorem nmOf_ext {E : EnvT} {st st' : Store} (hx : ExtN st st') (hd : ∀ n, (st.node? n).isSome → st'.declOf n = st.declOf n) (nm : Handle) (L : List Handle)
    (h : nmOf E st nm = some L) : nmOf E st' nm = some L := by
  unfold nmOf at h ⊢
  by_cases hn : (st.node? nm).isSome = true
  · rw [ite_eq_left hn] at h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hn
    have hv' : st'.node? nm = some v := by
      simp only [Store.node?, Option.map_eq_some_iff] at hv ⊢
      obtain ⟨ent, he, rfl⟩ := hv; exact ⟨ent, hx nm ent he, rfl⟩
    rw [ite_eq_left (by rw [hv']; rfl)]
    unfold EnvT.findH at h ⊢
    rw [hd nm hn]; exact h
  · rw [ite_eq_right hn] at h; cases h

/-- A constant installed under a new name: the others' level names stay. -/
theorem nmOf_install {E : EnvT} {st : Store} {c : CInfoH} (hn : st.declOf c.cv.name = 0) (nm : Handle) (L : List Handle) (h : nmOf E st nm = some L) :
    nmOf (EnvT.pushConst st E c).2 (EnvT.pushConst st E c).1 nm = some L := by
  unfold nmOf at h ⊢
  by_cases hs : (st.node? nm).isSome = true
  · rw [ite_eq_left hs] at h
    rw [ite_eq_left (show ((EnvT.pushConst st E c).1.node? nm).isSome = true from hs)]
    unfold EnvT.findH at h ⊢
    cases hd : st.declOf nm with
    | zero => rw [hd] at h; cases h
    | succ i =>
      rw [hd] at h
      have hne : nm ≠ c.cv.name := fun e => by rw [e, hn] at hd; cases hd
      have hd' : (EnvT.pushConst st E c).1.declOf nm = i + 1 := by
        rw [← hd]
        show (st.decl.insert c.cv.name (E.consts.size + 1)).getD nm 0 = st.decl.getD nm 0
        rw [Std.HashMap.getD_insert, ite_eq_right (by simpa using fun e => hne e.symm)]
      rw [hd']
      dsimp only at h ⊢
      cases hc : E.consts[i]? with
      | none => rw [hc] at h; cases h
      | some c0 =>
        rw [hc] at h
        have hi : i < E.consts.size := (Array.getElem?_eq_some_iff.mp hc).1
        rw [show (EnvT.pushConst st E c).2.consts = E.consts.push c from rfl, Array.getElem?_push_lt hi, ← Array.getElem?_eq_getElem hi, hc]; exact h
  · rw [ite_eq_right hs] at h; cases h

theorem Same.refl (f : Img) : Same f f := trivial

theorem Same.trans {a b c : Img} (_h1 : Same a b) (_h2 : Same b c) : Same a c := trivial

theorem Same.zero (f : Img) : Same f (FrLx.zero f) := trivial

theorem OK.ext {fe : EnvV} {σ : RState} {st' : Store} {f : Img} (h : OK fe σ f) (_hwf : σ.store.WF)
    (hx : Ext σ.store st') (hd : st'.decl = σ.store.decl) : OK fe { σ with store := st' } f :=
  ⟨h.1, fun st hw hn => h.2.1 st hw (ExtN.trans_left hx hn), h.2.2.mono (nmOf_ext hx.nodes fun n _ => congrArg (fun d => d.getD n 0) hd)⟩

/-- An install of one constant (its name not declared before) keeps the clause. -/
theorem OK.install {fe : EnvV} {σ : RState} {f : Img} {c : CInfoH} (h : OK fe σ f)
    (hn0 : σ.store.declOf c.cv.name = 0) :
    OK { fe with base := (EnvT.pushConst σ.store fe.base c).2 }
      { σ with store := (EnvT.pushConst σ.store fe.base c).1 } f :=
  ⟨h.1, fun st hw hn => h.2.1 st hw hn, h.2.2.mono (nmOf_install hn0)⟩

/-- A change of the overlay (the table unchanged) keeps the clause. -/
theorem OK.view {fe fe' : EnvV} {σ : RState} {f : Img} (hb : fe'.base = fe.base) (h : OK fe σ f) :
    OK fe' σ f := ⟨h.1, h.2.1, by rw [hb]; exact h.2.2⟩

/-- An append of projection tables to the base keeps the clause. -/
theorem OK.tables {fe : EnvV} {σ : RState} {f : Img} (Q : List ProjTableH) (h : OK fe σ f) :
    OK { fe with base := { fe.base with tables := fe.base.tables ++ Q.toArray } } σ f := h

/-- A bump of the local generation keeps the clause. -/
theorem OK.bumpLgen {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) :
    OK fe { σ with lgen := σ.lgen + 1 } f := h

theorem OK.retop {fe : EnvV} {σ : RState} {f : Img} (t c : Nat) (hwf : σ.store.WF) (h : OK fe σ f) :
    OK fe { σ with store := σ.store.restrict (fun g => decide (g < σ.store.top)) t c } f :=
  ⟨h.1, fun st hw hn => h.2.1 st hw (ExtN.trans (extN_retop hwf t c) hn), h.2.2.mono (nmOf_ext (extN_retop hwf t c) fun n hs => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    simp only [Store.node?, Option.map_eq_some_iff] at hv
    obtain ⟨ent, he, -⟩ := hv
    have h1 := hwf.span n ent he
    have h2 := ent.node.words_pos
    rw [ConLecheX86.Link.restrict_declOf]
    exact ite_eq_left (decide_eq_true (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h2) h1.2)))⟩

theorem OK.flush {fe fe' : EnvV} {σ σ' : RState} {f : Img} {P Z : Nat} (h : OK fe σ f)
    (_hk : FlushKeep σ.store σ'.store P Z) : OK fe' σ' (FrLx.zero f) :=
  ⟨by simp only [FrLx.zero, List.length_replicate, h.1], fun st _ _ => by
    simp only [FrLx.zero, h.1]; exact lxOK_zero st _, by simp only [FrLx.zero, h.1]; exact naOK_zero _ _⟩

theorem OK.entry (fe : EnvV) (σ : RState) : OK fe σ FrLx.entry :=
  ⟨List.length_replicate, fun st _ _ => lxOK_zero st _, naOK_zero _ _⟩

/-- A step to a store that keeps every entry and the declaration words keeps the clause. -/
theorem OK.extN {fe fe' : EnvV} {σ σ' : RState} {f : Img} (h : OK fe σ f) (hb : fe'.base = fe.base) (hx : ExtN σ.store σ'.store)
    (hd : ∀ n, (σ.store.node? n).isSome → σ'.store.declOf n = σ.store.declOf n) : OK fe' σ' f :=
  ⟨h.1, fun st hw hn => h.2.1 st hw (ExtN.trans hx hn), by rw [hb]; exact h.2.2.mono (nmOf_ext hx hd)⟩

/-- The clause says nothing of what is open now. -/
theorem OK.withCtx {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) (G : List Handle) :
    OK fe { σ with store := σ.store.withCtx G } f := h.extN rfl (fun _ _ he => he) fun _ _ => rfl

/-! ## At a call of `inst_lparams_x` -/

/-- **Into a call**: the clause and the cells' `Tie` at a well-formed store give `LxOK` there, at LX's base. -/
theorem OK.lx {fe : EnvV} {σ : RState} {f : Img} {S : BitVec 64} (h : OK fe σ f) (ht : Tie S f)
    (hwf : σ.store.WF2) : LxOK σ.store (lxBase S) f.lxws := by
  rcases ht with hz | hb
  · rw [hz, h.1]
    exact lxOK_zero _ _
  · rw [← hb]
    exact h.2.1 σ.store hwf (ExtN.refl _)

/-- The places of the level names there. -/
theorem OK.na {fe : EnvV} {σ : RState} {f : Img} {S : BitVec 64} (h : OK fe σ f) (ht : Tie S f) : NaOK (nmOf fe.base σ.store) (lxBase S) f.lxws := by
  rcases ht with hz | hb
  · rw [hz, h.1]; exact naOK_zero _ _
  · rw [← hb]; exact h.2.2

/-- **Out of a call**: `LxOK` and `NaOK` at a well-formed store give the clause for the image of the words left. -/
theorem OK.of_lx {fe : EnvV} {σ : RState} {lxb : BitVec 64} {ws : List (BitVec 64)}
    (h : LxOK σ.store lxb ws) (hwf : σ.store.WF2) (hna : NaOK (nmOf fe.base σ.store) lxb ws) : OK fe σ ⟨ws, lxb⟩ :=
  ⟨h.1, fun _st hw hn => LxOK.growN h hwf hw hn, hna⟩

variable [XHost]

/-- LX's access facts at the state block `S`, and the window does not wrap. -/
def Acc (S : BitVec 64) (_f : Img) : Prop := LxAcc S (lxBase S) ∧ S.toNat + WIN_BASE + 8 * WIN_WORDS ≤ 2 ^ 64

theorem Acc.same {S : BitVec 64} {a b : Img} (_hs : Same a b) (h : Acc S a) : Acc S b := h

/-- The entry's access facts, from the work region's: the window lies in `[S, S + WIN_BASE + 8 * WIN_WORDS)`,
which does not wrap. -/
theorem Acc.entry {S : BitVec 64} (hw : WrOK S (WIN_BASE + 8 * WIN_WORDS))
    (hb : S.toNat + WIN_BASE + 8 * WIN_WORDS ≤ 2 ^ 64) : Acc S FrLx.entry :=
  ⟨⟨WrOK.sub hw WIN_BASE (8 * lxWordsN) (Nat.le_refl _), RdOK.of_wr (WrOK.sub hw 3632 8 (by decide)), rfl⟩, hb⟩

end ConLecheX86.Hand.Kept.FrLx
