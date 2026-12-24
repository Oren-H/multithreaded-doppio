import ConLecheX86.M1.LinkBase
import ConLecheX86.M1.LinkInternAux
import ConLecheX86.M1.LinkRestrict
import ConLecheX86.M3k.ContextRen
import ConLecheX86.Prove.F5.Wscoped2C
import ConLecheX86.Prove.Lvl.LvlC

open Kraken.X64

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Prove.F5 (Wscoped.viewE_of_dE Wscoped.kids_app Wscoped.kids_lam Wscoped.kids_pi Wscoped.kids_let Wscoped.kids_fvar Wscoped.kids_proj
  Wscoped.opt2_isSome Wscoped.ws_nofv Wscoped.ws_app Wscoped.ws_lam Wscoped.ws_pi Wscoped.ws_let Wscoped.ws_fvar Wscoped.ws_proj)
open ConLecheX86.Prove.Lvl.LvlC (lo32 hi32)

namespace ConLecheX86.Hand.WscTab

/-! ## The walk reads the nodes alone -/

/-- **The walk's answer at a term is the same in every store that has the nodes of `st`.** -/
theorem wscopedBW_nodes {st st' : Store} (hx : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → st'.nodes[h]? = some ent) :
    ∀ h : Handle, (st.decodeE h).isSome → ∀ d, wscopedBW st' d h = wscopedBW st d h := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro hd d
    obtain ⟨ent, he⟩ := Option.isSome_iff_exists.mp (isSome_nodes_of_decodeE hd)
    have hn : st'.nodes[h]? = st.nodes[h]? := by rw [hx h ent he, he]
    have hfe : st'.hasFV h = st.hasFV h := by simp only [Store.hasFV, Store.hdrD, Store.hdr?, hn]
    obtain ⟨v, hv⟩ := Wscoped.viewE_of_dE hd
    have hv' : st'.viewE? h = some v := by
      rw [← hv]; simp only [Store.viewE?, Store.node?, hn]
    cases hfv : st.hasFV h
    · rw [Wscoped.ws_nofv hfv, Wscoped.ws_nofv (hfe.trans hfv)]
    · have hfv' := hfe.trans hfv
      cases v with
      | app f a =>
        obtain ⟨h1, h2, d1, d2⟩ := Wscoped.kids_app hd hv
        rw [Wscoped.ws_app hfv hv h1 h2, Wscoped.ws_app hfv' hv' h1 h2, ih f h1 d1, ih a h2 d2]
      | lam ty b =>
        obtain ⟨h1, h2, d1, d2⟩ := Wscoped.kids_lam hd hv
        rw [Wscoped.ws_lam hfv hv h1 h2, Wscoped.ws_lam hfv' hv' h1 h2, ih ty h1 d1, ih b h2 d2]
      | forallE ty b =>
        obtain ⟨h1, h2, d1, d2⟩ := Wscoped.kids_pi hd hv
        rw [Wscoped.ws_pi hfv hv h1 h2, Wscoped.ws_pi hfv' hv' h1 h2, ih ty h1 d1, ih b h2 d2]
      | letE ty v b =>
        obtain ⟨h1, h2, h3, d1, d2, d3⟩ := Wscoped.kids_let hd hv
        rw [Wscoped.ws_let hfv hv h1 h2 h3, Wscoped.ws_let hfv' hv' h1 h2 h3, ih ty h1 d1, ih v h2 d2, ih b h3 d3]
      | fvar i ty =>
        obtain ⟨h1, d1⟩ := Wscoped.kids_fvar hd hv
        rw [Wscoped.ws_fvar hfv hv h1, Wscoped.ws_fvar hfv' hv' h1, ih ty h1 d1]
      | proj sn i e =>
        obtain ⟨-, h1, d1⟩ := Wscoped.kids_proj hd hv
        rw [Wscoped.ws_proj hfv hv h1, Wscoped.ws_proj hfv' hv' h1, ih e h1 d1]
      | bvar _ => rw [wscopedBW, wscopedBW, hfv, hfv', hv, hv']
      | sort _ => rw [wscopedBW, wscopedBW, hfv, hfv', hv, hv']
      | const _ _ => rw [wscopedBW, wscopedBW, hfv, hfv', hv, hv']
      | natLit _ => rw [wscopedBW, wscopedBW, hfv, hfv', hv, hv']
      | strLit _ => rw [wscopedBW, wscopedBW, hfv, hfv', hv, hv']

/-- **A term's handle is one whatever stands open.** -/
theorem decodeE_isSome_withCtx {st : Store} (G : List Handle) : ∀ h : Handle, (st.decodeE h).isSome → ((st.withCtx G).decodeE h).isSome := by
  have two : ∀ {α β γ : Type} {f : α → β → γ} {a : Option α} {b : Option β}, a.isSome → b.isSome → (opt2 f a b).isSome := by
    intro α β γ f a b h1 h2; cases a <;> cases b <;> simp_all [opt2]
  have three : ∀ {α β γ δ : Type} {f : α → β → γ → δ} {a : Option α} {b : Option β} {c : Option γ}, a.isSome → b.isSome → c.isSome → (opt3 f a b c).isSome := by
    intro α β γ δ f a b c h1 h2 h3; cases a <;> cases b <;> cases c <;> simp_all [opt3]
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro hd
    obtain ⟨v, hv⟩ := Wscoped.viewE_of_dE hd
    have hv' : (st.withCtx G).viewE? h = some v := hv
    cases v with
    | app f a =>
      obtain ⟨h1, h2, d1, d2⟩ := Wscoped.kids_app hd hv
      rw [decodeE.eq_def, hv']; simp only [dite_eq_left h1, dite_eq_left h2]
      exact two (ih f h1 d1) (ih a h2 d2)
    | lam ty b =>
      obtain ⟨h1, h2, d1, d2⟩ := Wscoped.kids_lam hd hv
      rw [decodeE.eq_def, hv']; simp only [dite_eq_left h1, dite_eq_left h2]
      exact two (ih ty h1 d1) (ih b h2 d2)
    | forallE ty b =>
      obtain ⟨h1, h2, d1, d2⟩ := Wscoped.kids_pi hd hv
      rw [decodeE.eq_def, hv']; simp only [dite_eq_left h1, dite_eq_left h2]
      exact two (ih ty h1 d1) (ih b h2 d2)
    | letE ty v b =>
      obtain ⟨h1, h2, h3, d1, d2, d3⟩ := Wscoped.kids_let hd hv
      rw [decodeE.eq_def, hv']; simp only [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3]
      exact three (ih ty h1 d1) (ih v h2 d2) (ih b h3 d3)
    | fvar i ty =>
      obtain ⟨h1, d1⟩ := Wscoped.kids_fvar hd hv
      rw [decodeE.eq_def, hv']; simp only [dite_eq_left h1, Option.isSome_map]
      exact ih ty h1 d1
    | proj sn i e =>
      obtain ⟨-, h1, d1⟩ := Wscoped.kids_proj hd hv
      rw [decodeE.eq_def, hv] at hd
      rw [decodeE.eq_def, hv']; simp only [dite_eq_left h1] at hd ⊢
      rw [decodeN_withCtx]
      exact two (Wscoped.opt2_isSome hd).1 (ih e h1 d1)
    | bvar _ => rw [decodeE.eq_def, hv']; rfl
    | natLit _ => rw [decodeE.eq_def, hv']; rfl
    | sort u => rw [decodeE.eq_def, hv] at hd; rw [decodeE.eq_def, hv']; simp only [decodeL_withCtx] at hd ⊢; exact hd
    | const n us => rw [decodeE.eq_def, hv] at hd; rw [decodeE.eq_def, hv']; simp only [decodeN_withCtx, decodeLs_withCtx] at hd ⊢; exact hd
    | strLit x =>
      rw [decodeE.eq_def, hv] at hd; rw [decodeE.eq_def, hv']
      exact hd

/-- `wscopedBW` agrees on an extension of the store, at a handle that decodes. -/
theorem wscopedBW_ext {st st' : Store} (hx : st.Ext st') {d : Nat} {h : Handle} (hd : (st.decodeE h).isSome) :
    wscopedBW st' d h = wscopedBW st d h := wscopedBW_nodes hx.nodes h hd d

/-! ## The table -/

/-- **What a word of the table promises**: a nonzero low half `e` is a term's handle at which the walk answers `true` from the high half on. -/
def WscOK (st : Store) (ws : List (BitVec 64)) : Prop :=
  ∀ w ∈ ws, lo32 w ≠ 0 → (st.decodeE (lo32 w)).isSome ∧ wscopedBW st (hi32 w) (lo32 w) = some true

theorem WscOK.zero (st : Store) (n : Nat) : WscOK st (List.replicate n 0#64) := by
  intro w hw h0
  rw [List.eq_of_mem_replicate hw] at h0
  exact absurd rfl h0

/-- **What stands open says nothing of the table.** -/
theorem WscOK.withCtx {st : Store} {ws : List (BitVec 64)} (h : WscOK st ws) (G : List Handle) : WscOK (st.withCtx G) ws := fun w hw h0 =>
  have hd := (h w hw h0).1
  ⟨decodeE_isSome_withCtx G _ hd, (wscopedBW_nodes (st := st) (st' := st.withCtx G) (fun _ _ he => he) _ hd _).trans (h w hw h0).2⟩

/-- A store extension keeps every word true. -/
theorem WscOK.ext {st st' : Store} (hx : st.Ext st') {ws : List (BitVec 64)} (h : WscOK st ws) : WscOK st' ws := by
  intro w hw h0
  obtain ⟨hd, hb⟩ := h w hw h0
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  exact ⟨by rw [decodeE_ext hx hE]; rfl, by rw [wscopedBW_ext hx hd]; exact hb⟩

/-- The word at index `i` (`getD`), when its low half is nonzero, is a word of the table. -/
theorem WscOK.getD {st : Store} {ws : List (BitVec 64)} (h : WscOK st ws) (i : Nat)
    (h0 : lo32 (ws.getD i 0#64) ≠ 0) :
    (st.decodeE (lo32 (ws.getD i 0#64))).isSome ∧ wscopedBW st (hi32 (ws.getD i 0#64)) (lo32 (ws.getD i 0#64)) = some true := by
  rw [List.getD_eq_getElem?_getD] at h0 ⊢
  cases hx : ws[i]? with
  | none => rw [hx] at h0; exact absurd rfl h0
  | some w => rw [hx] at h0; exact h w (List.mem_of_getElem? hx) h0

/-- **A hit**: a word with low half `e` and a cursor at most `c` answers `true` at `c`. -/
theorem WscOK.hit {st : Store} {w : BitVec 64} {e c : Nat}
    (hw : (st.decodeE (lo32 w)).isSome ∧ wscopedBW st (hi32 w) (lo32 w) = some true) (he : lo32 w = e)
    (hc : hi32 w ≤ c) : wscopedBW st c e = some true := by
  subst he
  exact ConLecheX86.Prove.F5.Wscoped2.ws_mono _ hc hw.2

/-- **A write**: a word whose low half `e` is a term's handle and whose high half `c` has the walk's answer `true` keeps the
table true. -/
theorem WscOK.set {st : Store} {ws : List (BitVec 64)} (h : WscOK st ws) (i : Nat) {w : BitVec 64}
    (hd : (st.decodeE (lo32 w)).isSome) (hb : wscopedBW st (hi32 w) (lo32 w) = some true) :
    WscOK st (ws.set i w) := by
  intro x hx h0
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact h x hx h0
  · exact ⟨hd, hb⟩

/-- **A store cut behind its top keeps every word true.** -/
theorem WscOK.restrict {st : Store} (hwf : st.WF) (t c : Nat) {ws : List (BitVec 64)} (h : WscOK st ws) :
    WscOK (st.restrict (fun g => decide (g < st.top)) t c) ws := by
  have hx : ∀ (g : Handle) (ent : Entry), st.nodes[g]? = some ent → (st.restrict (fun g => decide (g < st.top)) t c).nodes[g]? = some ent := by
    intro g ent he
    rw [restrict_nodes, ite_eq_left (by simp only [decide_eq_true_eq]; exact hwf.lt_top he), he]
  intro w hw h0
  obtain ⟨hd, hb⟩ := h w hw h0
  obtain ⟨ent, he⟩ := Option.isSome_iff_exists.mp (isSome_nodes_of_decodeE hd)
  refine ⟨?_, by rw [wscopedBW_nodes hx _ hd]; exact hb⟩
  rw [restrict_decodeE hwf (childClosed_lt hwf _) (by simp only [decide_eq_true_eq]; exact hwf.lt_top he)]
  exact hd

end ConLecheX86.Hand.WscTab
