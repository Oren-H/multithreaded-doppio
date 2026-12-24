import ConLecheX86.Prove.F11.ExtKeep.Base
import ConLecheX86.M1.LinkHdr
import ConLecheX86.M1.LinkInternAux

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Prove.F11.ExtKeep (ExtTop StOK ExtB)

namespace ConLecheX86.F2.Prove.F11.ExtKeep

/-! ## What stands below the old top reads alike -/

theorem node_back {s s' : Store} (h : ExtB s s') {g : Handle} (hg : g < s.top) : s.node? g = s'.node? g := by
  unfold Store.node?; rw [h.below g hg]

theorem hdrD_back {s s' : Store} (h : ExtB s s') {g : Handle} (hg : g < s.top) : s.hdrD g = s'.hdrD g := by
  unfold Store.hdrD Store.hdr?; rw [h.below g hg]

theorem viewE_back {s s' : Store} (hx : ExtB s s') {h : Handle} (hh : h < s.top) {v : NodeE} (hv : s'.viewE? h = some v) : s.viewE? h = some v := by
  unfold Store.viewE? at hv ⊢; rw [node_back hx hh]; exact hv

theorem viewL_back {s s' : Store} (hx : ExtB s s') {h : Handle} (hh : h < s.top) {v : NodeL} (hv : s'.viewL? h = some v) : s.viewL? h = some v := by
  unfold Store.viewL? at hv ⊢; rw [node_back hx hh]; exact hv

theorem viewLs_back {s s' : Store} (hx : ExtB s s') {h : Handle} (hh : h < s.top) {v : List Handle} (hv : s'.viewLs? h = some v) : s.viewLs? h = some v := by
  unfold Store.viewLs? at hv ⊢; rw [node_back hx hh]; exact hv

theorem viewN_back {s s' : Store} (hx : ExtB s s') {h : Handle} (hh : h < s.top) {v : NodeN} (hv : s'.viewN? h = some v) : s.viewN? h = some v := by
  unfold Store.viewN? at hv ⊢; rw [node_back hx hh]; exact hv

theorem viewS_back {s s' : Store} (hx : ExtB s s') {h : Handle} (hh : h < s.top) {v : String} (hv : s'.viewS? h = some v) : s.viewS? h = some v := by
  unfold Store.viewS? at hv ⊢; rw [node_back hx hh]; exact hv

theorem viewB_back {s s' : Store} (hx : ExtB s s') {h : Handle} (hh : h < s.top) {v : ByteArray} (hv : s'.viewB? h = some v) : s.viewB? h = some v := by
  unfold Store.viewB? at hv ⊢; rw [node_back hx hh]; exact hv

theorem decodeS_back {s s' : Store} (hx : ExtB s s') {h : Handle} (hh : h < s.top) {x : String}
    (hd : s'.decodeS h = some x) : s.decodeS h = some x := viewS_back hx hh hd

theorem decodeB_back {s s' : Store} (hx : ExtB s s') {h : Handle} (hh : h < s.top) {b : ByteArray}
    (hd : s'.decodeB h = some b) : s.decodeB h = some b := viewB_back hx hh hd

theorem decodeN_back {s s' : Store} (hx : ExtB s s') {h : Handle} (hh : h < s.top) {n : Name}
    (hd : s'.decodeN h = some n) : s.decodeN h = some n := by
  induction n generalizing h with
  | anonymous => exact (decodeN_intro (v := .anonymous) (viewN_back hx hh (decodeN_inv hd)))
  | str p x ih =>
    obtain ⟨ph, xh, hv, h1, h2, hp, hs⟩ := decodeN_inv hd
    exact decodeN_intro (viewN_back hx hh hv) h1 h2 (ih (Nat.lt_trans h1 hh) hp) (decodeS_back hx (Nat.lt_trans h2 hh) hs)
  | num p k ih =>
    obtain ⟨ph, hv, h1, hp⟩ := decodeN_inv hd
    exact decodeN_intro (viewN_back hx hh hv) h1 (ih (Nat.lt_trans h1 hh) hp)

theorem decodeL_back {s s' : Store} (hx : ExtB s s') {h : Handle} (hh : h < s.top) {u : Level}
    (hd : s'.decodeL h = some u) : s.decodeL h = some u := by
  induction u generalizing h with
  | zero => exact (decodeL_intro (v := .zero) (viewL_back hx hh (decodeL_inv hd)))
  | succ u ih =>
    obtain ⟨a, hv, h1, ha⟩ := decodeL_inv hd
    exact decodeL_intro (viewL_back hx hh hv) h1 (ih (Nat.lt_trans h1 hh) ha)
  | max u w ihu ihw =>
    obtain ⟨a, b, hv, h1, h2, ha, hb⟩ := decodeL_inv hd
    exact decodeL_intro (viewL_back hx hh hv) h1 h2 (ihu (Nat.lt_trans h1 hh) ha) (ihw (Nat.lt_trans h2 hh) hb)
  | imax u w ihu ihw =>
    obtain ⟨a, b, hv, h1, h2, ha, hb⟩ := decodeL_inv hd
    exact decodeL_intro (viewL_back hx hh hv) h1 h2 (ihu (Nat.lt_trans h1 hh) ha) (ihw (Nat.lt_trans h2 hh) hb)
  | param n =>
    obtain ⟨nh, hv, h1, hn⟩ := decodeL_inv hd
    exact decodeL_intro (viewL_back hx hh hv) h1 (decodeN_back hx (Nat.lt_trans h1 hh) hn)

theorem decodeLList_back {s s' : Store} (hx : ExtB s s') :
    ∀ {hs : List Handle} {us : List Level}, (∀ u ∈ hs, u < s.top) → s'.decodeLList hs = some us →
      s.decodeLList hs = some us
  | [], _, _, hd => hd
  | u :: hs, us, hh, hd => by
    unfold decodeLList at hd ⊢
    obtain ⟨a, b, ha, hb, rfl⟩ := opt2_eq_some.1 hd
    exact opt2_eq_some.2 ⟨a, b, decodeL_back hx (hh u (List.mem_cons_self ..)) ha, decodeLList_back hx (fun v hv => hh v (List.mem_cons_of_mem _ hv)) hb, rfl⟩

theorem decodeLs_back {s s' : Store} (hx : ExtB s s') {h : Handle} (hh : h < s.top) {us : List Level}
    (hd : s'.decodeLs h = some us) : s.decodeLs h = some us := by
  obtain ⟨hs, hv, hlt, hl⟩ := decodeLs_inv hd
  exact decodeLs_intro (viewLs_back hx hh hv) hlt (decodeLList_back hx (fun u hu => Nat.lt_trans (hlt u hu) hh) hl)

theorem decodeE_back {s s' : Store} (hx : ExtB s s') {h : Handle} (hh : h < s.top) {e : Expr}
    (hd : s'.decodeE h = some e) : s.decodeE h = some e := by
  induction e generalizing h with
  | bvar i => exact decodeE_intro (v := .bvar i) (viewE_back hx hh (decodeE_bvar_inv hd))
  | fvar idx ty ih =>
    obtain ⟨_, t, hi, hv, h1, ht⟩ := decodeE_fvar_inv hd
    rw [hx.toExt.ctx] at hi
    rw [hi]
    exact decodeE_intro (viewE_back hx hh hv) h1 (ih (Nat.lt_trans h1 hh) ht)
  | sort u =>
    obtain ⟨uh, hv, h1, hu⟩ := decodeE_sort_inv hd
    exact decodeE_intro (viewE_back hx hh hv) h1 (decodeL_back hx (Nat.lt_trans h1 hh) hu)
  | const n us =>
    obtain ⟨nh, ush, hv, h1, h2, hn, hu⟩ := decodeE_const_inv hd
    exact decodeE_intro (viewE_back hx hh hv) h1 h2 (decodeN_back hx (Nat.lt_trans h1 hh) hn) (decodeLs_back hx (Nat.lt_trans h2 hh) hu)
  | app f a ihf iha =>
    obtain ⟨fh, ah, hv, h1, h2, hf, ha⟩ := decodeE_app_inv hd
    exact decodeE_intro (viewE_back hx hh hv) h1 h2 (ihf (Nat.lt_trans h1 hh) hf) (iha (Nat.lt_trans h2 hh) ha)
  | lam t b iht ihb =>
    obtain ⟨th, bh, hv, h1, h2, ht, hb⟩ := decodeE_lam_inv hd
    exact decodeE_intro (viewE_back hx hh hv) h1 h2 (iht (Nat.lt_trans h1 hh) ht) (ihb (Nat.lt_trans h2 hh) hb)
  | forallE t b iht ihb =>
    obtain ⟨th, bh, hv, h1, h2, ht, hb⟩ := decodeE_forallE_inv hd
    exact decodeE_intro (viewE_back hx hh hv) h1 h2 (iht (Nat.lt_trans h1 hh) ht) (ihb (Nat.lt_trans h2 hh) hb)
  | letE t w b iht ihw ihb =>
    obtain ⟨th, wh, bh, hv, h1, h2, h3, ht, hw, hb⟩ := decodeE_letE_inv hd
    exact decodeE_intro (viewE_back hx hh hv) h1 h2 h3 (iht (Nat.lt_trans h1 hh) ht) (ihw (Nat.lt_trans h2 hh) hw) (ihb (Nat.lt_trans h3 hh) hb)
  | lit l =>
    cases l with
    | natVal n => exact decodeE_intro (v := .natLit n) (viewE_back hx hh (decodeE_natLit_inv hd))
    | strVal s =>
      obtain ⟨sh, hv, h1, hs⟩ := decodeE_strLit_inv hd
      exact (decodeE_intro (viewE_back hx hh hv)).1 (decodeE_strLit_lt hd hv) h1 (decodeS_back hx (Nat.lt_trans h1 hh) hs)
    | byteArrayVal b =>
      obtain ⟨w, hv, hm, h1, hb⟩ := decodeE_byteLit_inv hd
      exact (decodeE_intro (viewE_back hx hh hv)).2 hm h1 (decodeB_back hx (Nat.lt_trans h1 hh) hb)
  | proj n i e ih =>
    obtain ⟨nh, eh, hv, h1, h2, hn, he⟩ := decodeE_proj_inv hd
    exact decodeE_intro (viewE_back hx hh hv) h1 h2 (decodeN_back hx (Nat.lt_trans h1 hh) hn) (ih (Nat.lt_trans h2 hh) he)

theorem decodes_back {s s' : Store} (hx : ExtB s s') {h : Handle} (hh : h < s.top) {v : Node} (hd : s'.Decodes h v) : s.Decodes h v := by
  cases v with
  | e _ => obtain ⟨x, h1⟩ := Option.isSome_iff_exists.1 (show (s'.decodeE h).isSome from hd); show (s.decodeE h).isSome; rw [decodeE_back hx hh h1]; rfl
  | l _ => obtain ⟨x, h1⟩ := Option.isSome_iff_exists.1 (show (s'.decodeL h).isSome from hd); show (s.decodeL h).isSome; rw [decodeL_back hx hh h1]; rfl
  | ls _ => obtain ⟨x, h1⟩ := Option.isSome_iff_exists.1 (show (s'.decodeLs h).isSome from hd); show (s.decodeLs h).isSome; rw [decodeLs_back hx hh h1]; rfl
  | n _ => obtain ⟨x, h1⟩ := Option.isSome_iff_exists.1 (show (s'.decodeN h).isSome from hd); show (s.decodeN h).isSome; rw [decodeN_back hx hh h1]; rfl
  | s _ => trivial
  | bs _ => trivial

/-- **A store between a well formed one and a well formed one, on a run that only adds above the top, is well formed.** -/
theorem wf_back {s₀ s s' : Store} (h0 : s₀.WF) (h1 : ExtTop s₀ s) (h2 : ExtTop s s') (h' : s'.WF) : s.WF := by
  obtain ⟨hs, x1⟩ := h1 (StOK.of_WF h0)
  obtain ⟨-, x2⟩ := h2 hs
  obtain ⟨hT, hI, hF⟩ := hs
  exact
    { top_pos := Nat.le_trans h0.top_pos x1.top
      top_le := Nat.le_trans x2.top (by have h4 := h'.top_le; rw [x2.cap] at h4; exact h4)
      cap_le := by have h4 := h'.cap_le; rw [x2.cap] at h4; exact h4
      span := fun h ent he => ⟨(h'.span h ent (x2.nodes h ent he)).1, hF.span h ent he⟩
      apart := fun a e b f ha hb hab => h'.apart a e b f (x2.nodes a e ha) (x2.nodes b f hb) hab
      decodes := fun h ent he => decodes_back x2 (hT h ent he) (h'.decodes h ent (x2.nodes h ent he))
      fits := fun h ent he => h'.fits h ent (x2.nodes h ent he)
      hdr := fun h ent he => by
        have he' := x2.nodes h ent he
        have hn : s'.node? h = some ent.node := by unfold Store.node?; rw [he']; rfl
        rw [h'.hdr h ent he']
        exact hdrOf_congr fun c hc => (hdrD_back x2 (Nat.lt_trans (h'.kids_lt hn c hc) (hT h ent he))).symm
      index := fun v h => ⟨hI v h, hF.index v h⟩ }

end ConLecheX86.F2.Prove.F11.ExtKeep
