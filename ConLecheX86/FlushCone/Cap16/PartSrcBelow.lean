import ConLecheX86.FlushCone.Cap16.PromoteGo

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.Prove.Cap16.SrcBelow

open ConLecheX86.Prove.Cap16 (SrcAgree)

variable {src st : Store} {sb : Nat}

theorem node?_below (hag : SrcAgree src st sb) {h : Handle} (hh : h < sb) {v : Node}
    (hv : src.node? h = some v) : st.node? h = some v := by
  simp only [Store.node?, Option.map_eq_some_iff] at hv ⊢
  obtain ⟨ent, he, rfl⟩ := hv
  exact ⟨ent, hag.1 h ent hh he, rfl⟩

theorem viewE?_below (hag : SrcAgree src st sb) {h : Handle} (hh : h < sb) {v : NodeE}
    (hv : src.viewE? h = some v) : st.viewE? h = some v := by
  unfold Store.viewE? at hv ⊢; split at hv
  · rename_i w hn; rw [node?_below hag hh hn]; exact hv
  · cases hv

theorem viewL?_below (hag : SrcAgree src st sb) {h : Handle} (hh : h < sb) {v : NodeL}
    (hv : src.viewL? h = some v) : st.viewL? h = some v := by
  unfold Store.viewL? at hv ⊢; split at hv
  · rename_i w hn; rw [node?_below hag hh hn]; exact hv
  · cases hv

theorem viewLs?_below (hag : SrcAgree src st sb) {h : Handle} (hh : h < sb) {v : List Handle}
    (hv : src.viewLs? h = some v) : st.viewLs? h = some v := by
  unfold Store.viewLs? at hv ⊢; split at hv
  · rename_i w hn; rw [node?_below hag hh hn]; exact hv
  · cases hv

theorem viewN?_below (hag : SrcAgree src st sb) {h : Handle} (hh : h < sb) {v : NodeN}
    (hv : src.viewN? h = some v) : st.viewN? h = some v := by
  unfold Store.viewN? at hv ⊢; split at hv
  · rename_i w hn; rw [node?_below hag hh hn]; exact hv
  · cases hv

theorem viewS?_below (hag : SrcAgree src st sb) {h : Handle} (hh : h < sb) {v : String}
    (hv : src.viewS? h = some v) : st.viewS? h = some v := by
  unfold Store.viewS? at hv ⊢; split at hv
  · rename_i w hn; rw [node?_below hag hh hn]; exact hv
  · cases hv

theorem viewB?_below (hag : SrcAgree src st sb) {h : Handle} (hh : h < sb) {v : ByteArray}
    (hv : src.viewB? h = some v) : st.viewB? h = some v := by
  unfold Store.viewB? at hv ⊢; split at hv
  · rename_i w hn; rw [node?_below hag hh hn]; exact hv
  · rename_i w hn; rw [node?_below hag hh hn]; exact hv
  · cases hv

theorem decodeS_below (hag : SrcAgree src st sb) {h : Handle} (hh : h < sb) {x : String}
    (hd : src.decodeS h = some x) : st.decodeS h = some x := viewS?_below hag hh hd

theorem decodeB_below (hag : SrcAgree src st sb) {h : Handle} (hh : h < sb) {x : ByteArray}
    (hd : src.decodeB h = some x) : st.decodeB h = some x := viewB?_below hag hh hd

theorem decodeN_below (hag : SrcAgree src st sb) {h : Handle} (hh : h < sb) {n : Name}
    (hd : src.decodeN h = some n) : st.decodeN h = some n := by
  induction n generalizing h with
  | anonymous => exact (decodeN_intro (v := .anonymous) (viewN?_below hag hh (decodeN_inv hd)))
  | str p x ih =>
    obtain ⟨ph, xh, hv, h1, h2, hp, hs⟩ := decodeN_inv hd
    exact decodeN_intro (viewN?_below hag hh hv) h1 h2 (ih (Nat.lt_trans h1 hh) hp)
      (decodeS_below hag (Nat.lt_trans h2 hh) hs)
  | num p k ih =>
    obtain ⟨ph, hv, h1, hp⟩ := decodeN_inv hd
    exact decodeN_intro (viewN?_below hag hh hv) h1 (ih (Nat.lt_trans h1 hh) hp)

theorem decodeL_below (hag : SrcAgree src st sb) {h : Handle} (hh : h < sb) {u : Level}
    (hd : src.decodeL h = some u) : st.decodeL h = some u := by
  induction u generalizing h with
  | zero => exact (decodeL_intro (v := .zero) (viewL?_below hag hh (decodeL_inv hd)))
  | succ u ih =>
    obtain ⟨a, hv, h1, ha⟩ := decodeL_inv hd
    exact decodeL_intro (viewL?_below hag hh hv) h1 (ih (Nat.lt_trans h1 hh) ha)
  | max u w ihu ihw =>
    obtain ⟨a, b, hv, h1, h2, ha, hb⟩ := decodeL_inv hd
    exact decodeL_intro (viewL?_below hag hh hv) h1 h2 (ihu (Nat.lt_trans h1 hh) ha)
      (ihw (Nat.lt_trans h2 hh) hb)
  | imax u w ihu ihw =>
    obtain ⟨a, b, hv, h1, h2, ha, hb⟩ := decodeL_inv hd
    exact decodeL_intro (viewL?_below hag hh hv) h1 h2 (ihu (Nat.lt_trans h1 hh) ha)
      (ihw (Nat.lt_trans h2 hh) hb)
  | param n =>
    obtain ⟨nh, hv, h1, hn⟩ := decodeL_inv hd
    exact decodeL_intro (viewL?_below hag hh hv) h1 (decodeN_below hag (Nat.lt_trans h1 hh) hn)

theorem decodeLList_below (hag : SrcAgree src st sb) :
    ∀ {hs : List Handle} {us : List Level}, (∀ u ∈ hs, u < sb) → src.decodeLList hs = some us →
      st.decodeLList hs = some us
  | [], _, _, hd => hd
  | u :: hs, us, hlt, hd => by
    unfold decodeLList at hd ⊢
    obtain ⟨a, b, ha, hb, rfl⟩ := opt2_eq_some.1 hd
    exact opt2_eq_some.2 ⟨a, b, decodeL_below hag (hlt u (List.mem_cons_self ..)) ha,
      decodeLList_below hag (fun v hv => hlt v (List.mem_cons_of_mem _ hv)) hb, rfl⟩

theorem decodeLs_below (hag : SrcAgree src st sb) {h : Handle} (hh : h < sb) {us : List Level}
    (hd : src.decodeLs h = some us) : st.decodeLs h = some us := by
  obtain ⟨hs, hv, hlt, hl⟩ := decodeLs_inv hd
  exact decodeLs_intro (viewLs?_below hag hh hv) hlt
    (decodeLList_below hag (fun u hu => Nat.lt_trans (hlt u hu) hh) hl)

theorem decodeE_below (hag : SrcAgree src st sb) {h : Handle} (hh : h < sb) {e : Expr}
    (hd : src.decodeE h = some e) : st.decodeE h = some e := by
  induction e generalizing h with
  | bvar i => exact decodeE_intro (v := .bvar i) (viewE?_below hag hh (decodeE_bvar_inv hd))
  | fvar idx ty ih =>
    obtain ⟨_, t, hi, hv, h1, ht⟩ := decodeE_fvar_inv hd
    rw [hi, ← hag.2]
    exact decodeE_intro (viewE?_below hag hh hv) h1 (ih (Nat.lt_trans h1 hh) ht)
  | sort u =>
    obtain ⟨uh, hv, h1, hu⟩ := decodeE_sort_inv hd
    exact decodeE_intro (viewE?_below hag hh hv) h1 (decodeL_below hag (Nat.lt_trans h1 hh) hu)
  | const n us =>
    obtain ⟨nh, ush, hv, h1, h2, hn, hu⟩ := decodeE_const_inv hd
    exact decodeE_intro (viewE?_below hag hh hv) h1 h2 (decodeN_below hag (Nat.lt_trans h1 hh) hn)
      (decodeLs_below hag (Nat.lt_trans h2 hh) hu)
  | app f a ihf iha =>
    obtain ⟨fh, ah, hv, h1, h2, hf, ha⟩ := decodeE_app_inv hd
    exact decodeE_intro (viewE?_below hag hh hv) h1 h2 (ihf (Nat.lt_trans h1 hh) hf)
      (iha (Nat.lt_trans h2 hh) ha)
  | lam t b iht ihb =>
    obtain ⟨th, bh, hv, h1, h2, ht, hb⟩ := decodeE_lam_inv hd
    exact decodeE_intro (viewE?_below hag hh hv) h1 h2 (iht (Nat.lt_trans h1 hh) ht)
      (ihb (Nat.lt_trans h2 hh) hb)
  | forallE t b iht ihb =>
    obtain ⟨th, bh, hv, h1, h2, ht, hb⟩ := decodeE_forallE_inv hd
    exact decodeE_intro (viewE?_below hag hh hv) h1 h2 (iht (Nat.lt_trans h1 hh) ht)
      (ihb (Nat.lt_trans h2 hh) hb)
  | letE t w b iht ihw ihb =>
    obtain ⟨th, wh, bh, hv, h1, h2, h3, ht, hw, hb⟩ := decodeE_letE_inv hd
    exact decodeE_intro (viewE?_below hag hh hv) h1 h2 h3 (iht (Nat.lt_trans h1 hh) ht)
      (ihw (Nat.lt_trans h2 hh) hw) (ihb (Nat.lt_trans h3 hh) hb)
  | lit l =>
    cases l with
    | natVal n => exact decodeE_intro (v := .natLit n) (viewE?_below hag hh (decodeE_natLit_inv hd))
    | strVal s =>
      obtain ⟨sh, hv, h1, hs⟩ := decodeE_strLit_inv hd
      exact (decodeE_intro (viewE?_below hag hh hv)).1 (decodeE_strLit_lt hd hv) h1
        (decodeS_below hag (Nat.lt_trans h1 hh) hs)
    | byteArrayVal s =>
      obtain ⟨w, hv, hm, h1, hs⟩ := decodeE_byteLit_inv hd
      exact (decodeE_intro (viewE?_below hag hh hv)).2 hm h1
        (decodeB_below hag (Nat.lt_trans h1 hh) hs)
  | proj n i e ih =>
    obtain ⟨nh, eh, hv, h1, h2, hn, he⟩ := decodeE_proj_inv hd
    exact decodeE_intro (viewE?_below hag hh hv) h1 h2 (decodeN_below hag (Nat.lt_trans h1 hh) hn)
      (ih (Nat.lt_trans h2 hh) he)

/-- The one-directional agreement survives an extension of the makers' store. -/
theorem SrcAgree.ext (hag : SrcAgree src st sb) {st' : Store} (hx : Ext st st') : SrcAgree src st' sb :=
  ⟨fun h ent hh he => hx.nodes h ent (hag.1 h ent hh he), hx.ctx.trans hag.2⟩

/-- **A node of the read store below the scratch base agrees with itself in the makers' store**, at every
decoder (the premise `Promoted.of_low` asks for). -/
theorem agree_low (hsrc : src.WF) (hag : SrcAgree src st sb) {h : Handle} (hh : h < sb)
    (hn : (src.node? h).isSome) : ConLecheX86.Cap16.denoteAgree src st h h := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hn
  have hv' := node?_below hag hh hv
  cases v with
  | e w =>
    have hw : src.viewE? h = some w := by simp [Store.viewE?, hv]
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (decodeE_isSome_of_view hsrc hw)
    exact ConLecheX86.Model.Cap16.agree_e hv hv' (by rw [he, decodeE_below hag hh he])
  | l w =>
    have hw : src.viewL? h = some w := by simp [Store.viewL?, hv]
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (decodeL_isSome_of_view hsrc hw)
    exact ConLecheX86.Model.Cap16.agree_l hv hv' (by rw [hu, decodeL_below hag hh hu])
  | ls us =>
    have hw : src.viewLs? h = some us := by simp [Store.viewLs?, hv]
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (decodeLs_isSome_of_view hsrc hw)
    exact ConLecheX86.Model.Cap16.agree_ls hv hv' (by rw [hl, decodeLs_below hag hh hl])
  | n w =>
    have hw : src.viewN? h = some w := by simp [Store.viewN?, hv]
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (decodeN_isSome_of_view hsrc hw)
    exact ConLecheX86.Model.Cap16.agree_n hv hv' (by rw [hn, decodeN_below hag hh hn])
  | s x => exact ConLecheX86.Model.Cap16.agree_s hv hv'
  | bs x => exact ConLecheX86.Model.Cap16.agree_bs hv hv'

end ConLecheX86.Prove.Cap16.SrcBelow
