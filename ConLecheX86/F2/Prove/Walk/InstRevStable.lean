import ConLecheX86.M3a.InstRevLink
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open ConLeche
open_if_ns ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Link

/-! ## Store facts -/

/-- A handle that decodes has an entry. -/
theorem nodes_of_decodeE {a : Store} {h : Handle} {E : Expr} (hd : a.decodeE h = some E) :
    ∃ ent, a.nodes[h]? = some ent := by
  cases hn : a.nodes[h]? with
  | some ent => exact ⟨ent, rfl⟩
  | none =>
    exfalso
    have h0 : a.viewE? h = none := by simp [Store.viewE?, Store.node?, hn]
    rw [Store.decodeE, h0] at hd
    simp at hd

/-- A node's header survives growth. -/
theorem lbr_ext {a b : Store} (hx : Ext a b) {h : Handle} {ent : Entry} (he : a.nodes[h]? = some ent) :
    b.lbr h = a.lbr h := by
  simp only [Store.lbr, Store.hdrD, Store.hdr?, hx.nodes h ent he, he]

/-- The cutoff of a handle that decodes is the same in every larger store. -/
theorem lbrCut_ext {a b : Store} (hx : Ext a b) {h : Handle} {E : Expr} (hd : a.decodeE h = some E) (c : Nat) :
    lbrCut b h c = lbrCut a h c := by
  obtain ⟨ent, he⟩ := nodes_of_decodeE hd
  simp only [lbrCut, lbr_ext hx he]

/-- After an `intern2` the node is at the returned handle, and the store only grew (the find-or-add form; at the H2
base `WS.internF2` interns with `internE2 = intern2 ∘ .e`). -/
theorem intern_node_2w {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hi : st.intern2 v = some (h, st')) :
    st'.node? h = some v ∧ Ext st st' := by
  rcases intern2_cases hi with ⟨hidx, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · exact ⟨(hwf.index v h).mp hidx, Ext.refl _⟩
  · exact ⟨addNode2_node_place st v, addNode2_ext hwf v⟩

theorem intern2_hitW {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hv : st.node? h = some v) :
    st.intern2 v = some (h, st) := by
  have hi : st.index[v]? = some h := (hwf.index _ _).mpr hv
  unfold Store.intern2
  rw [hi]

/-- `WS.internF2` at a node of a fixed kind is the store's `intern2` with the memo untouched, on BOTH layer bases:
before H2 `WS.internF2` interns with `internEC2` (`= internC2 ∘ .e`, which is `intern2` at a fixed kind,
`internC2_fixed`), from H2 on with `internE2` (`= intern2 ∘ .e`). -/
theorem WS.intern_eq2 {s s' : WS} {v : NodeE} {r : Handle} (hi : s.internF2 v = some (r, s'))
    (hg : (Node.e v).chunk2 = false) :
    ∃ st', s.st.intern2 (.e v) = some (r, st') ∧ s' = { s with st := st' } := by
  obtain ⟨st', hin, rfl⟩ := WS.intern_eqF2 hi
  simp only [Store.internEC2, Store.internE2, internC2_fixed hg] at hin
  exact ⟨st', hin, rfl⟩

theorem WS.intern_stable {s s' : WS} {v : NodeE} {r : Handle} (hwf : s.st.WF) (hi : s.internF2 v = some (r, s'))
    {t : WS} (hwt : t.st.WF) (hx : Ext s'.st t.st) (hg : (Node.e v).chunk2 = false) :
    t.internF2 v = some (r, t) := by
  obtain ⟨st', hin, rfl⟩ := WS.intern_eq2 hi hg
  have hn := (intern_node_2w hwf hin).1
  have ht : t.st.intern2 (.e v) = some (r, t.st) := intern2_hitW hwt (hx.node? hn)
  unfold WS.internF2
  simp only [Store.internEC2, Store.internE2, internC2_fixed hg, ht]

/-- The walk with the policy `memoNever` takes no memo step. -/
theorem withMemo_never {h : Handle} {c : Nat} {s : WS} {descend : WS → Option (Handle × WS)} :
    withMemo memoNever h c s descend = descend s := by
  simp [withMemo, memoNever]

/-! ## The stability of the memo-free walk -/

/-- **The stability at `(k, h)`**: a run from `s` to `s'` is a run from every well-formed extension `t` of `s'`
to `t` itself, with the same answer. -/
def GoStableAt (As : Array Expr) (args : Array Handle) (n k : Nat) (h : Handle) : Prop :=
  ∀ (d : Nat) (s : WS) (E : Expr) (r : Handle) (s' : WS),
    RevInv As args (vsOf As n k) s → s.st.decodeE h = some E →
    instRevGoF2 memoNever args n k h d s = some (r, s') →
    ∀ t : WS, t.st.WF → Ext s'.st t.st → instRevGoF2 memoNever args n k h d t = some (r, t)

/-- `enter` is stable wherever `go` is, and meets the post. -/
theorem enter_stable {As : Array Expr} {args : Array Handle} {n k : Nat} {c : Handle}
    (hgo : GoStableAt As args n k c) (hspec : GoSpecAtF2 memoNever As args n k c) {d : Nat} {s : WS} {C : Expr}
    {r : Handle} {s' : WS} (hi : RevInv As args (vsOf As n k) s)
    (hc : s.st.decodeE c = some C) (hrun : instRevEnterF2 memoNever args n k c d s = some (r, s')) :
    RevPost As args (vsOf As n k) s C d r s' ∧
      ∀ t : WS, t.st.WF → Ext s'.st t.st → instRevEnterF2 memoNever args n k c d t = some (r, t) := by
  have hpost := enter_specF2 hspec hi hc hrun
  refine ⟨hpost, fun t hwt hxt => ?_⟩
  have hx : Ext s.st t.st := Ext.trans hpost.2.1.ext hxt
  rw [instRevEnterF2] at hrun ⊢
  rw [lbrCut_ext hx hc d]
  split at hrun
  · rename_i hcut
    cases hrun
    simp only [hcut, if_true]
  · rename_i hcut
    simp only [hcut, Bool.false_eq_true, if_false]
    exact hgo d s C r s' hi hc hrun t hwt hxt

/-- A binder's body is stable and meets the post: through `enter` below the saturation, as it is from there on. -/
theorem body_stable {As : Array Expr} {args : Array Handle} {n k : Nat} {c : Handle}
    (hgo : GoStableAt As args n k c) (hspec : GoSpecAtF2 memoNever As args n k c) {d : Nat} {s : WS} {C : Expr}
    {r : Handle} {s' : WS} (hi : RevInv As args (vsOf As n k) s) (hc : s.st.decodeE c = some C)
    (hrun : (if d < satLbr then instRevEnterF2 memoNever args n k c (d + 1) s else some (c, s)) = some (r, s')) :
    RevPost As args (vsOf As n k) s C (d + 1) r s' ∧
      ∀ t : WS, t.st.WF → Ext s'.st t.st →
        (if d < satLbr then instRevEnterF2 memoNever args n k c (d + 1) t else some (c, t)) = some (r, t) := by
  refine ⟨body_specF2 hspec hi hc hrun, ?_⟩
  by_cases hdl : d < satLbr
  · rw [if_pos hdl] at hrun
    simp only [hdl, if_true]
    exact (enter_stable hgo hspec hi hc hrun).2
  · rw [if_neg hdl] at hrun
    cases hrun
    intro t _ _
    rw [if_neg hdl]

/-- **`instRevGo memoNever` is stable under store growth**. -/
theorem instRevGo_stable {As : Array Expr} {args : Array Handle} {n : Nat} (hn : n ≤ args.size) :
    ∀ k, k ≤ n → ∀ h, GoStableAt As args n k h := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihk =>
  intro hkn h
  induction h using Nat.strongRecOn with
  | _ h ihh =>
  intro d s E r s' hi hd hrun t hwt hxt
  have hspec := instRevGo_specF2 (useMemo := memoNever) hn k hkn h d s E r s' hi hd hrun
  have hx : Ext s.st t.st := Ext.trans hspec.2.1.ext hxt
  have hnA : n ≤ As.size := hi.args.1 ▸ hn
  have hsp : ∀ c, GoSpecAtF2 memoNever As args n k c := instRevGo_specF2 hn k hkn
  rw [instRevGoF2] at hrun ⊢
  cases E with
  | bvar i =>
    have hv := decodeE_bvar_inv hd
    simp only [hv, hx.viewE? hv] at hrun ⊢
    by_cases hb : i < d
    · rw [if_pos hb] at hrun ⊢
      cases hrun; rfl
    rw [if_neg hb] at hrun ⊢
    by_cases hj : i - d < k
    · have hlt : i - d < n ∧ n ≤ args.size := ⟨by omega, hn⟩
      rw [dif_pos hj, dif_pos hlt] at hrun ⊢
      have hw := hi.args.2 (n - 1 - (i - d)) (by omega) (by omega)
      rw [lbrCut_ext hx hw d]
      split at hrun
      · rename_i hc
        cases hrun
        simp only [hc, if_true]
      · rename_i hc
        simp only [hc, Bool.false_eq_true, if_false]
        split at hrun
        · cases hrun
        · rename_i r₁ s₁ hr₁
          cases hrun
          have hst := ihk (i - d) hj (by omega) _ d { s with memo := {} } _ _ _
            ⟨hi.wf, hi.args, MemoOK.empty _ _⟩ hw hr₁ { t with memo := {} } hwt hxt
          simp only [hst]
    · rw [dif_neg hj] at hrun ⊢
      exact WS.intern_stable hi.wf hrun hwt hxt rfl
  | fvar idx T =>
    obtain ⟨_, ty, -, hv, -, -⟩ := decodeE_fvar_inv hd
    simp only [hv, hx.viewE? hv] at hrun ⊢
    cases hrun; rfl
  | sort u =>
    obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hd
    simp only [hv, hx.viewE? hv] at hrun ⊢
    cases hrun; rfl
  | const nm us =>
    obtain ⟨nh, ush, hv, -, -, -, -⟩ := decodeE_const_inv hd
    simp only [hv, hx.viewE? hv] at hrun ⊢
    cases hrun; rfl
  | lit l =>
    cases l with
    | natVal v =>
      have hv := decodeE_natLit_inv hd
      simp only [hv, hx.viewE? hv] at hrun ⊢
      cases hrun; rfl
    | strVal x =>
      obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hd
      simp only [hv, hx.viewE? hv] at hrun ⊢
      cases hrun; rfl
    | byteArrayVal x =>
      obtain ⟨sh, hv, -, -, -⟩ := decodeE_byteLit_inv hd
      simp only [hv, hx.viewE? hv] at hrun ⊢
      cases hrun; rfl
  | app F A =>
    obtain ⟨f, a, hv, hfl, hal, hf, ha⟩ := decodeE_app_inv hd
    simp only [hv, hx.viewE? hv, dif_pos hfl, dif_pos hal, withMemo_never] at hrun ⊢
    split at hrun
    · cases hrun
    rename_i f' s₁ hr₁
    obtain ⟨⟨hi₁, hx₁, -⟩, hs₁⟩ := enter_stable (ihh f hfl) (hsp f) hi hf hr₁
    split at hrun
    · cases hrun
    rename_i a' s₂ hr₂
    obtain ⟨⟨hi₂, hx₂, -⟩, hs₂⟩ := enter_stable (ihh a hal) (hsp a) hi₁ (decodeE_ext hx₁.ext ha) hr₂
    have hx₃ : Ext s₂.st s'.st := by
      obtain ⟨st₃, hin, rfl⟩ := WS.intern_eq2 hrun rfl
      exact (intern_node_2w hi₂.wf hin).2
    have hxt₂ := Ext.trans hx₃ hxt
    simp only [hs₁ t hwt (Ext.trans hx₂.ext hxt₂), hs₂ t hwt hxt₂]
    exact WS.intern_stable hi₂.wf hrun hwt hxt rfl
  | lam T B =>
    obtain ⟨ty, b, hv, htl, hbl, ht, hb⟩ := decodeE_lam_inv hd
    simp only [hv, hx.viewE? hv, dif_pos htl, dif_pos hbl, withMemo_never] at hrun ⊢
    split at hrun
    · cases hrun
    rename_i ty' s₁ hr₁
    obtain ⟨⟨hi₁, hx₁, -⟩, hs₁⟩ := enter_stable (ihh ty htl) (hsp ty) hi ht hr₁
    split at hrun
    · cases hrun
    rename_i b' s₂ hr₂
    obtain ⟨⟨hi₂, hx₂, -⟩, hs₂⟩ := body_stable (ihh b hbl) (hsp b) hi₁ (decodeE_ext hx₁.ext hb) hr₂
    have hx₃ : Ext s₂.st s'.st := by
      obtain ⟨st₃, hin, rfl⟩ := WS.intern_eq2 hrun rfl
      exact (intern_node_2w hi₂.wf hin).2
    have hxt₂ := Ext.trans hx₃ hxt
    simp only [hs₁ t hwt (Ext.trans hx₂.ext hxt₂), hs₂ t hwt hxt₂]
    exact WS.intern_stable hi₂.wf hrun hwt hxt rfl
  | forallE T B =>
    obtain ⟨ty, b, hv, htl, hbl, ht, hb⟩ := decodeE_forallE_inv hd
    simp only [hv, hx.viewE? hv, dif_pos htl, dif_pos hbl, withMemo_never] at hrun ⊢
    split at hrun
    · cases hrun
    rename_i ty' s₁ hr₁
    obtain ⟨⟨hi₁, hx₁, -⟩, hs₁⟩ := enter_stable (ihh ty htl) (hsp ty) hi ht hr₁
    split at hrun
    · cases hrun
    rename_i b' s₂ hr₂
    obtain ⟨⟨hi₂, hx₂, -⟩, hs₂⟩ := body_stable (ihh b hbl) (hsp b) hi₁ (decodeE_ext hx₁.ext hb) hr₂
    have hx₃ : Ext s₂.st s'.st := by
      obtain ⟨st₃, hin, rfl⟩ := WS.intern_eq2 hrun rfl
      exact (intern_node_2w hi₂.wf hin).2
    have hxt₂ := Ext.trans hx₃ hxt
    simp only [hs₁ t hwt (Ext.trans hx₂.ext hxt₂), hs₂ t hwt hxt₂]
    exact WS.intern_stable hi₂.wf hrun hwt hxt rfl
  | letE T X B =>
    obtain ⟨ty, x, b, hv, htl, hxl, hbl, ht, hxx, hb⟩ := decodeE_letE_inv hd
    simp only [hv, hx.viewE? hv, dif_pos htl, dif_pos hxl, dif_pos hbl, withMemo_never] at hrun ⊢
    split at hrun
    · cases hrun
    rename_i ty' s₁ hr₁
    obtain ⟨⟨hi₁, hx₁, -⟩, hs₁⟩ := enter_stable (ihh ty htl) (hsp ty) hi ht hr₁
    split at hrun
    · cases hrun
    rename_i x' s₂ hr₂
    obtain ⟨⟨hi₂, hx₂, -⟩, hs₂⟩ := enter_stable (ihh x hxl) (hsp x) hi₁ (decodeE_ext hx₁.ext hxx) hr₂
    split at hrun
    · cases hrun
    rename_i b' s₃ hr₃
    obtain ⟨⟨hi₃, hx₃, -⟩, hs₃⟩ := body_stable (ihh b hbl) (hsp b) hi₂
      (decodeE_ext (Kept.Grows.trans hx₁ hx₂).ext hb) hr₃
    have hx₄ : Ext s₃.st s'.st := by
      obtain ⟨st₄, hin, rfl⟩ := WS.intern_eq2 hrun rfl
      exact (intern_node_2w hi₃.wf hin).2
    have hxt₃ := Ext.trans hx₄ hxt
    have hxt₂ := Ext.trans hx₃.ext hxt₃
    simp only [hs₁ t hwt (Ext.trans hx₂.ext hxt₂), hs₂ t hwt hxt₂, hs₃ t hwt hxt₃]
    exact WS.intern_stable hi₃.wf hrun hwt hxt rfl
  | proj N i X =>
    obtain ⟨nh, eh, hv, -, hel, hn', he⟩ := decodeE_proj_inv hd
    simp only [hv, hx.viewE? hv, dif_pos hel, withMemo_never] at hrun ⊢
    split at hrun
    · cases hrun
    rename_i e' s₁ hr₁
    obtain ⟨⟨hi₁, hx₁, -⟩, hs₁⟩ := enter_stable (ihh eh hel) (hsp eh) hi he hr₁
    have hx₂ : Ext s₁.st s'.st := by
      obtain ⟨st₂, hin, rfl⟩ := WS.intern_eq2 hrun rfl
      exact (intern_node_2w hi₁.wf hin).2
    simp only [hs₁ t hwt (Ext.trans hx₂ hxt)]
    exact WS.intern_stable hi₁.wf hrun hwt hxt rfl

/-! ## The slot predicate of T14 for `inst_rev` -/

/-- **What a live T14 slot of `inst_rev` holds** at the store `st`: the memo-free walk at `(k, e, d)` returns
`r` from `st` and leaves `st` as it is. -/
def StableAt (args : Array Handle) (n k : Nat) (e d : Nat) (st : Store) (r : Handle) : Prop :=
  instRevGoF2 memoNever args n k e d { st := st } = some (r, { st := st })

/-- A computation from `st` to `st'` makes a slot that holds at `st'`. -/
theorem StableAt.of_run {As : Array Expr} {args : Array Handle} {n k : Nat} (hn : n ≤ args.size) (hkn : k ≤ n)
    {e d : Nat} {st st' : Store} {E : Expr} {r : Handle} 
    (hwf : st.WF) (ha : ArgsDec st args As) (hd : st.decodeE e = some E)
    (hrun : instRevGoF2 memoNever args n k e d { st := st } = some (r, { st := st' }))
    (hwf' : st'.WF) : StableAt args n k e d st' r :=
  instRevGo_stable hn k hkn e d { st := st } E r { st := st' } ⟨hwf, ha, MemoOK.empty _ _⟩ hd hrun
    { st := st' } hwf' (Ext.refl _)

/-- A slot that holds keeps holding when the store grows. -/
theorem StableAt.ext {As : Array Expr} {args : Array Handle} {n k : Nat} (hn : n ≤ args.size) (hkn : k ≤ n)
    {e d : Nat} {st st₂ : Store} {E : Expr} {r : Handle} 
    (hwf : st.WF) (ha : ArgsDec st args As) (hd : st.decodeE e = some E) (hs : StableAt args n k e d st r)
    (hwf₂ : st₂.WF) (hx : Ext st st₂) : StableAt args n k e d st₂ r :=
  instRevGo_stable hn k hkn e d { st := st } E r { st := st } ⟨hwf, ha, MemoOK.empty _ _⟩ hd hs
    { st := st₂ } hwf₂ hx

end ConLecheX86.F2.Prove.Walk
