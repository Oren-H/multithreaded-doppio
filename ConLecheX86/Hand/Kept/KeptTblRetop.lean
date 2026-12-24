import ConLecheX86.Hand.Kept.ImView
import ConLecheX86.Hand.Kept.ExtN

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.InstMemo ConLecheX86.Hand.Kept

namespace ConLecheX86.F2.Prove.Kept.MemoTable

/-! ## Keeping every entry -/

/-- The arguments decode in every store that keeps the entries, whatever is open there. -/
theorem ArgsDec.someN {a b : Store} {args : Array Handle} {As : Array Expr} (hwb : b.WF) (ha : ArgsDec a args As)
    (hx : ExtN a b) : ∃ As', ArgsDec b args As' := by
  refine ⟨args.map fun x => (b.decodeE x).getD default, (Array.size_map ..).symm, fun i h h' => ?_⟩
  obtain ⟨E', hE⟩ := decodeE_someN hwb hx (ha.2 i h (ha.1 ▸ h))
  rw [hE, Array.getElem_map, hE]
  rfl

theorem lbr_extN {a b : Store} (hx : ExtN a b) {h : Handle} {ent : Entry} (he : a.nodes[h]? = some ent) :
    b.lbr h = a.lbr h := by
  simp only [Store.lbr, Store.hdrD, Store.hdr?, hx h ent he, he]

theorem lbrCut_extN {a b : Store} (hx : ExtN a b) {h : Handle} {E : Expr} (hd : a.decodeE h = some E) (c : Nat) :
    lbrCut b h c = lbrCut a h c := by
  obtain ⟨ent, he⟩ := nodes_of_decodeE hd
  simp only [lbrCut, lbr_extN hx he]

theorem WS.intern_stableN {s s' : WS} {v : NodeE} {r : Handle} (hwf : s.st.WF) (hi : s.internF2 v = some (r, s'))
    {t : WS} (hwt : t.st.WF) (hx : ExtN s'.st t.st) (hg : (Node.e v).chunk2 = false) :
    t.internF2 v = some (r, t) := by
  obtain ⟨st', hin, rfl⟩ := WS.intern_eq2 hi hg
  have hn := (intern_node_2w hwf hin).1
  have ht : t.st.intern2 (.e v) = some (r, t.st) := intern2_hitW hwt (hx.node? hn)
  unfold WS.internF2
  simp only [Store.internE2, ht]

/-! ## The memo-free walk is stable under `ExtN` -/

/-- The stability at `(k, h)` under `ExtN`: a run from `s` to `s'` is a run from every well-formed `t` that keeps
`s'`'s entries, to `t` itself, with the same answer. -/
def GoStableAtN (As : Array Expr) (args : Array Handle) (n k : Nat) (h : Handle) : Prop :=
  ∀ (d : Nat) (s : WS) (E : Expr) (r : Handle) (s' : WS),
    RevInv As args (vsOf As n k) s → s.st.decodeE h = some E →
    instRevGoF2 memoNever args n k h d s = some (r, s') →
    ∀ t : WS, t.st.WF → ExtN s'.st t.st → instRevGoF2 memoNever args n k h d t = some (r, t)

theorem enter_stableN {As : Array Expr} {args : Array Handle} {n k : Nat} {c : Handle}
    (hgo : GoStableAtN As args n k c) (hspec : GoSpecAtF2 memoNever As args n k c) {d : Nat} {s : WS} {C : Expr}
    {r : Handle} {s' : WS} (hi : RevInv As args (vsOf As n k) s)
    (hc : s.st.decodeE c = some C) (hrun : instRevEnterF2 memoNever args n k c d s = some (r, s')) :
    RevPost As args (vsOf As n k) s C d r s' ∧
      ∀ t : WS, t.st.WF → ExtN s'.st t.st → instRevEnterF2 memoNever args n k c d t = some (r, t) := by
  have hpost := enter_specF2 hspec hi hc hrun
  refine ⟨hpost, fun t hwt hxt => ?_⟩
  have hx : ExtN s.st t.st := ExtN.trans_left hpost.2.1.ext hxt
  rw [instRevEnterF2] at hrun ⊢
  rw [lbrCut_extN hx hc d]
  split at hrun
  · rename_i hcut
    cases hrun
    simp only [hcut, if_true]
  · rename_i hcut
    simp only [hcut, Bool.false_eq_true, if_false]
    exact hgo d s C r s' hi hc hrun t hwt hxt

/-- A binder's body: through `enter` below the saturation, as it is from there on. -/
theorem body_stableN {As : Array Expr} {args : Array Handle} {n k : Nat} {c : Handle}
    (hgo : GoStableAtN As args n k c) (hspec : GoSpecAtF2 memoNever As args n k c) {d : Nat} {s : WS} {C : Expr}
    {r : Handle} {s' : WS} (hi : RevInv As args (vsOf As n k) s) (hc : s.st.decodeE c = some C)
    (hrun : (if d < satLbr then instRevEnterF2 memoNever args n k c (d + 1) s else some (c, s)) = some (r, s')) :
    RevPost As args (vsOf As n k) s C (d + 1) r s' ∧
      ∀ t : WS, t.st.WF → ExtN s'.st t.st →
        (if d < satLbr then instRevEnterF2 memoNever args n k c (d + 1) t else some (c, t)) = some (r, t) := by
  have hpost := body_specF2 hspec hi hc hrun
  refine ⟨hpost, fun t hwt hxt => ?_⟩
  split at hrun
  · rename_i hdl
    rw [if_pos hdl]
    exact (enter_stableN hgo hspec hi hc hrun).2 t hwt hxt
  · rename_i hdl
    cases hrun
    rw [if_neg hdl]

/-- **`instRevGo memoNever` is stable under `ExtN`.** -/
theorem instRevGo_stableN {As : Array Expr} {args : Array Handle} {n : Nat} (hn : n ≤ args.size) :
    ∀ k, k ≤ n → ∀ h, GoStableAtN As args n k h := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihk =>
  intro hkn h
  induction h using Nat.strongRecOn with
  | _ h ihh =>
  intro d s E r s' hi hd hrun t hwt hxt
  have hspec := instRevGo_specF2 (useMemo := memoNever) hn k hkn h d s E r s' hi hd hrun
  have hx : ExtN s.st t.st := ExtN.trans_left hspec.2.1.ext hxt
  have hnA : n ≤ As.size := hi.args.1 ▸ hn
  have hsp : ∀ c, GoSpecAtF2 memoNever As args n k c := instRevGo_specF2 hn k hkn
  rw [instRevGoF2] at hrun ⊢
  cases E with
  | bvar i =>
    have hv := decodeE_bvar_inv hd
    simp only [hv, hx.viewE? hv] at hrun ⊢
    by_cases hid : i < d
    · rw [if_pos hid] at hrun ⊢
      cases hrun; rfl
    rw [if_neg hid] at hrun ⊢
    by_cases hj : i - d < k
    · have hlt : i - d < n ∧ n ≤ args.size := ⟨by omega, hn⟩
      rw [dif_pos hj, dif_pos hlt] at hrun ⊢
      have hw := hi.args.2 (n - 1 - (i - d)) (by omega) (by omega)
      rw [lbrCut_extN hx hw d]
      split at hrun
      · rename_i hc
        cases hrun
        simp only [hc, if_true]
      · rename_i hc
        simp only [hc, Bool.false_eq_true, if_false]
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hc
        split at hrun
        · cases hrun
        · rename_i r₁ s₁ hr₁
          cases hrun
          have hst := ihk (i - d) hj (by omega) _ d { s with memo := {} } _ _ _
            ⟨hi.wf, hi.args, MemoOK.empty _ _⟩ hw hr₁ { t with memo := {} } hwt hxt
          simp only [hst]
    · rw [dif_neg hj] at hrun ⊢
      exact WS.intern_stableN hi.wf hrun hwt hxt rfl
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
    obtain ⟨⟨hi₁, hx₁, -⟩, hs₁⟩ := enter_stableN (ihh f hfl) (hsp f) hi hf hr₁
    split at hrun
    · cases hrun
    rename_i a' s₂ hr₂
    obtain ⟨⟨hi₂, hx₂, -⟩, hs₂⟩ := enter_stableN (ihh a hal) (hsp a) hi₁ (decodeE_ext hx₁.ext ha) hr₂
    have hx₃ : Ext s₂.st s'.st := by
      obtain ⟨st₃, hin, rfl⟩ := WS.intern_eq2 hrun rfl
      exact (intern_node_2w hi₂.wf hin).2
    have hxt₂ := ExtN.trans_left hx₃ hxt
    simp only [hs₁ t hwt (ExtN.trans_left hx₂.ext hxt₂), hs₂ t hwt hxt₂]
    exact WS.intern_stableN hi₂.wf hrun hwt hxt rfl
  | lam T B =>
    obtain ⟨ty, b, hv, htl, hbl, ht, hb⟩ := decodeE_lam_inv hd
    simp only [hv, hx.viewE? hv, dif_pos htl, dif_pos hbl, withMemo_never] at hrun ⊢
    split at hrun
    · cases hrun
    rename_i ty' s₁ hr₁
    obtain ⟨⟨hi₁, hx₁, -⟩, hs₁⟩ := enter_stableN (ihh ty htl) (hsp ty) hi ht hr₁
    split at hrun
    · cases hrun
    rename_i b' s₂ hr₂
    obtain ⟨⟨hi₂, hx₂, -⟩, hs₂⟩ := body_stableN (ihh b hbl) (hsp b) hi₁ (decodeE_ext hx₁.ext hb) hr₂
    have hx₃ : Ext s₂.st s'.st := by
      obtain ⟨st₃, hin, rfl⟩ := WS.intern_eq2 hrun rfl
      exact (intern_node_2w hi₂.wf hin).2
    have hxt₂ := ExtN.trans_left hx₃ hxt
    simp only [hs₁ t hwt (ExtN.trans_left hx₂.ext hxt₂), hs₂ t hwt hxt₂]
    exact WS.intern_stableN hi₂.wf hrun hwt hxt rfl
  | forallE T B =>
    obtain ⟨ty, b, hv, htl, hbl, ht, hb⟩ := decodeE_forallE_inv hd
    simp only [hv, hx.viewE? hv, dif_pos htl, dif_pos hbl, withMemo_never] at hrun ⊢
    split at hrun
    · cases hrun
    rename_i ty' s₁ hr₁
    obtain ⟨⟨hi₁, hx₁, -⟩, hs₁⟩ := enter_stableN (ihh ty htl) (hsp ty) hi ht hr₁
    split at hrun
    · cases hrun
    rename_i b' s₂ hr₂
    obtain ⟨⟨hi₂, hx₂, -⟩, hs₂⟩ := body_stableN (ihh b hbl) (hsp b) hi₁ (decodeE_ext hx₁.ext hb) hr₂
    have hx₃ : Ext s₂.st s'.st := by
      obtain ⟨st₃, hin, rfl⟩ := WS.intern_eq2 hrun rfl
      exact (intern_node_2w hi₂.wf hin).2
    have hxt₂ := ExtN.trans_left hx₃ hxt
    simp only [hs₁ t hwt (ExtN.trans_left hx₂.ext hxt₂), hs₂ t hwt hxt₂]
    exact WS.intern_stableN hi₂.wf hrun hwt hxt rfl
  | letE T X B =>
    obtain ⟨ty, x, b, hv, htl, hxl, hbl, ht, hxx, hb⟩ := decodeE_letE_inv hd
    simp only [hv, hx.viewE? hv, dif_pos htl, dif_pos hxl, dif_pos hbl, withMemo_never] at hrun ⊢
    split at hrun
    · cases hrun
    rename_i ty' s₁ hr₁
    obtain ⟨⟨hi₁, hx₁, -⟩, hs₁⟩ := enter_stableN (ihh ty htl) (hsp ty) hi ht hr₁
    split at hrun
    · cases hrun
    rename_i x' s₂ hr₂
    obtain ⟨⟨hi₂, hx₂, -⟩, hs₂⟩ := enter_stableN (ihh x hxl) (hsp x) hi₁ (decodeE_ext hx₁.ext hxx) hr₂
    split at hrun
    · cases hrun
    rename_i b' s₃ hr₃
    obtain ⟨⟨hi₃, hx₃, -⟩, hs₃⟩ := body_stableN (ihh b hbl) (hsp b) hi₂
      (decodeE_ext (Kept.Grows.trans hx₁ hx₂).ext hb) hr₃
    have hx₄ : Ext s₃.st s'.st := by
      obtain ⟨st₄, hin, rfl⟩ := WS.intern_eq2 hrun rfl
      exact (intern_node_2w hi₃.wf hin).2
    have hxt₃ := ExtN.trans_left hx₄ hxt
    have hxt₂ := ExtN.trans_left hx₃.ext hxt₃
    simp only [hs₁ t hwt (ExtN.trans_left hx₂.ext hxt₂), hs₂ t hwt hxt₂, hs₃ t hwt hxt₃]
    exact WS.intern_stableN hi₃.wf hrun hwt hxt rfl
  | proj N i X =>
    obtain ⟨nh, eh, hv, -, hel, hn', he⟩ := decodeE_proj_inv hd
    simp only [hv, hx.viewE? hv, dif_pos hel, withMemo_never] at hrun ⊢
    split at hrun
    · cases hrun
    rename_i e' s₁ hr₁
    obtain ⟨⟨hi₁, hx₁, -⟩, hs₁⟩ := enter_stableN (ihh eh hel) (hsp eh) hi he hr₁
    have hx₂ : Ext s₁.st s'.st := by
      obtain ⟨st₂, hin, rfl⟩ := WS.intern_eq2 hrun rfl
      exact (intern_node_2w hi₁.wf hin).2
    simp only [hs₁ t hwt (ExtN.trans_left hx₂ hxt)]
    exact WS.intern_stableN hi₁.wf hrun hwt hxt rfl

/-- **The re-walk lemma under `ExtN`.** A memo-free top-level walk from `st` that returned `r` and left `st'`
returns `r` again from every well-formed store `t` that keeps `st'`'s entries, and leaves `t` as it is. -/
theorem range_rewalkN {st st' t : Store} {e r : Handle} {E : Expr} {args : Array Handle} {As : Array Expr}
    {n d : Nat} (hwf : st.WF) (he : st.decodeE e = some E) (ha : ArgsDec st args As)
    (hrun : instRevRangeWF2 memoNever st e args 0 n d = some (r, st'))
    (hwt : t.WF) (hxt : ExtN st' t) :
    instRevRangeWF2 memoNever t e args 0 n d = some (r, t) := by
  have hx : ExtN st t := ExtN.trans_left (range_ext hwf he ha hrun) hxt
  unfold instRevRangeWF2 at hrun ⊢
  simp only at hrun ⊢
  rw [lbrCut_extN hx he d]
  split at hrun
  · rename_i h0
    cases hrun
    simp only [h0, ↓reduceIte]
  · rename_i h0
    simp only [h0, ↓reduceIte]
    split at hrun
    · rename_i hc
      cases hrun
      simp [hc]
    · rename_i hc
      simp only [hc]
      split at hrun
      · rename_i hd
        simp only [hd, ↓reduceIte]
        split at hrun
        · rename_i w hq
          cases hrun
          have hst := instRevGo_stableN (As := As) (Nat.min_le_right n args.size) (min n args.size - 0)
            (Nat.sub_le _ _) e d { st := st } E r w ⟨hwf, ha, MemoOK.empty _ _⟩ he hq
            { st := t } hwt hxt
          simp only [Nat.sub_zero] at hst
          simp [hst]
        · cases hrun
      · cases hrun

/-! ## The memo's answers under `ExtN` -/

/-- An answer of the instantiation memo's kind holds at every well-formed store that keeps the entries. -/
theorem instHolds_extN {st t : Store} {c : InstCall} {r : Nat} (hwf : st.WF) (hwt : t.WF) (hx : ExtN st t)
    (h : instHolds st c r) : instHolds t c r := by
  obtain ⟨⟨E, As, he, ha⟩, hrun⟩ := h
  obtain ⟨E', he'⟩ := decodeE_someN hwt hx he
  obtain ⟨As', ha'⟩ := ArgsDec.someN hwt ha hx
  exact ⟨⟨E', As', he', ha'⟩, range_rewalkN hwf he ha hrun hwt (fun _ _ h => hx _ _ h)⟩

theorem tblInvW_extN1 {st t : Store} {ws : List (BitVec 64)} (hm : TblInvW keptMemo keptMemoW st ws)
    (hwf : st.WF) (hx : ExtN st t) : TblInvW keptMemo keptMemoW t ws :=
  fun hwt i c hk => instHolds_extN hwf hwt hx (hm hwf i c hk)

theorem tblInvW_extN2 {st t : Store} {ws : List (BitVec 64)} (hm : TblInvW keptMemo2 keptMemoW2 st ws)
    (hwf : st.WF) (hx : ExtN st t) : TblInvW keptMemo2 keptMemoW2 t ws :=
  fun hwt i c hk => instHolds_extN hwf hwt hx (hm hwf i c hk)

theorem longOK_extN {st t : Store} {ws : List (BitVec 64)} (hm : LongOK st ws) (hwf : st.WF) (hx : ExtN st t) :
    LongOK t ws :=
  ⟨hm.1, fun k hwt i c hk => instHolds_extN hwf hwt hx (hm.2 k hwf i c hk)⟩

/-- The tables' clause holds at every store that keeps the entries of a well-formed store. -/
theorem TblOK.extN {st t : Store} {m : TblImg} (h : TblOK st m) (hwf : st.WF) (hx : ExtN st t) : TblOK t m :=
  ⟨tblInvW_extN1 h.inv1 hwf hx, tblInvW_extN2 h.inv2 hwf hx, h.geom, longOK_extN h.long hwf hx⟩

/-! ## The retop -/

/-- **The kept tables' clause at the retopped state** (every node kept; the top and the capacity free). -/
theorem KeptTblOK.retop {fe : EnvV} {σ : RState} {m : TblImg} (t c : Nat) (hwf : σ.store.WF)
    (h : KeptTblOK fe σ m) :
    KeptTblOK fe { σ with store := σ.store.restrict (fun g => decide (g < σ.store.top)) t c } m :=
  ⟨⟨TblOK.extN h.1.1 hwf (extN_retop hwf t c), h.1.2.mono fun _ _ hM => hM.retop t c hwf⟩, FrOK.retop t c hwf h.2⟩

/-- **The kept tables' clause says nothing of what is open now.** -/
theorem KeptTblOK.withCtx {fe : EnvV} {σ : RState} {m : TblImg} (hwf : σ.store.WF) (h : KeptTblOK fe σ m) (G : List Handle) :
    KeptTblOK fe { σ with store := σ.store.withCtx G } m :=
  ⟨⟨TblOK.extN h.1.1 hwf fun _ _ he => he, h.1.2.mono fun _ _ hM => hM.withCtx G⟩, FrOK.withCtx hwf h.2 G⟩

end ConLecheX86.F2.Prove.Kept.MemoTable
