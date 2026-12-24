-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module
public import ConLecheX86.M4b.Install
public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Proof.Records
public import ConLecheX86.M3a.Inst1Link
public import ConLecheX86.M3a.InstListLink

@[expose] public section

namespace ConLecheX86.Link.Rerun

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind

/-! ## The store: reads and interns on a larger store -/

/-- A node present in a store has the same header in every extension. -/
theorem lbr_ext {st st' : Store} (hx : Ext st st') {h : Handle} (hp : (st.nodes[h]?).isSome = true) :
    st'.lbr h = st.lbr h := by
  obtain ⟨ent, he⟩ := Option.isSome_iff_exists.mp hp
  simp only [Store.lbr, Store.hdrD, Store.hdr?, he, hx.nodes h ent he]

/-- The loose-bvar cut of a node that decodes is the same in every extension. -/
theorem lbrCut_ext {st st' : Store} (hx : Ext st st') {h : Handle} {E : Expr}
    (hd : st.decodeE h = some E) (c : Nat) : lbrCut st' h c = lbrCut st h c := by
  have hp := isSome_nodes_of_decodeE (st := st) (c := h) (by rw [hd]; rfl)
  simp only [lbrCut, lbr_ext hx hp]

/-- The intern of a node in the index answers its handle and leaves the store unchanged. -/
theorem intern_hit' {st : Store} {v : Node} {h : Handle} (hf : st.index[v]? = some h) :
    st.intern v = some (h, st) := by
  delta Store.intern; rw [hf]

/-- **An intern replays as a hit**: what a well-formed store interned at `h` is found at `h` in every
well-formed extension of the store after it. -/
theorem intern_replay_st {st st' T : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hi : st.intern v = some (h, st')) (hx : Ext st' T) (hT : T.WF) :
    T.intern v = some (h, T) := by
  have hn : st'.node? h = some v := by
    rcases intern_cases hi with ⟨hidx, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
    · exact (hwf.index v h).mp hidx
    · exact addNode_node_top st v
  exact intern_hit' ((hT.index v h).mpr (hx.node? hn))

/-- An intern only grows a well-formed store. -/
theorem intern_ext {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hi : st.intern v = some (h, st')) : Ext st st' := by
  rcases intern_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact Ext.refl _
  · exact addNode_ext hwf v

/-! ## M3a's walk state: intern, rebuild, record -/

theorem WS.intern_replay {s s' : WS} {v : NodeE} {r : Handle} {T : Store}
    (m : Std.HashMap (Handle × Nat) Handle) (hwf : s.st.WF)
    (hi : s.intern v = some (r, s')) (hx : Ext s'.st T) (hT : T.WF) :
    (⟨T, m⟩ : WS).intern v = some (r, ⟨T, m⟩) := by
  obtain ⟨st', hin, rfl⟩ := WS.intern_eq hi
  have := intern_replay_st hwf hin hx hT
  unfold WS.intern
  simp only [Store.internE, this]

theorem WS.intern_memo {s s' : WS} {v : NodeE} {r : Handle} (hi : s.intern v = some (r, s')) :
    s'.memo = s.memo := by
  obtain ⟨st', -, rfl⟩ := WS.intern_eq hi
  rfl

theorem WS.intern_ext' {s s' : WS} {v : NodeE} {r : Handle} (hwf : s.st.WF)
    (hi : s.intern v = some (r, s')) : Ext s.st s'.st := by
  obtain ⟨st', hin, rfl⟩ := WS.intern_eq hi
  exact intern_ext hwf hin

theorem WS.rebuild_replay {s s' : WS} {h : Handle} {orig new : NodeE} {r : Handle} {T : Store}
    (m : Std.HashMap (Handle × Nat) Handle) (hwf : s.st.WF)
    (hr : s.rebuild h orig new = some (r, s')) (hx : Ext s'.st T) (hT : T.WF) :
    (⟨T, m⟩ : WS).rebuild h orig new = some (r, ⟨T, m⟩) := by
  unfold WS.rebuild at hr ⊢
  split at hr
  · rename_i heq
    cases hr
    rw [if_pos heq]
  · rename_i hne
    rw [if_neg hne]
    exact WS.intern_replay m hwf hr hx hT

theorem WS.rebuild_memo {s s' : WS} {h : Handle} {orig new : NodeE} {r : Handle}
    (hr : s.rebuild h orig new = some (r, s')) : s'.memo = s.memo := by
  unfold WS.rebuild at hr
  split at hr
  · cases hr; rfl
  · exact WS.intern_memo hr

theorem WS.rebuild_ext {s s' : WS} {h : Handle} {orig new : NodeE} {r : Handle} (hwf : s.st.WF)
    (hr : s.rebuild h orig new = some (r, s')) : Ext s.st s'.st := by
  unfold WS.rebuild at hr
  split at hr
  · cases hr; exact Ext.refl _
  · exact WS.intern_ext' hwf hr

/-! ## M3a's `inst1Go`: the replay -/

/-- **`inst1Go` replays**: a walk that answered `r` from `s` answers `r` again from any well-formed
extension `T` of its final store, with the same memo at the start; the store is left as it was and the
memo ends as the first walk's. -/
theorem inst1Go_replay {V : Expr} {v : Handle} :
    ∀ (h : Handle) (d : Nat) (s : WS) (E : Expr) (r : Handle) (s' : WS) (T : Store),
    Inst1Inv V v s → s.st.decodeE h = some E → inst1Go v h d s = some (r, s') →
    Ext s'.st T → T.WF →
    inst1Go v h d ⟨T, s.memo⟩ = some (r, ⟨T, s'.memo⟩) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro d s E r s' T hi hd hrun hxT hT
  have hspec := inst1Go_spec h d s E r s' hi hd hrun
  have hxs : Ext s.st T := hspec.2.1.ext.trans hxT
  have hcutT : lbrCut T h d = lbrCut s.st h d := lbrCut_ext hxs hd d
  rw [inst1Go] at hrun
  rw [inst1Go]
  simp only []
  rw [hcutT]
  by_cases hcut : lbrCut s.st h d = true
  · rw [if_pos hcut] at hrun ⊢
    cases hrun
    rfl
  rw [if_neg hcut] at hrun ⊢
  cases E with
  | bvar i =>
    have hv := decodeE_bvar_inv hd
    rw [hxs.viewE? hv]
    simp only [hv] at hrun ⊢
    by_cases hid : i = d
    · rw [if_pos hid] at hrun ⊢
      cases hrun; rfl
    rw [if_neg hid] at hrun ⊢
    by_cases hdi : d < i
    · rw [if_pos hdi] at hrun ⊢
      rw [WS.intern_memo hrun]
      exact WS.intern_replay s.memo hi.wf hrun hxT hT
    · rw [if_neg hdi] at hrun ⊢
      cases hrun; rfl
  | fvar idx T' =>
    obtain ⟨_, ty, -, hv, -, -⟩ := decodeE_fvar_inv hd
    rw [hxs.viewE? hv]
    simp only [hv] at hrun ⊢
    cases hrun; rfl
  | sort u =>
    obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hd
    rw [hxs.viewE? hv]
    simp only [hv] at hrun ⊢
    cases hrun; rfl
  | const nm us =>
    obtain ⟨nh, ush, hv, -, -, -, -⟩ := decodeE_const_inv hd
    rw [hxs.viewE? hv]
    simp only [hv] at hrun ⊢
    cases hrun; rfl
  | lit l =>
    cases l with
    | natVal k =>
      have hv := decodeE_natLit_inv hd
      rw [hxs.viewE? hv]
      simp only [hv] at hrun ⊢
      cases hrun; rfl
    | strVal x =>
      obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hd
      rw [hxs.viewE? hv]
      simp only [hv] at hrun ⊢
      cases hrun; rfl
    | byteArrayVal b =>
      obtain ⟨w, hv⟩ := Ind.viewE_of_byteArrayVal hd
      rw [hxs.viewE? hv]
      simp only [hv] at hrun ⊢
      cases hrun; rfl
  | app F A =>
    obtain ⟨f, a, hv, hfl, hal, hf, ha⟩ := decodeE_app_inv hd
    rw [hxs.viewE? hv]
    simp only [hv, dif_pos hfl, dif_pos hal] at hrun ⊢
    cases hm : s.memo[(h, d)]? with
    | some r₀ =>
      simp only [hm] at hrun ⊢
      cases hrun; rfl
    | none =>
      simp only [hm] at hrun ⊢
      split at hrun
      · cases hrun
      rename_i f' s₁ hr₁
      obtain ⟨hi₁, hx₁, -⟩ := inst1Go_spec f d s F f' s₁ hi hf hr₁
      split at hrun
      · cases hrun
      rename_i a' s₂ hr₂
      obtain ⟨hi₂, hx₂, -⟩ := inst1Go_spec a d s₁ A a' s₂ hi₁ (decodeE_ext hx₁.ext ha) hr₂
      split at hrun
      · cases hrun
      rename_i r₃ s₃ hr₃
      cases hrun
      have hx₃ := WS.rebuild_ext hi₂.wf hr₃
      have hx₃T : Ext s₃.st T := hxT
      have hx₂T : Ext s₂.st T := hx₃.trans hx₃T
      have hx₁T : Ext s₁.st T := hx₂.ext.trans hx₂T
      rw [ih f hfl d s F f' s₁ T hi hf hr₁ hx₁T hT]
      simp only []
      rw [ih a hal d s₁ A a' s₂ T hi₁ (decodeE_ext hx₁.ext ha) hr₂ hx₂T hT]
      simp only []
      rw [WS.rebuild_replay s₂.memo hi₂.wf hr₃ hx₃T hT]
      simp only [WS.record, WS.rebuild_memo hr₃]
  | lam TY B =>
    obtain ⟨ty, b, hv, htl, hbl, ht, hb⟩ := decodeE_lam_inv hd
    rw [hxs.viewE? hv]
    simp only [hv, dif_pos htl, dif_pos hbl] at hrun ⊢
    cases hm : s.memo[(h, d)]? with
    | some r₀ =>
      simp only [hm] at hrun ⊢
      cases hrun; rfl
    | none =>
      simp only [hm] at hrun ⊢
      split at hrun
      · cases hrun
      rename_i ty' s₁ hr₁
      obtain ⟨hi₁, hx₁, -⟩ := inst1Go_spec ty d s TY ty' s₁ hi ht hr₁
      split at hrun
      · cases hrun
      rename_i b' s₂ hr₂
      obtain ⟨hi₂, hx₂, -⟩ := inst1Go_spec b (d + 1) s₁ B b' s₂ hi₁ (decodeE_ext hx₁.ext hb) hr₂
      split at hrun
      · cases hrun
      rename_i r₃ s₃ hr₃
      cases hrun
      have hx₃ := WS.rebuild_ext hi₂.wf hr₃
      have hx₃T : Ext s₃.st T := hxT
      have hx₂T : Ext s₂.st T := hx₃.trans hx₃T
      have hx₁T : Ext s₁.st T := hx₂.ext.trans hx₂T
      rw [ih ty htl d s TY ty' s₁ T hi ht hr₁ hx₁T hT]
      simp only []
      rw [ih b hbl (d + 1) s₁ B b' s₂ T hi₁ (decodeE_ext hx₁.ext hb) hr₂ hx₂T hT]
      simp only []
      rw [WS.rebuild_replay s₂.memo hi₂.wf hr₃ hx₃T hT]
      simp only [WS.record, WS.rebuild_memo hr₃]
  | forallE TY B =>
    obtain ⟨ty, b, hv, htl, hbl, ht, hb⟩ := decodeE_forallE_inv hd
    rw [hxs.viewE? hv]
    simp only [hv, dif_pos htl, dif_pos hbl] at hrun ⊢
    cases hm : s.memo[(h, d)]? with
    | some r₀ =>
      simp only [hm] at hrun ⊢
      cases hrun; rfl
    | none =>
      simp only [hm] at hrun ⊢
      split at hrun
      · cases hrun
      rename_i ty' s₁ hr₁
      obtain ⟨hi₁, hx₁, -⟩ := inst1Go_spec ty d s TY ty' s₁ hi ht hr₁
      split at hrun
      · cases hrun
      rename_i b' s₂ hr₂
      obtain ⟨hi₂, hx₂, -⟩ := inst1Go_spec b (d + 1) s₁ B b' s₂ hi₁ (decodeE_ext hx₁.ext hb) hr₂
      split at hrun
      · cases hrun
      rename_i r₃ s₃ hr₃
      cases hrun
      have hx₃ := WS.rebuild_ext hi₂.wf hr₃
      have hx₃T : Ext s₃.st T := hxT
      have hx₂T : Ext s₂.st T := hx₃.trans hx₃T
      have hx₁T : Ext s₁.st T := hx₂.ext.trans hx₂T
      rw [ih ty htl d s TY ty' s₁ T hi ht hr₁ hx₁T hT]
      simp only []
      rw [ih b hbl (d + 1) s₁ B b' s₂ T hi₁ (decodeE_ext hx₁.ext hb) hr₂ hx₂T hT]
      simp only []
      rw [WS.rebuild_replay s₂.memo hi₂.wf hr₃ hx₃T hT]
      simp only [WS.record, WS.rebuild_memo hr₃]
  | letE TY X B =>
    obtain ⟨ty, x, b, hv, htl, hxl, hbl, ht, hxd, hb⟩ := decodeE_letE_inv hd
    rw [hxs.viewE? hv]
    simp only [hv, dif_pos htl, dif_pos hxl, dif_pos hbl] at hrun ⊢
    cases hm : s.memo[(h, d)]? with
    | some r₀ =>
      simp only [hm] at hrun ⊢
      cases hrun; rfl
    | none =>
      simp only [hm] at hrun ⊢
      split at hrun
      · cases hrun
      rename_i ty' s₁ hr₁
      obtain ⟨hi₁, hx₁, -⟩ := inst1Go_spec ty d s TY ty' s₁ hi ht hr₁
      split at hrun
      · cases hrun
      rename_i x' s₂ hr₂
      obtain ⟨hi₂, hx₂, -⟩ := inst1Go_spec x d s₁ X x' s₂ hi₁ (decodeE_ext hx₁.ext hxd) hr₂
      split at hrun
      · cases hrun
      rename_i b' s₃ hr₃
      obtain ⟨hi₃, hx₃, -⟩ := inst1Go_spec b (d + 1) s₂ B b' s₃ hi₂
        (decodeE_ext hx₂.ext (decodeE_ext hx₁.ext hb)) hr₃
      split at hrun
      · cases hrun
      rename_i r₄ s₄ hr₄
      cases hrun
      have hx₄ := WS.rebuild_ext hi₃.wf hr₄
      have hx₄T : Ext s₄.st T := hxT
      have hx₃T : Ext s₃.st T := hx₄.trans hx₄T
      have hx₂T : Ext s₂.st T := hx₃.ext.trans hx₃T
      have hx₁T : Ext s₁.st T := hx₂.ext.trans hx₂T
      rw [ih ty htl d s TY ty' s₁ T hi ht hr₁ hx₁T hT]
      simp only []
      rw [ih x hxl d s₁ X x' s₂ T hi₁ (decodeE_ext hx₁.ext hxd) hr₂ hx₂T hT]
      simp only []
      rw [ih b hbl (d + 1) s₂ B b' s₃ T hi₂ (decodeE_ext hx₂.ext (decodeE_ext hx₁.ext hb)) hr₃
        hx₃T hT]
      simp only []
      rw [WS.rebuild_replay s₃.memo hi₃.wf hr₄ hx₄T hT]
      simp only [WS.record, WS.rebuild_memo hr₄]
  | proj nm i X =>
    obtain ⟨sn, e, hv, hsl, hel, hn, he⟩ := decodeE_proj_inv hd
    rw [hxs.viewE? hv]
    simp only [hv, dif_pos hel] at hrun ⊢
    cases hm : s.memo[(h, d)]? with
    | some r₀ =>
      simp only [hm] at hrun ⊢
      cases hrun; rfl
    | none =>
      simp only [hm] at hrun ⊢
      split at hrun
      · cases hrun
      rename_i e' s₁ hr₁
      obtain ⟨hi₁, hx₁, -⟩ := inst1Go_spec e d s X e' s₁ hi he hr₁
      split at hrun
      · cases hrun
      rename_i r₂ s₂ hr₂
      cases hrun
      have hx₂ := WS.rebuild_ext hi₁.wf hr₂
      have hx₂T : Ext s₂.st T := hxT
      have hx₁T : Ext s₁.st T := hx₂.trans hx₂T
      rw [ih e hel d s X e' s₁ T hi he hr₁ hx₁T hT]
      simp only []
      rw [WS.rebuild_replay s₁.memo hi₁.wf hr₂ hx₂T hT]
      simp only [WS.record, WS.rebuild_memo hr₂]

/-- **`inst1W` replays** (a fresh memo on both runs). -/
theorem inst1W_replay {st st' T : Store} {e v r : Handle} {E V : Expr} {d : Nat} (hwf : st.WF)
    (he : st.decodeE e = some E) (hv : st.decodeE v = some V)
    (hrun : inst1W st e v d = some (r, st')) (hx : Ext st' T) (hT : T.WF) :
    inst1W T e v d = some (r, T) := by
  unfold inst1W at hrun ⊢
  cases hq : inst1Go v e d { st := st } with
  | none => rw [hq] at hrun; cases hrun
  | some p =>
    obtain ⟨r₀, s⟩ := p
    rw [hq] at hrun
    cases hrun
    have := inst1Go_replay e d { st := st } E r s T ⟨hwf, hv, MemoOK.empty _ _⟩ he hq hx hT
    rw [this]

/-! ## M3a's list walk `instListW`: the replay -/

/-- A memo policy that reads a present node's entry only (every policy of M3a: `memoNever`,
`memoAlways`). -/
def MemoStable (useMemo : MemoPolicy) : Prop :=
  ∀ (st st' : Store) (h : Handle), Ext st st' → (st.nodes[h]?).isSome = true →
    useMemo st' h = useMemo st h

theorem memoNever_stable : MemoStable memoNever := fun _ _ _ _ _ => rfl

theorem withMemo_replay {useMemo : MemoPolicy} {h : Handle} {c : Nat} {s s' : WS} {r : Handle}
    {descend : WS → Option (Handle × WS)} {T : Store}
    (hU : useMemo T h = useMemo s.st h)
    (hdesc : ∀ r₁ s₁, descend s = some (r₁, s₁) → Ext s₁.st T →
      descend ⟨T, s.memo⟩ = some (r₁, ⟨T, s₁.memo⟩))
    (hrun : withMemo useMemo h c s descend = some (r, s')) (hx : Ext s'.st T) :
    withMemo useMemo h c ⟨T, s.memo⟩ descend = some (r, ⟨T, s'.memo⟩) := by
  unfold withMemo at hrun ⊢
  simp only []
  rw [hU]
  split at hrun
  · rename_i hu
    rw [if_pos hu]
    cases hm : s.memo[(h, c)]? with
    | some r₀ =>
      simp only [hm] at hrun ⊢
      cases hrun; rfl
    | none =>
      simp only [hm] at hrun ⊢
      cases hd : descend s with
      | none => rw [hd] at hrun; cases hrun
      | some q =>
        obtain ⟨r₁, s₁⟩ := q
        rw [hd] at hrun
        simp only [Option.some.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        rw [hdesc r₁ s₁ hd hx]
        rfl
  · rename_i hu
    rw [if_neg hu]
    exact hdesc r s' hrun hx

/-- The replay of `instListGo` at the prefix `k` and the handle `h`. -/
def LGoReplayAt (useMemo : MemoPolicy) (As : Array Expr) (args : Array Handle) (k : Nat)
    (h : Handle) : Prop :=
  ∀ (d : Nat) (s : WS) (E : Expr) (r : Handle) (s' : WS) (T : Store),
    RevInv As args (As.toList.take k) s → s.st.decodeE h = some E →
    instListGo useMemo args k h d s = some (r, s') → Ext s'.st T → T.WF →
    instListGo useMemo args k h d ⟨T, s.memo⟩ = some (r, ⟨T, s'.memo⟩)

theorem lenter_replay {useMemo : MemoPolicy} {As : Array Expr} {args : Array Handle} {k : Nat}
    (hka : k ≤ args.size) {c : Handle} (hgo : LGoReplayAt useMemo As args k c) {d : Nat} {s : WS}
    {C : Expr} {r : Handle} {s' : WS} {T : Store}
    (hi : RevInv As args (As.toList.take k) s) (hc : s.st.decodeE c = some C)
    (hrun : instListEnter useMemo args k c d s = some (r, s')) (hx : Ext s'.st T) (hT : T.WF) :
    instListEnter useMemo args k c d ⟨T, s.memo⟩ = some (r, ⟨T, s'.memo⟩) := by
  have hpost := lenter_spec (instListGo_spec k hka c) hi hc hrun
  have hxs : Ext s.st T := hpost.2.1.ext.trans hx
  rw [instListEnter] at hrun ⊢
  simp only []
  rw [lbrCut_ext hxs hc d]
  split at hrun
  · rename_i hcut
    rw [if_pos hcut]
    cases hrun; rfl
  · rename_i hcut
    rw [if_neg hcut]
    exact hgo d s C r s' T hi hc hrun hx hT

/-- The replay of a binder's body: through `enter` below the saturation, as it is from there on. -/
theorem lbody_replay {useMemo : MemoPolicy} {As : Array Expr} {args : Array Handle} {k : Nat}
    (hka : k ≤ args.size) {c : Handle} (hgo : LGoReplayAt useMemo As args k c) {d : Nat} {s : WS}
    {C : Expr} {r : Handle} {s' : WS} {T : Store}
    (hi : RevInv As args (As.toList.take k) s) (hc : s.st.decodeE c = some C)
    (hrun : (if d < satLbr then instListEnter useMemo args k c (d + 1) s else some (c, s)) = some (r, s'))
    (hx : Ext s'.st T) (hT : T.WF) :
    (if d < satLbr then instListEnter useMemo args k c (d + 1) ⟨T, s.memo⟩ else some (c, ⟨T, s.memo⟩)) =
      some (r, ⟨T, s'.memo⟩) := by
  split at hrun
  · rename_i hdl
    rw [if_pos hdl]
    exact lenter_replay hka hgo hi hc hrun hx hT
  · rename_i hdl
    rw [if_neg hdl]
    cases hrun; rfl

/-- **`instListGo` replays**: from a well-formed extension of its final store, with the same memo at
the start, the walk answers the same; the store is left as it was and the memo ends as the first
walk's. -/
theorem instListGo_replay {useMemo : MemoPolicy} (hU : MemoStable useMemo) {As : Array Expr}
    {args : Array Handle} :
    ∀ k, k ≤ args.size → ∀ h, LGoReplayAt useMemo As args k h := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihk =>
  intro hka h
  induction h using Nat.strongRecOn with
  | _ h ihh =>
  intro d s E r s' T hi hd hrun hxT hT
  have hspec := instListGo_spec k hka h d s E r s' hi hd hrun
  have hxs : Ext s.st T := hspec.2.1.ext.trans hxT
  have hpres : (s.st.nodes[h]?).isSome = true := isSome_nodes_of_decodeE (by rw [hd]; rfl)
  have hUT : useMemo T h = useMemo s.st h := hU _ _ h hxs hpres
  rw [instListGo] at hrun ⊢
  cases E with
  | bvar i =>
    have hv := decodeE_bvar_inv hd
    rw [hxs.viewE? hv]
    simp only [hv] at hrun ⊢
    by_cases hb : i < d
    · rw [if_pos hb] at hrun ⊢
      cases hrun; rfl
    rw [if_neg hb] at hrun ⊢
    by_cases hj : i - d < k
    · have hlt : i - d < args.size := by omega
      rw [dif_pos hj, dif_pos hlt] at hrun ⊢
      have hw := hi.args.2 (i - d) hlt (by have := hi.args.1; omega)
      rw [lbrCut_ext hxs hw d]
      split at hrun
      · rename_i hc
        rw [if_pos hc]
        cases hrun; rfl
      · rename_i hc
        rw [if_neg hc]
        split at hrun
        · cases hrun
        · rename_i r₁ s₁ hr₁
          cases hrun
          have hrep := ihk (i - d) hj (by omega) args[i - d] d { s with memo := {} } _ _ _ T
            ⟨hi.wf, hi.args, MemoOK.empty _ _⟩ hw hr₁ hxT hT
          simp only [] at hrep ⊢
          rw [hrep]
    · rw [dif_neg hj] at hrun ⊢
      rw [WS.intern_memo hrun]
      exact WS.intern_replay s.memo hi.wf hrun hxT hT
  | fvar idx T' =>
    obtain ⟨_, ty, -, hv, -, -⟩ := decodeE_fvar_inv hd
    rw [hxs.viewE? hv]
    simp only [hv] at hrun ⊢
    cases hrun; rfl
  | sort u =>
    obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hd
    rw [hxs.viewE? hv]
    simp only [hv] at hrun ⊢
    cases hrun; rfl
  | const nm us =>
    obtain ⟨nh, ush, hv, -, -, -, -⟩ := decodeE_const_inv hd
    rw [hxs.viewE? hv]
    simp only [hv] at hrun ⊢
    cases hrun; rfl
  | lit l =>
    cases l with
    | natVal v =>
      have hv := decodeE_natLit_inv hd
      rw [hxs.viewE? hv]
      simp only [hv] at hrun ⊢
      cases hrun; rfl
    | strVal x =>
      obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hd
      rw [hxs.viewE? hv]
      simp only [hv] at hrun ⊢
      cases hrun; rfl
    | byteArrayVal b =>
      obtain ⟨w, hv⟩ := Ind.viewE_of_byteArrayVal hd
      rw [hxs.viewE? hv]
      simp only [hv] at hrun ⊢
      cases hrun; rfl
  | app F A =>
    obtain ⟨f, a, hv, hfl, hal, hf, ha⟩ := decodeE_app_inv hd
    rw [hxs.viewE? hv]
    simp only [hv, dif_pos hfl, dif_pos hal] at hrun ⊢
    refine withMemo_replay hUT ?_ hrun hxT
    intro r₀ s₀ hdesc hx₀T
    split at hdesc
    · cases hdesc
    rename_i f' s₁ hr₁
    obtain ⟨hi₁, hx₁, -⟩ := lenter_spec (instListGo_spec k hka f) hi hf hr₁
    split at hdesc
    · cases hdesc
    rename_i a' s₂ hr₂
    obtain ⟨hi₂, hx₂, -⟩ := lenter_spec (instListGo_spec k hka a) hi₁ (decodeE_ext hx₁.ext ha) hr₂
    have hx₂T : Ext s₂.st T := (WS.intern_ext' hi₂.wf hdesc).trans hx₀T
    have hx₁T : Ext s₁.st T := hx₂.ext.trans hx₂T
    try simp only []
    rw [lenter_replay hka (ihh f hfl) hi hf hr₁ hx₁T hT]
    try simp only []
    rw [lenter_replay hka (ihh a hal) hi₁ (decodeE_ext hx₁.ext ha) hr₂ hx₂T hT]
    try simp only []
    rw [WS.intern_memo hdesc]
    exact WS.intern_replay s₂.memo hi₂.wf hdesc hx₀T hT
  | lam TY B =>
    obtain ⟨ty, b, hv, htl, hbl, ht, hb⟩ := decodeE_lam_inv hd
    rw [hxs.viewE? hv]
    simp only [hv, dif_pos htl, dif_pos hbl] at hrun ⊢
    refine withMemo_replay hUT ?_ hrun hxT
    intro r₀ s₀ hdesc hx₀T
    split at hdesc
    · cases hdesc
    rename_i ty' s₁ hr₁
    obtain ⟨hi₁, hx₁, -⟩ := lenter_spec (instListGo_spec k hka ty) hi ht hr₁
    split at hdesc
    · cases hdesc
    rename_i b' s₂ hr₂
    obtain ⟨hi₂, hx₂, -⟩ := lbody_spec (instListGo_spec k hka b) hi₁
      (decodeE_ext hx₁.ext hb) hr₂
    have hx₂T : Ext s₂.st T := (WS.intern_ext' hi₂.wf hdesc).trans hx₀T
    have hx₁T : Ext s₁.st T := hx₂.ext.trans hx₂T
    try simp only []
    rw [lenter_replay hka (ihh ty htl) hi ht hr₁ hx₁T hT]
    try simp only []
    rw [lbody_replay hka (ihh b hbl) hi₁ (decodeE_ext hx₁.ext hb) hr₂ hx₂T hT]
    try simp only []
    rw [WS.intern_memo hdesc]
    exact WS.intern_replay s₂.memo hi₂.wf hdesc hx₀T hT
  | forallE TY B =>
    obtain ⟨ty, b, hv, htl, hbl, ht, hb⟩ := decodeE_forallE_inv hd
    rw [hxs.viewE? hv]
    simp only [hv, dif_pos htl, dif_pos hbl] at hrun ⊢
    refine withMemo_replay hUT ?_ hrun hxT
    intro r₀ s₀ hdesc hx₀T
    split at hdesc
    · cases hdesc
    rename_i ty' s₁ hr₁
    obtain ⟨hi₁, hx₁, -⟩ := lenter_spec (instListGo_spec k hka ty) hi ht hr₁
    split at hdesc
    · cases hdesc
    rename_i b' s₂ hr₂
    obtain ⟨hi₂, hx₂, -⟩ := lbody_spec (instListGo_spec k hka b) hi₁
      (decodeE_ext hx₁.ext hb) hr₂
    have hx₂T : Ext s₂.st T := (WS.intern_ext' hi₂.wf hdesc).trans hx₀T
    have hx₁T : Ext s₁.st T := hx₂.ext.trans hx₂T
    try simp only []
    rw [lenter_replay hka (ihh ty htl) hi ht hr₁ hx₁T hT]
    try simp only []
    rw [lbody_replay hka (ihh b hbl) hi₁ (decodeE_ext hx₁.ext hb) hr₂ hx₂T hT]
    try simp only []
    rw [WS.intern_memo hdesc]
    exact WS.intern_replay s₂.memo hi₂.wf hdesc hx₀T hT
  | letE TY X B =>
    obtain ⟨ty, x, b, hv, htl, hxl, hbl, ht, hxd, hb⟩ := decodeE_letE_inv hd
    rw [hxs.viewE? hv]
    simp only [hv, dif_pos htl, dif_pos hxl, dif_pos hbl] at hrun ⊢
    refine withMemo_replay hUT ?_ hrun hxT
    intro r₀ s₀ hdesc hx₀T
    split at hdesc
    · cases hdesc
    rename_i ty' s₁ hr₁
    obtain ⟨hi₁, hx₁, -⟩ := lenter_spec (instListGo_spec k hka ty) hi ht hr₁
    split at hdesc
    · cases hdesc
    rename_i x' s₂ hr₂
    obtain ⟨hi₂, hx₂, -⟩ := lenter_spec (instListGo_spec k hka x) hi₁
      (decodeE_ext hx₁.ext hxd) hr₂
    split at hdesc
    · cases hdesc
    rename_i b' s₃ hr₃
    have hx₁₂ := Kept.Grows.trans hx₁ hx₂
    obtain ⟨hi₃, hx₃, -⟩ := lbody_spec (instListGo_spec k hka b) hi₂
      (decodeE_ext hx₁₂.ext hb) hr₃
    have hx₃T : Ext s₃.st T := (WS.intern_ext' hi₃.wf hdesc).trans hx₀T
    have hx₂T : Ext s₂.st T := hx₃.ext.trans hx₃T
    have hx₁T : Ext s₁.st T := hx₂.ext.trans hx₂T
    try simp only []
    rw [lenter_replay hka (ihh ty htl) hi ht hr₁ hx₁T hT]
    try simp only []
    rw [lenter_replay hka (ihh x hxl) hi₁ (decodeE_ext hx₁.ext hxd) hr₂ hx₂T hT]
    try simp only []
    rw [lbody_replay hka (ihh b hbl) hi₂ (decodeE_ext hx₁₂.ext hb) hr₃ hx₃T hT]
    try simp only []
    rw [WS.intern_memo hdesc]
    exact WS.intern_replay s₃.memo hi₃.wf hdesc hx₀T hT
  | proj N i X =>
    obtain ⟨nh, eh, hv, -, hel, hn', he⟩ := decodeE_proj_inv hd
    rw [hxs.viewE? hv]
    simp only [hv, dif_pos hel] at hrun ⊢
    refine withMemo_replay hUT ?_ hrun hxT
    intro r₀ s₀ hdesc hx₀T
    split at hdesc
    · cases hdesc
    rename_i e' s₁ hr₁
    obtain ⟨hi₁, hx₁, -⟩ := lenter_spec (instListGo_spec k hka eh) hi he hr₁
    have hx₁T : Ext s₁.st T := (WS.intern_ext' hi₁.wf hdesc).trans hx₀T
    try simp only []
    rw [lenter_replay hka (ihh eh hel) hi he hr₁ hx₁T hT]
    try simp only []
    rw [WS.intern_memo hdesc]
    exact WS.intern_replay s₁.memo hi₁.wf hdesc hx₀T hT

/-- **`instListW` replays** (a fresh memo on both runs). With no argument the walk reads nothing,
so `e` need not decode then. -/
theorem instListW_replay {useMemo : MemoPolicy} (hU : MemoStable useMemo) {st st' T : Store}
    {e r : Handle} {args : Array Handle} {As : Array Expr} {d : Nat} (hwf : st.WF)
    (he : args.size = 0 ∨ (st.decodeE e).isSome = true) (ha : ArgsDec st args As)
    (hrun : instListW useMemo st e args d = some (r, st')) (hx : Ext st' T) (hT : T.WF) :
    instListW useMemo T e args d = some (r, T) := by
  unfold instListW at hrun ⊢
  split at hrun
  · rename_i h0
    rw [if_pos h0]
    cases hrun; rfl
  · rename_i h0
    rw [if_neg h0]
    have he' : (st.decodeE e).isSome = true := he.resolve_left h0
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp he'
    split at hrun
    · rename_i hcut
      cases hrun
      rw [lbrCut_ext hx hE d, if_pos hcut]
    · rename_i hcut
      split at hrun
      · rename_i hdl
        split at hrun
        · rename_i r₀ w hq
          cases hrun
          have hxs : Ext st T :=
            (instListGo_spec args.size (Nat.le_refl _) e d { st := st } E _ _
              ⟨hwf, ha, MemoOK.empty _ _⟩ hE hq).2.1.ext.trans hx
          rw [lbrCut_ext hxs hE d, if_neg hcut, if_pos hdl]
          have := instListGo_replay hU args.size (Nat.le_refl _) e d { st := st } E _ _ T
            ⟨hwf, ha, MemoOK.empty _ _⟩ hE hq hx hT
          simp only [] at this
          rw [this]
        · cases hrun
      · cases hrun

/-- The decoded arguments of a list of handles that all decode. -/
theorem argsDec_of_all {st : Store} {args : Array Handle}
    (h : ∀ x ∈ args.toList, (st.decodeE x).isSome = true) :
    ArgsDec st args (args.map fun x => (st.decodeE x).getD (.bvar 0)) := by
  refine ⟨(Array.size_map ..).symm, fun i hi hi' => ?_⟩
  rw [Array.getElem_map]
  have hm : args[i] ∈ args.toList := by simp
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (h _ hm)
  rw [hE]; rfl

section Tier

variable {σ : Type} [IndCtx σ]

def Replays {α : Type} (c : AM σ α) (s2 : σ) (a : α) : Prop :=
  ∀ s3 : σ, (IndCtx.store s2).Ext (IndCtx.store s3) → (IndCtx.store s3).WF →
    ∃ s3' : σ, c s3 = .ok (a, s3') ∧ IndCtx.store s3' = IndCtx.store s3

def RR {α : Type} (Pre : Store → Prop) (c : AM σ α) (Post : Store → α → Prop) : Prop :=
  ∀ (s s' : σ) (a : α), (IndCtx.store s).WF → Pre (IndCtx.store s) → c s = .ok (a, s') →
    (IndCtx.store s').WF ∧ (IndCtx.store s).Ext (IndCtx.store s') ∧ Post (IndCtx.store s') a ∧
      Replays c s' a

theorem bind_run {α β : Type} (x : AM σ α) (f : α → AM σ β) (s : σ) :
    (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl

theorem bind_ok' {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {b : β}
    (h : (x >>= f) s = .ok (b, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  rw [bind_run] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok p =>
    obtain ⟨a, s₁⟩ := p
    intro h
    exact ⟨a, s₁, rfl, h⟩

theorem bind_of_ok {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s₁ : σ} {a : α}
    (h : x s = .ok (a, s₁)) : (x >>= f) s = f a s₁ := by
  rw [bind_run, h]; rfl

theorem pure_ok' {α : Type} {a b : α} {s s' : σ} (h : (pure a : AM σ α) s = .ok (b, s')) :
    b = a ∧ s' = s := by
  have he : ((a, s) : α × σ) = (b, s') := Except.ok.inj h
  exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

theorem fail_ok' {α : Type} {e : Ind.CheckError} {s s' : σ} {a : α}
    (h : (fail e : AM σ α) s = .ok (a, s')) : False := nomatch h

theorem failDanglingE_ok' {α : Type} {s s' : σ} {a : α}
    (h : (failDanglingE : AM σ α) s = .ok (a, s')) : False := nomatch h

theorem failDanglingLs_ok' {α : Type} {s s' : σ} {a : α}
    (h : (failDanglingLs : AM σ α) s = .ok (a, s')) : False := nomatch h

theorem getStore_bind {α : Type} (k : Store → AM σ α) (s : σ) :
    ((getStore : AM σ Store) >>= k) s = k (IndCtx.store s) s := rfl

theorem setStore_bind {α : Type} (st : Store) (k : Unit → AM σ α) (s : σ) :
    ((Ind.setStore st : AM σ Unit) >>= k) s = k () (IndCtx.setStore s st) := rfl

/-! ### The rules of `RR` -/

theorem RR.bind {α β : Type} {Pre : Store → Prop} {Q : Store → α → Prop} {R : Store → β → Prop}
    {x : AM σ α} {f : α → AM σ β} (hx : RR Pre x Q) (hf : ∀ a, RR (fun st => Q st a) (f a) R) :
    RR Pre (x >>= f) R := by
  intro s s' b hwf hpre hrun
  obtain ⟨a, s₁, h1, h2⟩ := bind_ok' hrun
  obtain ⟨hwf₁, hx₁, hq₁, hrep₁⟩ := hx s s₁ a hwf hpre h1
  obtain ⟨hwf₂, hx₂, hr₂, hrep₂⟩ := hf a s₁ s' b hwf₁ hq₁ h2
  refine ⟨hwf₂, hx₁.trans hx₂, hr₂, fun s3 hx3 hwf3 => ?_⟩
  obtain ⟨s3', e1, e1s⟩ := hrep₁ s3 (hx₂.trans hx3) hwf3
  obtain ⟨s3'', e2, e2s⟩ := hrep₂ s3' (by rw [e1s]; exact hx3) (by rw [e1s]; exact hwf3)
  exact ⟨s3'', by rw [bind_of_ok e1, e2], e2s.trans e1s⟩

theorem RR.pure {α : Type} {Pre : Store → Prop} {R : Store → α → Prop} {a : α}
    (h : ∀ st, Pre st → R st a) : RR Pre (Pure.pure a : AM σ α) R := by
  intro s s' b hwf hpre hrun
  obtain ⟨rfl, rfl⟩ := pure_ok' hrun
  exact ⟨hwf, Ext.refl _, h _ hpre, fun s3 _ _ => ⟨s3, rfl, rfl⟩⟩

theorem RR.fail {α : Type} {Pre : Store → Prop} {R : Store → α → Prop} (e : Ind.CheckError) :
    RR Pre (Ind.fail e : AM σ α) R := by
  intro s s' b _ _ hrun
  exact absurd hrun (fun hc => fail_ok' hc)

theorem RR.mono {α : Type} {Pre Pre' : Store → Prop} {Q Q' : Store → α → Prop} {c : AM σ α}
    (h : RR Pre c Q) (hp : ∀ st, st.WF → Pre' st → Pre st)
    (hq : ∀ st a, st.WF → Q st a → Q' st a) : RR Pre' c Q' := by
  intro s s' a hwf hpre hrun
  obtain ⟨h1, h2, h3, h4⟩ := h s s' a hwf (hp _ hwf hpre) hrun
  exact ⟨h1, h2, hq _ _ h1 h3, h4⟩

/-- A fact kept by every extension of the store is kept by a run. -/
theorem RR.frame {α : Type} {Pre : Store → Prop} {c : AM σ α} {Q : Store → α → Prop}
    (F : Store → Prop) (hF : ∀ st st', Ext st st' → F st → F st') (h : RR Pre c Q) :
    RR (fun st => Pre st ∧ F st) c (fun st a => Q st a ∧ F st) := by
  intro s s' a hwf ⟨hpre, hf⟩ hrun
  obtain ⟨h1, h2, h3, h4⟩ := h s s' a hwf hpre hrun
  exact ⟨h1, h2, ⟨h3, hF _ _ h2 hf⟩, h4⟩

/-! ### The readers -/

/-- the kind tag of an expression node (`Ind.tagOf`'s answer). -/
def tagN : NodeE → ETag
  | .bvar _ => .bvar
  | .fvar _ _ => .fvar
  | .sort _ => .sort
  | .const _ _ => .const
  | .app _ _ => .app
  | .lam _ _ => .lam
  | .forallE _ _ => .forallE
  | .letE _ _ _ => .letE
  | .natLit _ => .lit
  | .strLit _ => .lit
  | .proj _ _ _ => .proj

theorem tagOf_RR (Pre : Store → Prop) (h : Handle) :
    RR Pre (tagOf (σ := σ) h) (fun st _ => Pre st ∧ ∃ w, st.viewE? h = some w) := by
  intro s s' t hwf hpre hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none =>
    unfold tagOf at hrun
    rw [getStore_bind, hv] at hrun
    exact absurd hrun (fun hc => failDanglingE_ok' hc)
  | some w =>
    have key : ∀ s0 : σ, (IndCtx.store s0).viewE? h = some w → tagOf h s0 = .ok (tagN w, s0) := by
      intro s0 hv0
      unfold tagOf
      rw [getStore_bind, hv0]
      cases w <;> rfl
    rw [key s hv] at hrun
    cases hrun
    exact ⟨hwf, Ext.refl _, ⟨hpre, w, hv⟩, fun s3 hx3 _ => ⟨s3, key s3 (hx3.viewE? hv), rfl⟩⟩

theorem viewApp_RR (Pre : Store → Prop) (h : Handle) :
    RR (fun st => Pre st ∧ ∃ w, st.viewE? h = some w) (viewApp (σ := σ) h)
      (fun st o => Pre st ∧ ∀ f a, o = some (f, a) → st.viewE? h = some (.app f a)) := by
  intro s s' o hwf ⟨hpre, w, hv⟩ hrun
  have key : ∀ s0 : σ, (IndCtx.store s0).viewE? h = some w →
      viewApp h s0 = .ok ((match w with | .app f a => some (f, a) | _ => none), s0) := by
    intro s0 hv0
    unfold viewApp
    rw [getStore_bind, hv0]
    cases w <;> rfl
  rw [key s hv] at hrun
  cases hrun
  refine ⟨hwf, Ext.refl _, ⟨hpre, fun f a hfa => ?_⟩, fun s3 hx3 _ => ⟨s3, key s3 (hx3.viewE? hv), rfl⟩⟩
  cases w <;> (cases hfa; try exact hv)

theorem viewBind_RR (Pre : Store → Prop) (h : Handle) :
    RR (fun st => Pre st ∧ ∃ w, st.viewE? h = some w) (viewBind (σ := σ) h) (fun st _ => Pre st) := by
  intro s s' o hwf ⟨hpre, w, hv⟩ hrun
  have key : ∀ s0 : σ, (IndCtx.store s0).viewE? h = some w →
      viewBind h s0 = .ok ((match w with
        | .lam t b => some (t, b) | .forallE t b => some (t, b) | _ => none), s0) := by
    intro s0 hv0
    unfold viewBind
    rw [getStore_bind, hv0]
    cases w <;> rfl
  rw [key s hv] at hrun
  cases hrun
  exact ⟨hwf, Ext.refl _, hpre, fun s3 hx3 _ => ⟨s3, key s3 (hx3.viewE? hv), rfl⟩⟩

theorem viewConst_RR (Pre : Store → Prop) (h : Handle) :
    RR (fun st => Pre st ∧ ∃ w, st.viewE? h = some w) (viewConst (σ := σ) h) (fun st _ => Pre st) := by
  intro s s' o hwf ⟨hpre, w, hv⟩ hrun
  have key : ∀ s0 : σ, (IndCtx.store s0).viewE? h = some w →
      viewConst h s0 = .ok ((match w with | .const n us => some (n, us) | _ => none), s0) := by
    intro s0 hv0
    unfold viewConst
    rw [getStore_bind, hv0]
    cases w <;> rfl
  rw [key s hv] at hrun
  cases hrun
  exact ⟨hwf, Ext.refl _, hpre, fun s3 hx3 _ => ⟨s3, key s3 (hx3.viewE? hv), rfl⟩⟩

theorem viewLs_RR (Pre : Store → Prop) (h : Handle) :
    RR Pre (viewLs (σ := σ) h) (fun st _ => Pre st) := by
  intro s s' r hwf hpre hrun
  cases hv : (IndCtx.store s).viewLs? h with
  | none =>
    unfold viewLs at hrun
    rw [getStore_bind, hv] at hrun
    exact absurd hrun (fun hc => failDanglingLs_ok' hc)
  | some w =>
    have key : ∀ s0 : σ, (IndCtx.store s0).viewLs? h = some w → viewLs h s0 = .ok (w, s0) := by
      intro s0 hv0
      unfold viewLs
      rw [getStore_bind, hv0]
      rfl
    rw [key s hv] at hrun
    cases hrun
    exact ⟨hwf, Ext.refl _, hpre, fun s3 hx3 _ => ⟨s3, key s3 (hx3.viewLs? hv), rfl⟩⟩

/-! ### The spine walks -/

theorem getAppFn_RR : ∀ (fuel : Nat) (Pre : Store → Prop) (h : Handle),
    RR Pre (getAppFn (σ := σ) fuel h) (fun st _ => Pre st) := by
  intro fuel
  induction fuel with
  | zero => intro Pre h; rw [getAppFn]; exact RR.fail _
  | succ fuel ih =>
    intro Pre h
    rw [getAppFn]
    refine RR.bind (tagOf_RR Pre h) (fun t => ?_)
    split
    · refine RR.bind (viewApp_RR Pre h) (fun o => ?_)
      rcases o with _ | ⟨f, a⟩
      · exact RR.fail _
      · exact (ih _ f).mono (fun _ _ hp => hp) (fun _ _ _ hp => hp.1)
    · exact RR.pure (fun _ hp => hp.1)

/-- An argument of an application node of a well-formed store decodes. -/
theorem decodeE_app_kids {st : Store} (hwf : st.WF) {h f a : Handle}
    (hv : st.viewE? h = some (.app f a)) :
    (st.decodeE f).isSome = true ∧ (st.decodeE a).isSome = true := by
  have hd : (st.decodeE h).isSome = true := hwf.decodes_of_node (node?_of_viewE hv)
  rw [decodeE_of_view hwf hv] at hd
  simp only [opt2_isSome, Bool.and_eq_true] at hd
  exact hd

theorem getAppArgs_RR : ∀ (fuel : Nat) (Pre : Store → Prop) (h : Handle),
    RR Pre (getAppArgs (σ := σ) fuel h)
      (fun st r => Pre st ∧ ∀ x ∈ r, (st.decodeE x).isSome = true) := by
  intro fuel
  induction fuel with
  | zero => intro Pre h; rw [getAppArgs]; exact RR.fail _
  | succ fuel ih =>
    intro Pre h
    rw [getAppArgs]
    refine RR.bind (tagOf_RR Pre h) (fun t => ?_)
    split
    · refine RR.bind (viewApp_RR Pre h) (fun o => ?_)
      rcases o with _ | ⟨f, a⟩
      · exact RR.fail _
      · refine RR.bind (ih (fun st => Pre st ∧ (st.decodeE a).isSome = true) f) (fun as => ?_)
          |>.mono (fun st hwf hp => ?_) (fun _ _ _ hq => hq)
        · exact RR.pure (fun st hp => ⟨hp.1.1, fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · exact hp.2 x hx
            · rw [List.mem_singleton.mp hx]; exact hp.1.2⟩)
        · exact ⟨hp.1, (decodeE_app_kids hwf (hp.2 f a rfl)).2⟩
    · exact RR.pure (fun _ hp => ⟨hp.1, fun x hx => nomatch hx⟩)

theorem stripPis_RR : ∀ (k : Nat) (Pre : Store → Prop) (h : Handle),
    RR Pre (stripPis (σ := σ) k h) (fun st _ => Pre st) := by
  intro k
  induction k with
  | zero => intro Pre h; rw [stripPis]; exact RR.pure (fun _ hp => hp)
  | succ k ih =>
    intro Pre h
    rw [stripPis]
    refine RR.bind (tagOf_RR Pre h) (fun t => ?_)
    split
    · refine RR.bind (viewBind_RR Pre h) (fun o => ?_)
      rcases o with _ | ⟨ty, b⟩
      · exact RR.fail _
      · refine RR.bind (ih Pre b) (fun o2 => ?_)
        rcases o2 with _ | q
        · exact RR.pure (fun _ hp => hp)
        · exact RR.pure (fun _ hp => hp)
    · exact RR.pure (fun _ hp => hp.1)

/-- `mapM` of a step that replays, over a list whose members all meet the step's precondition. -/
theorem mapM_RR {α β : Type} (f : α → AM σ β) (P : Store → α → Prop)
    (hP : ∀ st st' a, Ext st st' → P st a → P st' a)
    (hf : ∀ a, RR (fun st => P st a) (f a) (fun _ _ => True)) :
    ∀ as : List α, RR (fun st => ∀ a ∈ as, P st a) (as.mapM f) (fun _ _ => True) := by
  intro as
  induction as with
  | nil => rw [List.mapM_nil]; exact RR.pure (fun _ _ => trivial)
  | cons a as ih =>
    rw [List.mapM_cons]
    have hF : ∀ st st' : Store, Ext st st' → (∀ b ∈ as, P st b) → (∀ b ∈ as, P st' b) :=
      fun st st' hx h b hb => hP st st' b hx (h b hb)
    refine RR.bind ((RR.frame _ hF (hf a)).mono
      (fun _ _ hp => ⟨hp a (List.mem_cons_self ..), fun b hb => hp b (List.mem_cons_of_mem _ hb)⟩)
      (fun _ _ _ hq => hq)) (fun b => ?_)
    refine RR.bind (ih.mono (fun _ _ hp => hp.2) (fun _ _ _ hq => hq)) (fun bs => ?_)
    exact RR.pure (fun _ _ => trivial)

/-! ### The walk context of a block (`blockNestCtx`) -/

/-- Every handle of a list decodes as an expression. -/
def DecL (st : Store) (L : List Handle) : Prop := ∀ x ∈ L, (st.decodeE x).isSome = true

theorem DecL.ext {st st' : Store} (hx : Ext st st') {L : List Handle} (h : DecL st L) : DecL st' L :=
  fun x hm => isSome_decodeE_ext hx (h x hm)

/-- Every former's type decodes. -/
def FmDec (st : Store) (fs : List CValH) : Prop := ∀ cv ∈ fs, (st.decodeE cv.type).isSome = true

theorem FmDec.ext {st st' : Store} (hx : Ext st st') {fs : List CValH} (h : FmDec st fs) :
    FmDec st' fs :=
  fun cv hm => isSome_decodeE_ext hx (h cv hm)

/-- Every handle of a list decodes as a name. -/
def NmDec (st : Store) (L : List Handle) : Prop := ∀ x ∈ L, (st.decodeN x).isSome = true

theorem NmDec.ext {st st' : Store} (hx : Ext st st') {L : List Handle} (h : NmDec st L) :
    NmDec st' L :=
  fun x hm => isSome_decodeN_ext hx (h x hm)

theorem view_RR (Pre : Store → Prop) (h : Handle) :
    RR Pre (view (σ := σ) h) (fun st v => Pre st ∧ st.viewE? h = some v) := by
  intro s s' v hwf hpre hrun
  cases hv : (IndCtx.store s).viewE? h with
  | none =>
    unfold view at hrun
    rw [getStore_bind, hv] at hrun
    exact absurd hrun (fun hc => fail_ok' hc)
  | some w =>
    have key : ∀ s0 : σ, (IndCtx.store s0).viewE? h = some w → view h s0 = .ok (w, s0) := by
      intro s0 hv0
      unfold view
      rw [getStore_bind, hv0]
      rfl
    rw [key s hv] at hrun
    cases hrun
    exact ⟨hwf, Ext.refl _, ⟨hpre, hv⟩, fun s3 hx3 _ => ⟨s3, key s3 (hx3.viewE? hv), rfl⟩⟩

theorem unwrapOr_RR {α : Type} (Pre : Store → Prop) (o : Option α) (e : Ind.CheckError) :
    RR Pre (unwrapOr (σ := σ) o e) (fun st a => Pre st ∧ o = some a) := by
  cases o with
  | none => exact RR.fail _
  | some a => exact RR.pure (fun _ hp => ⟨hp, rfl⟩)

/-- The children of a `forallE` node of a well-formed store decode. -/
theorem decodeE_forallE_kids {st : Store} (hwf : st.WF) {h ty b : Handle}
    (hv : st.viewE? h = some (.forallE ty b)) :
    (st.decodeE ty).isSome = true ∧ (st.decodeE b).isSome = true := by
  have hd : (st.decodeE h).isSome = true := hwf.decodes_of_node (node?_of_viewE hv)
  rw [decodeE_of_view hwf hv] at hd
  simp only [opt2_isSome, Bool.and_eq_true] at hd
  exact hd

theorem viewBind_RR' (Pre : Store → Prop) (h : Handle) :
    RR (fun st => Pre st ∧ ∃ w, st.viewE? h = some w) (viewBind (σ := σ) h)
      (fun st o => Pre st ∧ ∀ t b, o = some (t, b) →
        (st.viewE? h = some (.lam t b) ∨ st.viewE? h = some (.forallE t b))) := by
  intro s s' o hwf ⟨hpre, w, hv⟩ hrun
  have key : ∀ s0 : σ, (IndCtx.store s0).viewE? h = some w →
      viewBind h s0 = .ok ((match w with
        | .lam t b => some (t, b) | .forallE t b => some (t, b) | _ => none), s0) := by
    intro s0 hv0
    unfold viewBind
    rw [getStore_bind, hv0]
    cases w <;> rfl
  rw [key s hv] at hrun
  cases hrun
  refine ⟨hwf, Ext.refl _, ⟨hpre, fun t b htb => ?_⟩, fun s3 hx3 _ => ⟨s3, key s3 (hx3.viewE? hv), rfl⟩⟩
  cases w <;> (cases htb <;> first | exact Or.inl hv | exact Or.inr hv)

/-- The body of a binder node of a well-formed store decodes. -/
theorem decodeE_bind_body {st : Store} (hwf : st.WF) {h ty b : Handle}
    (hv : st.viewE? h = some (.lam ty b) ∨ st.viewE? h = some (.forallE ty b)) :
    (st.decodeE b).isSome = true := by
  rcases hv with hv | hv
  · have hd : (st.decodeE h).isSome = true := hwf.decodes_of_node (node?_of_viewE hv)
    rw [decodeE_of_view hwf hv] at hd
    simp only [opt2_isSome, Bool.and_eq_true] at hd
    exact hd.2
  · exact (decodeE_forallE_kids hwf hv).2

variable (hset : ∀ (s : σ) (st : Store), IndCtx.store (IndCtx.setStore s st) = st)
include hset

theorem intern_RR (v : Node) :
    RR (fun st => st.KidsOK v) (Ind.intern (σ := σ) v) (fun st h => st.node? h = some v) := by
  intro s s' h hwf hk hrun
  cases hi : (IndCtx.store s).intern v with
  | none =>
    unfold Ind.intern at hrun
    rw [getStore_bind, hi] at hrun
    exact absurd hrun (fun hc => fail_ok' hc)
  | some p =>
    obtain ⟨h₀, st'⟩ := p
    have key : ∀ s0 : σ, (IndCtx.store s0).intern v = some (h₀, st') →
        Ind.intern v s0 = .ok (h₀, IndCtx.setStore s0 st') := by
      intro s0 hi0
      unfold Ind.intern
      rw [getStore_bind, hi0]
      rfl
    rw [key s hi] at hrun
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Except.ok.inj hrun)
    subst e1 e2
    obtain ⟨hwf', hx, hn, -⟩ := intern_spec hwf hk hi
    refine ⟨by rw [hset]; exact hwf', by rw [hset]; exact hx, by rw [hset]; exact hn,
      fun s3 hx3 hwf3 => ?_⟩
    rw [hset] at hx3
    have hi3 := intern_replay_st hwf hi hx3 hwf3
    have key3 : Ind.intern v s3 = .ok (h₀, IndCtx.setStore s3 (IndCtx.store s3)) := by
      unfold Ind.intern
      rw [getStore_bind, hi3]
      rfl
    exact ⟨_, key3, hset _ _⟩

theorem zeroLevel_RR :
    RR (fun _ => True) (zeroLevel (σ := σ)) (fun st z => (st.decodeL z).isSome = true) := by
  exact (intern_RR hset (.l .zero)).mono (fun _ _ _ => trivial)
    (fun _ _ hwf hn => hwf.decodes_of_node hn)

theorem internSortE_RR (u : Handle) :
    RR (fun st => (st.decodeL u).isSome = true) (internSortE (σ := σ) u)
      (fun st r => (st.decodeE r).isSome = true) := by
  refine (intern_RR hset (.e (.sort u))).mono (fun _ _ hu => ?_)
    (fun _ _ hwf hn => hwf.decodes_of_node hn)
  simp only [Store.KidsOK, hu]

theorem instantiate1Fast_RR (fuel : Nat) (e v : Handle) (d : Nat) :
    RR (fun st => (st.decodeE e).isSome = true ∧ (st.decodeE v).isSome = true)
      (instantiate1Fast (σ := σ) fuel e v d) (fun st r => (st.decodeE r).isSome = true) := by
  intro s s' r hwf ⟨he, hv⟩ hrun
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp he
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp hv
  cases hq : inst1W (IndCtx.store s) e v d with
  | none =>
    unfold instantiate1Fast runStoreW at hrun
    rw [getStore_bind] at hrun
    dsimp only at hrun
    rw [hq] at hrun
    exact absurd hrun (fun hc => fail_ok' hc)
  | some p =>
    obtain ⟨r₀, st'⟩ := p
    have key : ∀ (s0 : σ) (st0 : Store), inst1W (IndCtx.store s0) e v d = some (r₀, st0) →
        instantiate1Fast fuel e v d s0 = .ok (r₀, IndCtx.setStore s0 st0) := by
      intro s0 st0 hq0
      unfold instantiate1Fast runStoreW
      rw [getStore_bind]
      dsimp only
      rw [hq0]
      rfl
    rw [key s st' hq] at hrun
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Except.ok.inj hrun)
    subst e1 e2
    obtain ⟨hwf', hg, hr⟩ := inst1W_spec hwf hE hV hq
    refine ⟨by rw [hset]; exact hwf', by rw [hset]; exact hg.ext, by show (_ = true); rw [hset, hr]; rfl,
      fun s3 hx3 hwf3 => ?_⟩
    rw [hset] at hx3
    have hq3 := inst1W_replay hwf hE hV hq hx3 hwf3
    exact ⟨_, key s3 _ hq3, hset _ _⟩

/-- `Expr.dropVars` (`exprDropVars`) replays. -/
theorem exprDropVars_RR : ∀ (n : Nat) (e : Handle),
    RR (fun st => (st.decodeE e).isSome = true) (exprDropVars (σ := σ) n e)
      (fun st r => (st.decodeE r).isSome = true) := by
  intro n
  induction n with
  | zero => intro e; rw [exprDropVars]; exact RR.pure (fun _ hp => hp)
  | succ n ih =>
    intro e
    rw [exprDropVars]
    have hF : ∀ st st' : Store, Ext st st' → (st.decodeE e).isSome = true →
        (st'.decodeE e).isSome = true := fun _ _ hx hd => isSome_decodeE_ext hx hd
    refine RR.bind ((RR.frame _ hF (zeroLevel_RR hset)).mono
      (fun _ _ hp => ⟨trivial, hp⟩) (fun _ _ _ hq => hq)) (fun z => ?_)
    refine RR.bind (RR.frame _ hF (internSortE_RR hset z)) (fun s0 => ?_)
    refine RR.bind ((instantiate1Fast_RR hset coreWalkFuel e s0 0).mono
      (fun _ _ hp => ⟨hp.2, hp.1⟩) (fun _ _ _ hq => hq)) (fun e' => ?_)
    exact ih e'

/-- `recFire` replays. -/
theorem recFire_RR (p : Ind.BlockShape) (rc : Ind.RecShape) :
    RR (fun _ => True) (Ind.recFire (σ := σ) p rc) (fun _ _ => True) := by
  unfold Ind.recFire
  split
  · exact RR.pure (fun _ _ => trivial)
  refine RR.bind (stripPis_RR rc.mI (fun _ => True) rc.cvR.type) (fun o => ?_)
  rcases o with _ | q
  · exact RR.pure (fun _ _ => trivial)
  refine RR.bind (tagOf_RR (fun _ => True) q.2) (fun t => ?_)
  split
  · refine RR.bind (viewBind_RR (fun _ => True) q.2) (fun o2 => ?_)
    rcases o2 with _ | ⟨dom, b⟩
    · exact RR.fail _
    refine RR.bind (getAppFn_RR coreWalkFuel (fun _ => True) dom) (fun hd => ?_)
    refine RR.bind (tagOf_RR (fun _ => True) hd) (fun t2 => ?_)
    split
    · refine RR.bind (viewConst_RR (fun _ => True) hd) (fun o3 => ?_)
      rcases o3 with _ | ⟨n, us⟩
      · exact RR.fail _
      refine RR.bind (viewLs_RR (fun _ => True) us) (fun lvls => ?_)
      refine RR.bind (getAppArgs_RR coreWalkFuel (fun _ => True) dom) (fun args => ?_)
      refine RR.bind ((mapM_RR (exprDropVars (rc.mI - rc.rP))
        (fun st x => (st.decodeE x).isSome = true) (fun _ _ _ hx hd => isSome_decodeE_ext hx hd)
        (fun x => (exprDropVars_RR hset _ x).mono (fun _ _ hp => hp) (fun _ _ _ _ => trivial))
        (args.take (args.length - (rc.mI - rc.rP)))).mono
          (fun _ _ hp => fun x hx => hp.2 x (List.mem_of_mem_take hx)) (fun _ _ _ hq => hq))
        (fun ps => ?_)
      exact RR.pure (fun _ _ => trivial)
    · exact RR.pure (fun _ _ => trivial)
  · exact RR.pure (fun _ _ => trivial)

/-- `blockRecs` replays, for every list of recursor records. -/
theorem blockRecs_RR (p : Ind.BlockShape) : ∀ rcs : List Ind.RecShape,
    RR (fun _ => True) (Ind.blockRecs (σ := σ) p rcs) (fun _ _ => True) := by
  intro rcs
  induction rcs with
  | nil => rw [Ind.blockRecs]; exact RR.pure (fun _ _ => trivial)
  | cons rc rest ih =>
    rw [Ind.blockRecs]
    refine RR.bind (recFire_RR hset p rc) (fun f => ?_)
    refine RR.bind ih (fun rs => ?_)
    exact RR.pure (fun _ _ => trivial)

theorem internFVarE_RR (i : Nat) (ty : Handle) :
    RR (fun st => (st.decodeE ty).isSome = true) (internFVarE (σ := σ) i ty)
      (fun st r => (st.decodeE r).isSome = true) := by
  by_cases hk : i < 2 ^ 29
  · rw [_root_.ConLecheX86.Link.Ind.internFVarE_eq hk]
    refine (intern_RR hset (.e (.fvar i ty))).mono (fun _ _ hu => ?_)
      (fun _ _ hwf hn => hwf.decodes_of_node hn)
    simp only [Store.KidsOK, hu]
  · intro s s' h _ _ hrun
    unfold Ind.internFVarE at hrun
    have : (IndCtx.store s).mkFVar i ty = none := by unfold Store.mkFVar; rw [if_neg hk]
    rw [getStore_bind, this] at hrun
    exact absurd hrun (fun hc => fail_ok' hc)

/-- M3a's list walk on the state (`instantiateListFastSh`, memo policy `memoNever`). -/
theorem instantiateListFastSh_RR (fuel : Nat) (e : Handle) (vs : Array Handle) (d : Nat) :
    RR (fun st => (vs.size = 0 ∨ (st.decodeE e).isSome = true) ∧ DecL st vs.toList)
      (instantiateListFastSh (σ := σ) fuel e vs d)
      (fun st r => (vs.size = 0 ∧ r = e) ∨ (st.decodeE r).isSome = true) := by
  intro s s' r hwf ⟨he, hvs⟩ hrun
  have hrev : DecL (IndCtx.store s) vs.reverse.toList := by
    intro x hx
    rw [Array.toList_reverse, List.mem_reverse] at hx
    exact hvs x hx
  have ha := argsDec_of_all hrev
  have he' : vs.reverse.size = 0 ∨ ((IndCtx.store s).decodeE e).isSome = true := by
    rw [Array.size_reverse]; exact he
  cases hq : instListW memoNever (IndCtx.store s) e vs.reverse d with
  | none =>
    unfold instantiateListFastSh runStoreW at hrun
    rw [getStore_bind] at hrun
    dsimp only at hrun
    rw [hq] at hrun
    exact absurd hrun (fun hc => fail_ok' hc)
  | some p =>
    obtain ⟨r₀, st'⟩ := p
    have key : ∀ (s0 : σ) (st0 : Store), instListW memoNever (IndCtx.store s0) e vs.reverse d =
        some (r₀, st0) → instantiateListFastSh fuel e vs d s0 = .ok (r₀, IndCtx.setStore s0 st0) := by
      intro s0 st0 hq0
      unfold instantiateListFastSh runStoreW
      rw [getStore_bind]
      dsimp only
      rw [hq0]
      rfl
    rw [key s st' hq] at hrun
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Except.ok.inj hrun)
    subst e1 e2
    have hpost : st'.WF ∧ Ext (IndCtx.store s) st' ∧
        ((vs.size = 0 ∧ r₀ = e) ∨ (st'.decodeE r₀).isSome = true) := by
      by_cases h0 : vs.size = 0
      · have h0' : vs.reverse.size = 0 := by rw [Array.size_reverse]; exact h0
        unfold instListW at hq
        rw [if_pos h0'] at hq
        cases hq
        exact ⟨hwf, Ext.refl _, Or.inl ⟨h0, rfl⟩⟩
      · obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (he.resolve_left h0)
        obtain ⟨hwf', hg, hr⟩ := instListW_spec hwf hE ha hq
        exact ⟨hwf', hg.ext, Or.inr (by rw [hr]; rfl)⟩
    obtain ⟨hwf', hx', hr'⟩ := hpost
    refine ⟨by rw [hset]; exact hwf', by rw [hset]; exact hx', by rw [hset]; exact hr',
      fun s3 hx3 hwf3 => ?_⟩
    rw [hset] at hx3
    have hq3 := instListW_replay memoNever_stable hwf he' ha hq hx3 hwf3
    exact ⟨_, key s3 _ hq3, hset _ _⟩

theorem openPisRawGoSh_RR : ∀ (n : Nat) (acc : Array Handle) (h : Handle) (i : Nat),
    RR (fun st => DecL st acc.toList) (openPisRawGoSh (σ := σ) acc n h i)
      (fun st o => ∀ fvs acc' e, o = some (fvs, acc', e) →
        DecL st fvs ∧ DecL st acc'.toList ∧ ((st.decodeE e).isSome = true ∨ (e = h ∧ acc' = acc))) := by
  intro n
  induction n with
  | zero =>
    intro acc h i
    rw [openPisRawGoSh]
    exact RR.pure (fun st hp fvs acc' e he => by
      cases he
      exact ⟨(fun x hx => nomatch hx), hp, Or.inr ⟨rfl, rfl⟩⟩)
  | succ n ih =>
    intro acc h i
    rw [openPisRawGoSh]
    refine RR.bind (tagOf_RR _ h) (fun t => ?_)
    split
    · refine RR.bind ((view_RR _ h).mono (fun _ _ hp => hp.1) (fun _ _ _ hq => hq)) (fun w => ?_)
      cases w with
      | forallE dom body =>
        refine RR.mono (Pre := fun st => DecL st acc.toList ∧ (st.decodeE dom).isSome = true ∧
          (st.decodeE body).isSome = true) ?_ (fun st hwf hp =>
            ⟨hp.1, (decodeE_forallE_kids hwf hp.2).1, (decodeE_forallE_kids hwf hp.2).2⟩)
          (fun _ _ _ hq => hq)
        have hFb : ∀ st st' : Store, Ext st st' →
            (DecL st acc.toList ∧ (st.decodeE body).isSome = true) →
            (DecL st' acc.toList ∧ (st'.decodeE body).isSome = true) :=
          fun _ _ hx hp => ⟨hp.1.ext hx, isSome_decodeE_ext hx hp.2⟩
        have hFd : ∀ st st' : Store, Ext st st' →
            ((DecL st acc.toList ∧ (st.decodeE body).isSome = true) ∧ (st.decodeE dom).isSome = true) →
            ((DecL st' acc.toList ∧ (st'.decodeE body).isSome = true) ∧ (st'.decodeE dom).isSome = true) :=
          fun _ _ hx hp => ⟨hFb _ _ hx hp.1, isSome_decodeE_ext hx hp.2⟩
        refine RR.bind ((RR.frame _ hFd (instantiateListFastSh_RR hset coreWalkFuel dom acc 0)).mono
          (fun _ _ hp => ⟨⟨Or.inr hp.2.1, hp.1⟩, ⟨hp.1, hp.2.2⟩, hp.2.1⟩) (fun _ _ _ hq => hq))
          (fun dd => ?_)
        refine RR.bind ((RR.frame _ hFb (internFVarE_RR hset i dd)).mono
          (fun _ _ hp => ⟨?_, hp.2.1⟩) (fun _ _ _ hq => hq)) (fun fv => ?_)
        · rcases hp.1 with ⟨-, hdd⟩ | hd
          · rw [hdd]; exact hp.2.2
          · exact hd
        have hFf : ∀ st st' : Store, Ext st st' →
            ((st.decodeE fv).isSome = true ∧ (st.decodeE body).isSome = true) →
            ((st'.decodeE fv).isSome = true ∧ (st'.decodeE body).isSome = true) :=
          fun _ _ hx hp => ⟨isSome_decodeE_ext hx hp.1, isSome_decodeE_ext hx hp.2⟩
        refine RR.bind ((RR.frame _ hFf (ih (acc.push fv) body (i + 1))).mono
          (fun _ _ hp => ⟨fun x hx => ?_, hp.1, hp.2.2⟩) (fun _ _ _ hq => hq)) (fun o => ?_)
        · rw [Array.toList_push, List.mem_append] at hx
          rcases hx with hx | hx
          · exact hp.2.1 x hx
          · rw [List.mem_singleton.mp hx]; exact hp.1
        rcases o with _ | ⟨fvs, acc', e⟩
        · exact RR.pure (fun _ _ _ _ _ he => nomatch he)
        · refine RR.pure (fun st hp fvs₁ acc₁ e₁ he => ?_)
          simp only [Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          obtain ⟨hfvs, hacc, he⟩ := hp.1 fvs acc' e rfl
          refine ⟨fun x hx => ?_, hacc, Or.inl ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact hp.2.1
            · exact hfvs x hx
          · rcases he with he | ⟨rfl, -⟩
            · exact he
            · exact hp.2.2
      | _ => exact RR.pure (fun _ _ _ _ _ he => nomatch he)
    · exact RR.pure (fun _ _ _ _ _ he => nomatch he)

/-- con-ron `openPisAtFvarsF` replays; its fvars decode. -/
theorem openPisAtFvarsF_RR (n : Nat) (e : Handle) (i : Nat) :
    RR (fun _ => True) (openPisAtFvarsF (σ := σ) n e i)
      (fun st o => ∀ fvs r, o = some (fvs, r) → DecL st fvs) := by
  unfold openPisAtFvarsF
  refine RR.bind ((openPisRawGoSh_RR hset n #[] e i).mono (fun _ _ _ => fun x hx => nomatch hx)
    (fun _ _ _ hq => hq)) (fun o => ?_)
  rcases o with _ | ⟨fvs, acc, r⟩
  · exact RR.pure (fun _ _ _ _ he => nomatch he)
  · obtain hq := fun st (hp : ∀ fvs' acc' e', some (fvs, acc, r) = some (fvs', acc', e') →
        DecL st fvs' ∧ DecL st acc'.toList ∧ ((st.decodeE e').isSome = true ∨ (e' = e ∧ acc' = #[]))) =>
      hp fvs acc r rfl
    have hF : ∀ st st' : Store, Ext st st' → DecL st fvs → DecL st' fvs := fun _ _ hx hp => hp.ext hx
    refine RR.bind ((RR.frame _ hF (instantiateListFastSh_RR hset coreWalkFuel r acc 0)).mono
      (fun st _ hp => ?_) (fun _ _ _ hq => hq)) (fun r' => ?_)
    · obtain ⟨hfvs, hacc, he⟩ := hq st hp
      refine ⟨⟨?_, hacc⟩, hfvs⟩
      rcases he with he | ⟨-, rfl⟩
      · exact Or.inr he
      · exact Or.inl rfl
    · exact RR.pure (fun _ hp fvs' r'' he => by
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, -⟩ := he
        exact hp.2)

theorem paramLevels_go_RR : ∀ lps : List Handle,
    RR (fun st => NmDec st lps) (paramLevels.go (σ := σ) lps)
      (fun st us => ∀ u ∈ us, (st.decodeL u).isSome = true) := by
  intro lps
  induction lps with
  | nil => rw [paramLevels.go]; exact RR.pure (fun _ _ u hu => nomatch hu)
  | cons n ns ih =>
    rw [paramLevels.go]
    have hF : ∀ st st' : Store, Ext st st' → NmDec st ns → NmDec st' ns := fun _ _ hx hp => hp.ext hx
    have h1 : RR (fun st => NmDec st (n :: ns)) (internLNode (σ := σ) (.param n))
        (fun st u => (st.decodeL u).isSome = true ∧ NmDec st ns) := by
      refine (RR.frame _ hF (intern_RR hset (.l (.param n)))).mono
        (fun _ _ hp => ⟨?_, fun x hx => hp x (List.mem_cons_of_mem _ hx)⟩)
        (fun _ _ hwf hq => ⟨hwf.decodes_of_node hq.1, hq.2⟩)
      simp only [Store.KidsOK]; exact hp n (List.mem_cons_self ..)
    refine RR.bind h1 (fun u => ?_)
    have hFu : ∀ st st' : Store, Ext st st' → (st.decodeL u).isSome = true →
        (st'.decodeL u).isSome = true := fun _ _ hx hp => isSome_decodeL_ext hx hp
    refine RR.bind ((RR.frame _ hFu (ih)).mono (fun _ _ hp => ⟨hp.2, hp.1⟩)
      (fun _ _ _ hq => hq)) (fun rest => ?_)
    exact RR.pure (fun _ hp x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hp.2
      · exact hp.1 x hx)

theorem paramLevels_RR (lps : List Handle) :
    RR (fun st => NmDec st lps) (paramLevels (σ := σ) lps) (fun _ _ => True) := by
  unfold paramLevels
  refine RR.bind (paramLevels_go_RR hset lps) (fun us => ?_)
  exact (intern_RR hset (.ls us)).mono (fun _ _ hp => hp) (fun _ _ _ _ => trivial)

theorem nestCtx_RR (p : Ind.BlockShape) (fvsP : List Handle) :
    RR (fun st => NmDec st p.lps ∧ DecL st fvsP ∧ FmDec st p.formers) (p.nestCtx (σ := σ) fvsP)
      (fun st ctx => DecL st ctx.params ∧ FmDec st ctx.formers) := by
  unfold Ind.BlockShape.nestCtx
  have hF : ∀ st st' : Store, Ext st st' → (DecL st fvsP ∧ FmDec st p.formers) →
      (DecL st' fvsP ∧ FmDec st' p.formers) := fun _ _ hx hp => ⟨hp.1.ext hx, hp.2.ext hx⟩
  refine RR.bind ((RR.frame _ hF (paramLevels_RR hset p.lps)).mono (fun _ _ hp => ⟨hp.1, hp.2⟩)
    (fun _ _ _ hq => hq)) (fun lvls => ?_)
  exact RR.pure (fun _ hp => hp.2)

theorem instPisWith_RR : ∀ (args : List Handle) (e : Handle),
    RR (fun st => DecL st args ∧ (st.decodeE e).isSome = true) (Ind.instPisWith (σ := σ) args e)
      (fun st o => ∀ t, o = some t → (st.decodeE t).isSome = true) := by
  intro args
  induction args with
  | nil =>
    intro e
    rw [Ind.instPisWith]
    exact RR.pure (fun _ hp t ht => by cases ht; exact hp.2)
  | cons a args ih =>
    intro e
    rw [Ind.instPisWith]
    refine RR.bind (tagOf_RR _ e) (fun t => ?_)
    split
    · refine RR.bind (viewBind_RR' _ e) (fun o => ?_)
      rcases o with _ | ⟨ty, body⟩
      · exact RR.fail _
      have hF : ∀ st st' : Store, Ext st st' → DecL st args → DecL st' args :=
        fun _ _ hx hp => hp.ext hx
      refine RR.bind ((RR.frame _ hF (instantiate1Fast_RR hset coreWalkFuel body a 0)).mono
        (fun _ hwf hp => ⟨⟨decodeE_bind_body hwf (hp.2 ty body rfl), hp.1.1 a (List.mem_cons_self ..)⟩,
          fun x hx => hp.1.1 x (List.mem_cons_of_mem _ hx)⟩) (fun _ _ _ hq => hq)) (fun b => ?_)
      exact (ih b).mono (fun _ _ hp => ⟨hp.2, hp.1⟩) (fun _ _ _ hq => hq)
    · exact RR.pure (fun _ _ _ ht => nomatch ht)

theorem nestHoles_go_RR (ctx : Ind.NestCtx) : ∀ (ns : List Handle) (mm : Nat) (out : List Handle),
    RR (fun st => DecL st ctx.params ∧ FmDec st ctx.formers) (Ind.nestHoles.go (σ := σ) ctx mm ns out)
      (fun _ _ => True) := by
  intro ns
  induction ns with
  | nil => intro mm out; rw [Ind.nestHoles.go]; exact RR.pure (fun _ _ => trivial)
  | cons n ns ih =>
    intro mm out
    rw [Ind.nestHoles.go]
    split
    · rename_i cv hcv
      have hmem : cv ∈ ctx.formers := List.mem_of_getElem? hcv
      have hF : ∀ st st' : Store, Ext st st' → (DecL st ctx.params ∧ FmDec st ctx.formers) →
          (DecL st' ctx.params ∧ FmDec st' ctx.formers) := fun _ _ hx hp => ⟨hp.1.ext hx, hp.2.ext hx⟩
      refine RR.bind ((RR.frame _ hF (instPisWith_RR hset ctx.params cv.type)).mono
        (fun _ _ hp => ⟨⟨hp.1, hp.2 cv hmem⟩, hp⟩) (fun _ _ _ hq => hq)) (fun o => ?_)
      rcases o with _ | t
      · exact RR.pure (fun _ _ => trivial)
      · refine RR.bind ((RR.frame _ hF (internFVarE_RR hset (ctx.nP + mm) t)).mono
          (fun _ _ hp => ⟨hp.1 t rfl, hp.2⟩) (fun _ _ _ hq => hq)) (fun v => ?_)
        exact (ih (mm + 1) (out ++ [v])).mono (fun _ _ hp => hp.2) (fun _ _ _ hq => hq)
    · exact RR.pure (fun _ _ => trivial)

theorem nestHoles_RR (ctx : Ind.NestCtx) :
    RR (fun st => DecL st ctx.params ∧ FmDec st ctx.formers) (Ind.nestHoles (σ := σ) ctx)
      (fun _ _ => True) := by
  unfold Ind.nestHoles
  exact nestHoles_go_RR hset ctx ctx.names 0 []

/-- `blockNestCtx` replays, from a store where the block's level parameters are name nodes and its
formers' types are expression nodes. -/
theorem blockNestCtx_RR (p : Ind.BlockShape) :
    RR (fun st => NmDec st p.lps ∧ FmDec st p.formers) (Ind.blockNestCtx (σ := σ) p)
      (fun _ _ => True) := by
  unfold Ind.blockNestCtx
  split
  · exact RR.fail _
  · rename_i cv rest hfs
    have hF : ∀ st st' : Store, Ext st st' → (NmDec st p.lps ∧ FmDec st p.formers) →
        (NmDec st' p.lps ∧ FmDec st' p.formers) := fun _ _ hx hp => ⟨hp.1.ext hx, hp.2.ext hx⟩
    refine RR.bind ((RR.frame _ hF (openPisAtFvarsF_RR hset p.nP cv.type 0)).mono
      (fun _ _ hp => ⟨trivial, hp⟩) (fun _ _ _ hq => hq)) (fun o => ?_)
    refine RR.bind (unwrapOr_RR _ o _) (fun pq => ?_)
    refine RR.bind ((nestCtx_RR hset p pq.1).mono
      (fun _ _ hp => ⟨hp.1.2.1, hp.1.1 pq.1 pq.2 (by rw [hp.2]), hp.1.2.2⟩)
      (fun _ _ _ hq => hq)) (fun ctx => ?_)
    refine RR.bind (nestHoles_RR hset ctx) (fun o2 => ?_)
    refine RR.bind (unwrapOr_RR _ o2 _) (fun holes => ?_)
    exact RR.pure (fun _ _ => trivial)

end Tier

/-! ## The theorems -/

/-- **The first run of `blockRecs` only grows the store and keeps it well formed.** -/
theorem blockRecs_grows {σ : Type} [IndCtx σ]
    (hset : ∀ (s : σ) (st : Store), IndCtx.store (IndCtx.setStore s st) = st)
    (p : Ind.BlockShape) (rcs : List Ind.RecShape) {s1 s2 : σ} {recs : List CInfoH}
    (h1 : Ind.blockRecs p rcs s1 = .ok (recs, s2)) (hwf1 : (IndCtx.store s1).WF) :
    (IndCtx.store s2).WF ∧ (IndCtx.store s1).Ext (IndCtx.store s2) := by
  obtain ⟨h2, h3, -, -⟩ := blockRecs_RR hset p rcs s1 s2 recs hwf1 trivial h1
  exact ⟨h2, h3⟩

/-- **The rerun of `blockRecs`, for every list of recursor records**: a run from a well-formed store
that answered `recs` answers `recs` again from every well-formed extension of its final store, and
leaves that store as it was. -/
theorem blockRecs_rerun_list {σ : Type} [IndCtx σ]
    (hset : ∀ (s : σ) (st : Store), IndCtx.store (IndCtx.setStore s st) = st)
    (p : Ind.BlockShape) (rcs : List Ind.RecShape) {s1 s2 s3 : σ} {recs : List CInfoH}
    (h1 : Ind.blockRecs p rcs s1 = .ok (recs, s2))
    (hwf1 : (IndCtx.store s1).WF)
    (hext : (IndCtx.store s2).Ext (IndCtx.store s3)) (hwf3 : (IndCtx.store s3).WF) :
    ∃ s3', Ind.blockRecs p rcs s3 = .ok (recs, s3') ∧ IndCtx.store s3' = IndCtx.store s3 := by
  obtain ⟨-, -, -, hrep⟩ := blockRecs_RR hset p rcs s1 s2 recs hwf1 trivial h1
  exact hrep s3 hext hwf3

/-- **The rerun of `blockRecs p p.recs`**. -/
theorem blockRecs_rerun {σ : Type} [IndCtx σ]
    (hset : ∀ (s : σ) (st : Store), IndCtx.store (IndCtx.setStore s st) = st)
    (p : Ind.BlockShape) {s1 s2 s3 : σ} {recs : List CInfoH}
    (h1 : Ind.blockRecs p p.recs s1 = .ok (recs, s2))
    (hwf1 : (IndCtx.store s1).WF)
    (hext : (IndCtx.store s2).Ext (IndCtx.store s3)) (hwf3 : (IndCtx.store s3).WF) :
    ∃ s3', Ind.blockRecs p p.recs s3 = .ok (recs, s3') ∧ IndCtx.store s3' = IndCtx.store s3 :=
  blockRecs_rerun_list hset p p.recs h1 hwf1 hext hwf3

/-- `blockRecs_rerun` under the tier's law: `hset` is its
`store_set`. -/
theorem blockRecs_rerun_law {σ : Type} [IndCtx σ] [Ind.IndLaw σ]
    (p : Ind.BlockShape) {s1 s2 s3 : σ} {recs : List CInfoH}
    (h1 : Ind.blockRecs p p.recs s1 = .ok (recs, s2))
    (hwf1 : (IndCtx.store s1).WF)
    (hext : (IndCtx.store s2).Ext (IndCtx.store s3)) (hwf3 : (IndCtx.store s3).WF) :
    ∃ s3', Ind.blockRecs p p.recs s3 = .ok (recs, s3') ∧ IndCtx.store s3' = IndCtx.store s3 :=
  blockRecs_rerun (Ind.hI (σ := σ)).store_set p h1 hwf1 hext hwf3

/-- **The rerun of `blockNestCtx`**: a run from a well-formed
store where the block's level parameters decode as names and its formers' types decode as
expressions, that answered `r`, answers `r` again from every well-formed extension of its final
store, and leaves that store as it was. -/
theorem blockNestCtx_rerun {σ : Type} [IndCtx σ]
    (hset : ∀ (s : σ) (st : Store), IndCtx.store (IndCtx.setStore s st) = st)
    (p : Ind.BlockShape) {s1 s2 s3 : σ} {r : Ind.NestCtx × List Handle}
    (h1 : Ind.blockNestCtx p s1 = .ok (r, s2))
    (hwf1 : (IndCtx.store s1).WF)
    (hlps : ∀ n ∈ p.lps, ((IndCtx.store s1).decodeN n).isSome = true)
    (hfm : ∀ cv ∈ p.formers, ((IndCtx.store s1).decodeE cv.type).isSome = true)
    (hext : (IndCtx.store s2).Ext (IndCtx.store s3)) (hwf3 : (IndCtx.store s3).WF) :
    ∃ s3', Ind.blockNestCtx p s3 = .ok (r, s3') ∧ IndCtx.store s3' = IndCtx.store s3 := by
  obtain ⟨-, -, -, hrep⟩ := blockNestCtx_RR hset p s1 s2 r hwf1 ⟨hlps, hfm⟩ h1
  exact hrep s3 hext hwf3

/-- The first run of `blockNestCtx` only grows the store and keeps it well formed. -/
theorem blockNestCtx_grows {σ : Type} [IndCtx σ]
    (hset : ∀ (s : σ) (st : Store), IndCtx.store (IndCtx.setStore s st) = st)
    (p : Ind.BlockShape) {s1 s2 : σ} {r : Ind.NestCtx × List Handle}
    (h1 : Ind.blockNestCtx p s1 = .ok (r, s2))
    (hwf1 : (IndCtx.store s1).WF)
    (hlps : ∀ n ∈ p.lps, ((IndCtx.store s1).decodeN n).isSome = true)
    (hfm : ∀ cv ∈ p.formers, ((IndCtx.store s1).decodeE cv.type).isSome = true) :
    (IndCtx.store s2).WF ∧ (IndCtx.store s1).Ext (IndCtx.store s2) := by
  obtain ⟨h2, h3, -, -⟩ := blockNestCtx_RR hset p s1 s2 r hwf1 ⟨hlps, hfm⟩ h1
  exact ⟨h2, h3⟩

/-- `blockNestCtx_rerun` under the tier's law. -/
theorem blockNestCtx_rerun_law {σ : Type} [IndCtx σ] [Ind.IndLaw σ]
    (p : Ind.BlockShape) {s1 s2 s3 : σ} {r : Ind.NestCtx × List Handle}
    (h1 : Ind.blockNestCtx p s1 = .ok (r, s2))
    (hwf1 : (IndCtx.store s1).WF)
    (hlps : ∀ n ∈ p.lps, ((IndCtx.store s1).decodeN n).isSome = true)
    (hfm : ∀ cv ∈ p.formers, ((IndCtx.store s1).decodeE cv.type).isSome = true)
    (hext : (IndCtx.store s2).Ext (IndCtx.store s3)) (hwf3 : (IndCtx.store s3).WF) :
    ∃ s3', Ind.blockNestCtx p s3 = .ok (r, s3') ∧ IndCtx.store s3' = IndCtx.store s3 :=
  blockNestCtx_rerun (Ind.hI (σ := σ)).store_set p h1 hwf1 hlps hfm hext hwf3

/-! ### The hypotheses of `blockNestCtx_rerun` from a denoted block shape -/

theorem mapM_option_all {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ x ∈ xs, ∃ y, f x = some y := by
  intro xs
  induction xs with
  | nil => intro _ _ x hx; exact nomatch hx
  | cons a as ih =>
    intro ys h x hx
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases ha : f a with
    | none => rw [ha] at h; exact nomatch h
    | some b =>
      rw [ha] at h
      cases has : as.mapM f with
      | none => simp only [has, Option.bind_none, Option.bind_some] at h; exact nomatch h
      | some bs =>
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨b, ha⟩
        · exact ih has x hx

theorem decCV_parts {st : Store} {cv : CValH} {c : ConstantVal} (h : Store.decCV st cv = some c) :
    (st.decodeE cv.type).isSome = true ∧ ∀ n ∈ cv.lps, (st.decodeN n).isSome = true := by
  simp only [Store.decCV, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨n, -, ls, hls, t, ht, -⟩ := h
  refine ⟨by rw [ht]; rfl, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := mapM_option_all (f := st.decodeN) hls x hx
  rw [hy]; rfl

/-- A block shape that denotes (`dShape`, the form of `blockNestCtx_spec`) has its level parameters
as name nodes and its formers' types as expression nodes. -/
theorem nmDec_fmDec_of_dShape {st : Store} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    (hp : Ind.dShape st p = some pP) :
    (∀ n ∈ p.lps, (st.decodeN n).isSome = true) ∧
      (∀ cv ∈ p.formers, (st.decodeE cv.type).isSome = true) := by
  have hms := (Ind.dShape_inv hp).1
  have hm : ∀ m ∈ p.members, ∃ c, Store.decCV st m.cvT = some c := by
    intro m hmem
    obtain ⟨mP, hmP⟩ := mapM_option_all hms m hmem
    exact ⟨_, (Ind.dMember_inv hmP).1⟩
  refine ⟨fun n hn => ?_, fun cv hcv => ?_⟩
  · unfold Ind.BlockShape.lps at hn
    split at hn
    · exact nomatch hn
    · rename_i m rest hmem
      obtain ⟨c, hc⟩ := hm m (by rw [hmem]; exact List.mem_cons_self ..)
      exact (decCV_parts hc).2 n hn
  · simp only [Ind.BlockShape.formers, List.mem_map] at hcv
    obtain ⟨m, hmem, rfl⟩ := hcv
    obtain ⟨c, hc⟩ := hm m hmem
    exact (decCV_parts hc).1

/-- `blockNestCtx_rerun` at a denoted block shape (`dShape`, as `blockNestCtx_spec` takes it). -/
theorem blockNestCtx_rerun_of_dShape {σ : Type} [IndCtx σ]
    (hset : ∀ (s : σ) (st : Store), IndCtx.store (IndCtx.setStore s st) = st)
    (p : Ind.BlockShape) {pP : ConLeche.BlockShape} {s1 s2 s3 : σ} {r : Ind.NestCtx × List Handle}
    (h1 : Ind.blockNestCtx p s1 = .ok (r, s2))
    (hwf1 : (IndCtx.store s1).WF) (hp : Ind.dShape (IndCtx.store s1) p = some pP)
    (hext : (IndCtx.store s2).Ext (IndCtx.store s3)) (hwf3 : (IndCtx.store s3).WF) :
    ∃ s3', Ind.blockNestCtx p s3 = .ok (r, s3') ∧ IndCtx.store s3' = IndCtx.store s3 :=
  blockNestCtx_rerun hset p h1 hwf1 (nmDec_fmDec_of_dShape hp).1 (nmDec_fmDec_of_dShape hp).2
    hext hwf3

structure StLaws (σ : Type) [IndCtx σ] : Prop where
  set_get : ∀ (s : σ) (st : Store), IndCtx.store (IndCtx.setStore s st) = st
  get_set : ∀ s : σ, IndCtx.setStore s (IndCtx.store s) = s
  set_set : ∀ (s : σ) (a b : Store), IndCtx.setStore (IndCtx.setStore s a) b = IndCtx.setStore s b
  store_bump : ∀ (s : σ), IndCtx.store (IndCtx.bumpGen s) = IndCtx.store s
  bump_setStore : ∀ (s : σ) (st : Store),
    IndCtx.bumpGen (IndCtx.setStore s st) = IndCtx.setStore (IndCtx.bumpGen s) st

section StoreOnly

variable {σ : Type} [IndCtx σ]

/-- A run only replaces the store. -/
def SO {α : Type} (c : AM σ α) : Prop :=
  ∀ (s s' : σ) (a : α), c s = .ok (a, s') → s' = IndCtx.setStore s (IndCtx.store s')

variable (L : StLaws σ)
include L

theorem SO.pure {α : Type} (a : α) : SO (Pure.pure a : AM σ α) := by
  intro s s' b h
  obtain ⟨-, e⟩ := pure_ok' h
  subst e
  exact (L.get_set _).symm

theorem SO.fail {α : Type} (e : Ind.CheckError) : SO (Ind.fail e : AM σ α) := by
  intro s s' b h
  exact absurd h (fun hc => fail_ok' hc)

theorem SO.bind {α β : Type} {x : AM σ α} {f : α → AM σ β} (hx : SO x) (hf : ∀ a, SO (f a)) :
    SO (x >>= f) := by
  intro s s₂ b h
  obtain ⟨a, s₁, h1, h2⟩ := bind_ok' h
  have e1 := hx s s₁ a h1
  have e2 := hf a s₁ s₂ b h2
  calc s₂ = IndCtx.setStore s₁ (IndCtx.store s₂) := e2
    _ = IndCtx.setStore (IndCtx.setStore s (IndCtx.store s₁)) (IndCtx.store s₂) := by rw [← e1]
    _ = IndCtx.setStore s (IndCtx.store s₂) := L.set_set _ _ _

theorem SO.getStore {α : Type} {k : Store → AM σ α} (hk : ∀ st, SO (k st)) :
    SO ((Ind.getStore : AM σ Store) >>= k) := by
  intro s s' a h
  rw [getStore_bind] at h
  exact hk _ s s' a h

theorem SO.setStore {α : Type} (st : Store) {k : Unit → AM σ α} (hk : SO (k ())) :
    SO ((Ind.setStore st : AM σ Unit) >>= k) := by
  intro s s' a h
  rw [setStore_bind] at h
  have e := hk _ s' a h
  exact e.trans (L.set_set _ _ _)

theorem SO.failDanglingE {α : Type} : SO (failDanglingE : AM σ α) := SO.fail L _
theorem SO.failDanglingLs {α : Type} : SO (failDanglingLs : AM σ α) := SO.fail L _

/-! ### The steps -/

theorem tagOf_SO (h : Handle) : SO (tagOf (σ := σ) h) := by
  unfold tagOf
  refine SO.getStore L (fun st => ?_)
  split <;> first | exact SO.pure L _ | exact SO.failDanglingE L

theorem viewApp_SO (h : Handle) : SO (viewApp (σ := σ) h) := by
  unfold viewApp
  refine SO.getStore L (fun st => ?_)
  split <;> exact SO.pure L _

theorem viewBind_SO (h : Handle) : SO (viewBind (σ := σ) h) := by
  unfold viewBind
  refine SO.getStore L (fun st => ?_)
  split <;> exact SO.pure L _

theorem viewConst_SO (h : Handle) : SO (viewConst (σ := σ) h) := by
  unfold viewConst
  refine SO.getStore L (fun st => ?_)
  split <;> exact SO.pure L _

theorem viewLs_SO (h : Handle) : SO (viewLs (σ := σ) h) := by
  unfold viewLs
  refine SO.getStore L (fun st => ?_)
  split <;> first | exact SO.pure L _ | exact SO.failDanglingLs L

theorem view_SO (h : Handle) : SO (view (σ := σ) h) := by
  unfold view
  refine SO.getStore L (fun st => ?_)
  split <;> first | exact SO.pure L _ | exact SO.fail L _

theorem unwrapOr_SO {α : Type} (o : Option α) (e : Ind.CheckError) : SO (unwrapOr (σ := σ) o e) := by
  cases o with
  | none => exact SO.fail L _
  | some a => exact SO.pure L _

theorem intern_SO (v : Node) : SO (Ind.intern (σ := σ) v) := by
  unfold Ind.intern
  refine SO.getStore L (fun st => ?_)
  split
  · exact SO.setStore L _ (SO.pure L _)
  · exact SO.fail L _

theorem internFVarE_SO (i : Nat) (ty : Handle) : SO (Ind.internFVarE (σ := σ) i ty) := by
  unfold Ind.internFVarE
  refine SO.getStore L (fun st => ?_)
  split
  · exact SO.setStore L _ (SO.pure L _)
  · exact SO.fail L _

theorem runStoreW_SO {α : Type} (f : Store → Option (α × Store)) : SO (runStoreW (σ := σ) f) := by
  unfold runStoreW
  refine SO.getStore L (fun st => ?_)
  split
  · exact SO.setStore L _ (SO.pure L _)
  · exact SO.fail L _

theorem getAppFn_SO : ∀ (fuel : Nat) (h : Handle), SO (getAppFn (σ := σ) fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro h; rw [getAppFn]; exact SO.fail L _
  | succ fuel ih =>
    intro h
    rw [getAppFn]
    refine SO.bind L (tagOf_SO L h) (fun t => ?_)
    split
    · refine SO.bind L (viewApp_SO L h) (fun o => ?_)
      rcases o with _ | ⟨f, a⟩
      · exact SO.failDanglingE L
      · exact ih f
    · exact SO.pure L _

theorem getAppArgs_SO : ∀ (fuel : Nat) (h : Handle), SO (getAppArgs (σ := σ) fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro h; rw [getAppArgs]; exact SO.fail L _
  | succ fuel ih =>
    intro h
    rw [getAppArgs]
    refine SO.bind L (tagOf_SO L h) (fun t => ?_)
    split
    · refine SO.bind L (viewApp_SO L h) (fun o => ?_)
      rcases o with _ | ⟨f, a⟩
      · exact SO.failDanglingE L
      · exact SO.bind L (ih f) (fun _ => SO.pure L _)
    · exact SO.pure L _

theorem stripPis_SO : ∀ (k : Nat) (h : Handle), SO (stripPis (σ := σ) k h) := by
  intro k
  induction k with
  | zero => intro h; rw [stripPis]; exact SO.pure L _
  | succ k ih =>
    intro h
    rw [stripPis]
    refine SO.bind L (tagOf_SO L h) (fun t => ?_)
    split
    · refine SO.bind L (viewBind_SO L h) (fun o => ?_)
      rcases o with _ | ⟨ty, b⟩
      · exact SO.failDanglingE L
      · refine SO.bind L (ih b) (fun o2 => ?_)
        rcases o2 with _ | q
        · exact SO.pure L _
        · exact SO.pure L _
    · exact SO.pure L _

theorem exprDropVars_SO : ∀ (n : Nat) (e : Handle), SO (exprDropVars (σ := σ) n e) := by
  intro n
  induction n with
  | zero => intro e; rw [exprDropVars]; exact SO.pure L _
  | succ n ih =>
    intro e
    rw [exprDropVars]
    refine SO.bind L (intern_SO L _) (fun z => ?_)
    refine SO.bind L (intern_SO L _) (fun s0 => ?_)
    refine SO.bind L (runStoreW_SO L _) (fun e' => ?_)
    exact ih e'

theorem mapM_SO {α β : Type} (f : α → AM σ β) (hf : ∀ a, SO (f a)) :
    ∀ as : List α, SO (as.mapM f) := by
  intro as
  induction as with
  | nil => rw [List.mapM_nil]; exact SO.pure L _
  | cons a as ih =>
    rw [List.mapM_cons]
    exact SO.bind L (hf a) (fun _ => SO.bind L ih (fun _ => SO.pure L _))

theorem recFire_SO (p : Ind.BlockShape) (rc : Ind.RecShape) : SO (Ind.recFire (σ := σ) p rc) := by
  unfold Ind.recFire
  split
  · exact SO.pure L _
  refine SO.bind L (stripPis_SO L _ _) (fun o => ?_)
  rcases o with _ | q
  · exact SO.pure L _
  refine SO.bind L (tagOf_SO L _) (fun t => ?_)
  split
  · refine SO.bind L (viewBind_SO L _) (fun o2 => ?_)
    rcases o2 with _ | ⟨dom, b⟩
    · exact SO.failDanglingE L
    refine SO.bind L (getAppFn_SO L _ _) (fun hd => ?_)
    refine SO.bind L (tagOf_SO L _) (fun t2 => ?_)
    split
    · refine SO.bind L (viewConst_SO L _) (fun o3 => ?_)
      rcases o3 with _ | ⟨n, us⟩
      · exact SO.failDanglingE L
      refine SO.bind L (viewLs_SO L _) (fun lvls => ?_)
      refine SO.bind L (getAppArgs_SO L _ _) (fun args => ?_)
      refine SO.bind L (mapM_SO L _ (fun x => exprDropVars_SO L _ x) _) (fun ps => ?_)
      exact SO.pure L _
    · exact SO.pure L _
  · exact SO.pure L _

theorem blockRecs_SO (p : Ind.BlockShape) : ∀ rcs : List Ind.RecShape,
    SO (Ind.blockRecs (σ := σ) p rcs) := by
  intro rcs
  induction rcs with
  | nil => rw [Ind.blockRecs]; exact SO.pure L _
  | cons rc rest ih =>
    rw [Ind.blockRecs]
    exact SO.bind L (recFire_SO L p rc) (fun _ => SO.bind L ih (fun _ => SO.pure L _))

theorem openPisRawGoSh_SO : ∀ (n : Nat) (acc : Array Handle) (h : Handle) (i : Nat),
    SO (openPisRawGoSh (σ := σ) acc n h i) := by
  intro n
  induction n with
  | zero => intro acc h i; rw [openPisRawGoSh]; exact SO.pure L _
  | succ n ih =>
    intro acc h i
    rw [openPisRawGoSh]
    refine SO.bind L (tagOf_SO L h) (fun t => ?_)
    split
    · refine SO.bind L (view_SO L h) (fun w => ?_)
      cases w with
      | forallE dom body =>
        refine SO.bind L (runStoreW_SO L _) (fun dd => ?_)
        refine SO.bind L (internFVarE_SO L _ _) (fun fv => ?_)
        refine SO.bind L (ih _ _ _) (fun o => ?_)
        rcases o with _ | ⟨fvs, acc', e⟩
        · exact SO.pure L _
        · exact SO.pure L _
      | _ => exact SO.pure L _
    · exact SO.pure L _

theorem openPisAtFvarsF_SO (n : Nat) (e : Handle) (i : Nat) :
    SO (openPisAtFvarsF (σ := σ) n e i) := by
  unfold openPisAtFvarsF
  refine SO.bind L (openPisRawGoSh_SO L n #[] e i) (fun o => ?_)
  rcases o with _ | ⟨fvs, acc, r⟩
  · exact SO.pure L _
  · exact SO.bind L (runStoreW_SO L _) (fun _ => SO.pure L _)

theorem paramLevels_go_SO : ∀ lps : List Handle, SO (paramLevels.go (σ := σ) lps) := by
  intro lps
  induction lps with
  | nil => rw [paramLevels.go]; exact SO.pure L _
  | cons n ns ih =>
    rw [paramLevels.go]
    exact SO.bind L (intern_SO L _) (fun _ => SO.bind L ih (fun _ => SO.pure L _))

theorem nestCtx_SO (p : Ind.BlockShape) (fvsP : List Handle) : SO (p.nestCtx (σ := σ) fvsP) := by
  unfold Ind.BlockShape.nestCtx paramLevels
  refine SO.bind L (SO.bind L (paramLevels_go_SO L _) (fun us => intern_SO L _)) (fun _ => ?_)
  exact SO.pure L _

theorem instPisWith_SO : ∀ (args : List Handle) (e : Handle),
    SO (Ind.instPisWith (σ := σ) args e) := by
  intro args
  induction args with
  | nil => intro e; rw [Ind.instPisWith]; exact SO.pure L _
  | cons a args ih =>
    intro e
    rw [Ind.instPisWith]
    refine SO.bind L (tagOf_SO L e) (fun t => ?_)
    split
    · refine SO.bind L (viewBind_SO L e) (fun o => ?_)
      rcases o with _ | ⟨ty, body⟩
      · exact SO.failDanglingE L
      · exact SO.bind L (runStoreW_SO L _) (fun b => ih b)
    · exact SO.pure L _

theorem nestHoles_go_SO (ctx : Ind.NestCtx) : ∀ (ns : List Handle) (mm : Nat) (out : List Handle),
    SO (Ind.nestHoles.go (σ := σ) ctx mm ns out) := by
  intro ns
  induction ns with
  | nil => intro mm out; rw [Ind.nestHoles.go]; exact SO.pure L _
  | cons n ns ih =>
    intro mm out
    rw [Ind.nestHoles.go]
    split
    · refine SO.bind L (instPisWith_SO L _ _) (fun o => ?_)
      rcases o with _ | t
      · exact SO.pure L _
      · exact SO.bind L (internFVarE_SO L _ _) (fun v => ih _ _)
    · exact SO.pure L _

theorem blockNestCtx_SO (p : Ind.BlockShape) : SO (Ind.blockNestCtx (σ := σ) p) := by
  unfold Ind.blockNestCtx
  split
  · exact SO.fail L _
  · refine SO.bind L (openPisAtFvarsF_SO L _ _ _) (fun o => ?_)
    refine SO.bind L (unwrapOr_SO L o _) (fun pq => ?_)
    refine SO.bind L (nestCtx_SO L p pq.1) (fun ctx => ?_)
    refine SO.bind L (by unfold Ind.nestHoles; exact nestHoles_go_SO L ctx _ _ _) (fun o2 => ?_)
    refine SO.bind L (unwrapOr_SO L o2 _) (fun holes => ?_)
    exact SO.pure L _

end StoreOnly

/-! ### The reruns, state for state -/

/-- **The rerun of `blockRecs p p.recs` leaves the STATE itself as it was**, at a state whose store is
one field among others (the three laws). -/
theorem blockRecs_rerun_eq {σ : Type} [IndCtx σ]
    (hset : ∀ (s : σ) (st : Store), IndCtx.store (IndCtx.setStore s st) = st)
    (hgs : ∀ s : σ, IndCtx.setStore s (IndCtx.store s) = s)
    (hss : ∀ (s : σ) (a b : Store), IndCtx.setStore (IndCtx.setStore s a) b = IndCtx.setStore s b)
    (hbs : ∀ (s : σ), IndCtx.store (IndCtx.bumpGen s) = IndCtx.store s)
    (hbss : ∀ (s : σ) (st : Store),
      IndCtx.bumpGen (IndCtx.setStore s st) = IndCtx.setStore (IndCtx.bumpGen s) st)
    (p : Ind.BlockShape) {s1 s2 s3 : σ} {recs : List CInfoH}
    (h1 : Ind.blockRecs p p.recs s1 = .ok (recs, s2))
    (hwf1 : (IndCtx.store s1).WF)
    (hext : (IndCtx.store s2).Ext (IndCtx.store s3)) (hwf3 : (IndCtx.store s3).WF) :
    Ind.blockRecs p p.recs s3 = .ok (recs, s3) := by
  obtain ⟨s3', h3, hst⟩ := blockRecs_rerun hset p h1 hwf1 hext hwf3
  have e := blockRecs_SO ⟨hset, hgs, hss, hbs, hbss⟩ p p.recs s3 s3' recs h3
  rw [hst, hgs] at e
  rw [e] at h3
  exact h3

/-- **The rerun of `blockNestCtx p` leaves the STATE itself as it was** (the three laws). -/
theorem blockNestCtx_rerun_eq {σ : Type} [IndCtx σ]
    (hset : ∀ (s : σ) (st : Store), IndCtx.store (IndCtx.setStore s st) = st)
    (hgs : ∀ s : σ, IndCtx.setStore s (IndCtx.store s) = s)
    (hss : ∀ (s : σ) (a b : Store), IndCtx.setStore (IndCtx.setStore s a) b = IndCtx.setStore s b)
    (hbs : ∀ (s : σ), IndCtx.store (IndCtx.bumpGen s) = IndCtx.store s)
    (hbss : ∀ (s : σ) (st : Store),
      IndCtx.bumpGen (IndCtx.setStore s st) = IndCtx.setStore (IndCtx.bumpGen s) st)
    (p : Ind.BlockShape) {s1 s2 s3 : σ} {r : Ind.NestCtx × List Handle}
    (h1 : Ind.blockNestCtx p s1 = .ok (r, s2))
    (hwf1 : (IndCtx.store s1).WF)
    (hlps : ∀ n ∈ p.lps, ((IndCtx.store s1).decodeN n).isSome = true)
    (hfm : ∀ cv ∈ p.formers, ((IndCtx.store s1).decodeE cv.type).isSome = true)
    (hext : (IndCtx.store s2).Ext (IndCtx.store s3)) (hwf3 : (IndCtx.store s3).WF) :
    Ind.blockNestCtx p s3 = .ok (r, s3) := by
  obtain ⟨s3', h3, hst⟩ := blockNestCtx_rerun hset p h1 hwf1 hlps hfm hext hwf3
  have e := blockNestCtx_SO ⟨hset, hgs, hss, hbs, hbss⟩ p s3 s3' r h3
  rw [hst, hgs] at e
  rw [e] at h3
  exact h3

/-- `blockNestCtx_rerun_eq` at a denoted block shape (`dShape`). -/
theorem blockNestCtx_rerun_eq_of_dShape {σ : Type} [IndCtx σ]
    (hset : ∀ (s : σ) (st : Store), IndCtx.store (IndCtx.setStore s st) = st)
    (hgs : ∀ s : σ, IndCtx.setStore s (IndCtx.store s) = s)
    (hss : ∀ (s : σ) (a b : Store), IndCtx.setStore (IndCtx.setStore s a) b = IndCtx.setStore s b)
    (hbs : ∀ (s : σ), IndCtx.store (IndCtx.bumpGen s) = IndCtx.store s)
    (hbss : ∀ (s : σ) (st : Store),
      IndCtx.bumpGen (IndCtx.setStore s st) = IndCtx.setStore (IndCtx.bumpGen s) st)
    (p : Ind.BlockShape) {pP : ConLeche.BlockShape} {s1 s2 s3 : σ} {r : Ind.NestCtx × List Handle}
    (h1 : Ind.blockNestCtx p s1 = .ok (r, s2))
    (hwf1 : (IndCtx.store s1).WF) (hp : Ind.dShape (IndCtx.store s1) p = some pP)
    (hext : (IndCtx.store s2).Ext (IndCtx.store s3)) (hwf3 : (IndCtx.store s3).WF) :
    Ind.blockNestCtx p s3 = .ok (r, s3) :=
  blockNestCtx_rerun_eq hset hgs hss hbs hbss p h1 hwf1 (nmDec_fmDec_of_dShape hp).1
    (nmDec_fmDec_of_dShape hp).2 hext hwf3

end ConLecheX86.Link.Rerun
