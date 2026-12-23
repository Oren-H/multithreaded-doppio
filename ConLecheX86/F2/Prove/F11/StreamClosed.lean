import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.M4b.StreamRecs
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.Prove.Store.StoreLemmas
import X86WP.Heap.Field
import X86WP.Loop.Tactic
import X86WP.Mech.CallRoom
import Kraken.X64.Parser
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLeche

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F11.StreamClosed
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

/-! ## (1a) the header word of a live node -/

theorem live_ent {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    ∃ ent, st.nodes[h]? = some ent ∧ ent.node = .e v :=
  ConLecheX86.Prove.Store.node?_eq_some (WalkPureAux.node_of_viewE hv)

theorem hdrD_of_ent {st : Store} {h : Handle} {ent : Entry} (he : st.nodes[h]? = some ent) :
    st.hdrD h = ent.hdr := by
  simp [Store.hdrD, Store.hdr?, he]

/-- **(1a) the range field**: bits 16..31 of the header word of a live node are `st.lbr h`. -/
theorem hdr_lbr {st : Store} {img : ConLecheX86.Prove.Store.StoreImg2}
    (hok : ConLecheX86.Prove.Store.StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : ConLecheX86.Prove.Store.fld (ConLecheX86.Prove.Store.hdrAt img.us h) 16 16 = st.lbr h := by
  obtain ⟨ent, he, -⟩ := live_ent hv
  rw [Store.lbr, hdrD_of_ent he]
  exact (hok.arena.node h ent he).1.lbr

/-- **(1a) the F_FVAR bit**: bit 8 of the header word of a live node is `st.hasFV h`. -/
theorem hdr_fv {st : Store} {img : ConLecheX86.Prove.Store.StoreImg2}
    (hok : ConLecheX86.Prove.Store.StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) :
    (ConLecheX86.Prove.Store.fld (ConLecheX86.Prove.Store.hdrAt img.us h) 8 1 = 1) = (st.hasFV h = true) := by
  obtain ⟨ent, he, -⟩ := live_ent hv
  rw [Store.hasFV, hdrD_of_ent he]
  exact (hok.arena.node h ent he).1.fv

/-- A live node: `1 ≤ h`, `h + 2 ≤ |ws|` (its header and one more word in the arena), `h < 2^32`. -/
theorem live_bounds {st : Store} {img : ConLecheX86.Prove.Store.StoreImg2}
    (hok : ConLecheX86.Prove.Store.StoreImgOK2 st img) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    1 ≤ h ∧ h + 2 ≤ img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨ent, hent, hev⟩ := live_ent hv
  have h1 := hok.wf.span h ent hent
  have h2 := ConLecheX86.Prove.Store.two_le_words ent.node
  have h3 := hok.wf.top_le
  have h4 := hok.wf.cap_le
  have h5 := hok.arena.len
  simp only [Handle] at h1 ⊢
  omega

/-! ## The memo-free loose-bvar bound of a handle -/

/-- The loose-bvar bound of the term at `h` (`0` where nothing decodes). -/
def bvP (st : Store) (h : Handle) : Nat := ((st.decodeE h).map Expr.bvarBound).getD 0

theorem bvP_of_dec {st : Store} {h : Handle} {E : Expr} (hd : st.decodeE h = some E) : bvP st h = E.bvarBound := by
  simp [bvP, hd]

theorem dec_of_view {st : Store} (hwf : st.WF) {c : Handle} (hc : (st.viewE? c).isSome = true) :
    ∃ E, st.decodeE c = some E := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hc
  exact Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hwf hw)

/-- The bound at a live node, by its view (the children's bounds; `0` at a leaf). -/
theorem bvP_eq {st : Store} (hwf : st.WF) {h : Handle} {w : NodeE} (hv : st.viewE? h = some w) :
    bvP st h = match w with
      | .bvar i => i + 1
      | .app f a => max (bvP st f) (bvP st a)
      | .lam t b => max (bvP st t) (bvP st b - 1)
      | .forallE t b => max (bvP st t) (bvP st b - 1)
      | .letE t v b => max (max (bvP st t) (bvP st v)) (bvP st b - 1)
      | .proj _ _ x => bvP st x
      | _ => 0 := by
  have hd := ConLecheX86.Link.decodeE_of_view hwf hv
  have hk := WalkPureAux.kids hwf hv
  cases w with
  | bvar i => simp only at hd; simp [bvP, hd, Expr.bvarBound]
  | fvar i ty =>
    simp only at hd
    obtain ⟨T, hT⟩ := dec_of_view hwf hk.1
    simp [bvP, hd, hT, Expr.bvarBound]
  | sort u =>
    simp only at hd
    cases hu : st.decodeL u <;> simp [bvP, hd, hu, Expr.bvarBound]
  | const n us =>
    simp only at hd
    cases hn : st.decodeN n <;> cases hu : st.decodeLs us <;>
      simp [bvP, hd, hn, hu, ConLecheX86.Model.opt2, Expr.bvarBound]
  | natLit k => simp only at hd; simp [bvP, hd, Expr.bvarBound]
  | strLit x =>
    obtain ⟨l, hl, -⟩ := ConLecheX86.Link.decodeE_strLit_lit hwf hv
    simp [bvP, hl, Expr.bvarBound]
  | app f a =>
    simp only at hd
    obtain ⟨F, hF⟩ := dec_of_view hwf hk.1.1
    obtain ⟨A, hA⟩ := dec_of_view hwf hk.2.1
    simp [bvP, hd, hF, hA, ConLecheX86.Model.opt2, Expr.bvarBound]
  | lam t b =>
    simp only at hd
    obtain ⟨T, hT⟩ := dec_of_view hwf hk.1.1
    obtain ⟨B, hB⟩ := dec_of_view hwf hk.2.1
    simp [bvP, hd, hT, hB, ConLecheX86.Model.opt2, Expr.bvarBound]
  | forallE t b =>
    simp only at hd
    obtain ⟨T, hT⟩ := dec_of_view hwf hk.1.1
    obtain ⟨B, hB⟩ := dec_of_view hwf hk.2.1
    simp [bvP, hd, hT, hB, ConLecheX86.Model.opt2, Expr.bvarBound]
  | letE t v b =>
    simp only at hd
    obtain ⟨T, hT⟩ := dec_of_view hwf hk.1.1
    obtain ⟨V, hV⟩ := dec_of_view hwf hk.2.1.1
    obtain ⟨B, hB⟩ := dec_of_view hwf hk.2.2.1
    simp [bvP, hd, hT, hV, hB, ConLecheX86.Model.opt3, Expr.bvarBound]
  | proj sn i x =>
    simp only at hd
    obtain ⟨X, hX⟩ := dec_of_view hwf hk.1
    have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
    rw [hd, hX] at hs
    cases hn : st.decodeN sn with
    | none => rw [hn] at hs; simp [ConLecheX86.Model.opt2] at hs
    | some N => simp [bvP, hd, hX, hn, ConLecheX86.Model.opt2, Expr.bvarBound]

/-! ## (1b) the model's `bvarB`: the header field below saturation, the memoized walk at it -/

section ModelRuns

variable {σ : Type} [IndCtx σ]

theorem bvGo_run {s : σ} (hwf : (IndCtx.store s).WF) : ∀ (fuel : Nat) (h : Handle)
    (m : Std.HashMap Handle Nat), ((IndCtx.store s).viewE? h).isSome = true → h < 3 * fuel →
    WalkPureAux.Memo (bvP (IndCtx.store s)) m →
    ∃ m', WalkPureAux.Memo (bvP (IndCtx.store s)) m' ∧
      (bvarBoundGoSh (σ := σ) m fuel h).run s = .ok ((bvP (IndCtx.store s) h, m'), s)
  | 0, h, m, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, h, m, hvs, hlt, hm => by
    obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hvs
    have hk := WalkPureAux.kids hwf hv
    have hd := bvP_eq hwf hv
    have fl := fun {c : Nat} (hc : c + 3 ≤ h) => WalkPureAux.fuel_lt hc hlt
    rw [bvarBoundGoSh.eq_2]
    cases hmh : m[h]? with
    | some r => exact ⟨m, hm, by rw [hm _ _ hmh]; rfl⟩
    | none =>
      rw [StateT.run_bind, WalkPureAux.view_run hv, WalkPureAux.ok_bind]
      cases w with
      | app f a =>
        obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
        obtain ⟨m1, hm1, r1⟩ := bvGo_run hwf fuel f m hf (fl hf3) hm
        obtain ⟨m2, hm2, r2⟩ := bvGo_run hwf fuel a m1 ha (fl ha3) hm1
        refine ⟨_, hm2.ins h, ?_⟩
        simp only at hd
        simp only [StateT.run_bind, r1, r2, WalkPureAux.ok_bind, StateT.run_pure, WalkPureAux.pure_ok, hd]
      | lam f a =>
        obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
        obtain ⟨m1, hm1, r1⟩ := bvGo_run hwf fuel f m hf (fl hf3) hm
        obtain ⟨m2, hm2, r2⟩ := bvGo_run hwf fuel a m1 ha (fl ha3) hm1
        refine ⟨_, hm2.ins h, ?_⟩
        simp only at hd
        simp only [StateT.run_bind, r1, r2, WalkPureAux.ok_bind, StateT.run_pure, WalkPureAux.pure_ok, hd]
      | forallE f a =>
        obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
        obtain ⟨m1, hm1, r1⟩ := bvGo_run hwf fuel f m hf (fl hf3) hm
        obtain ⟨m2, hm2, r2⟩ := bvGo_run hwf fuel a m1 ha (fl ha3) hm1
        refine ⟨_, hm2.ins h, ?_⟩
        simp only at hd
        simp only [StateT.run_bind, r1, r2, WalkPureAux.ok_bind, StateT.run_pure, WalkPureAux.pure_ok, hd]
      | letE t v b =>
        obtain ⟨⟨ht, ht3⟩, ⟨hv', hv3⟩, ⟨hb, hb3⟩⟩ := hk
        obtain ⟨m1, hm1, r1⟩ := bvGo_run hwf fuel t m ht (fl ht3) hm
        obtain ⟨m2, hm2, r2⟩ := bvGo_run hwf fuel v m1 hv' (fl hv3) hm1
        obtain ⟨m3, hm3, r3⟩ := bvGo_run hwf fuel b m2 hb (fl hb3) hm2
        refine ⟨_, hm3.ins h, ?_⟩
        simp only at hd
        simp only [StateT.run_bind, r1, r2, r3, WalkPureAux.ok_bind, StateT.run_pure, WalkPureAux.pure_ok, hd]
      | proj sn i x =>
        obtain ⟨hx, hx3⟩ := hk
        obtain ⟨m1, hm1, r1⟩ := bvGo_run hwf fuel x m hx (fl hx3) hm
        refine ⟨_, hm1.ins h, ?_⟩
        simp only at hd
        simp only [StateT.run_bind, r1, WalkPureAux.ok_bind, StateT.run_pure, WalkPureAux.pure_ok, hd]
      | bvar i =>
        refine ⟨_, hm.ins h, ?_⟩
        simp only at hd
        simp only [StateT.run_bind, StateT.run_pure, WalkPureAux.pure_ok, hd, WalkPureAux.ok_bind]
      | fvar _ _ =>
        refine ⟨_, hm.ins h, ?_⟩
        simp only at hd
        simp only [StateT.run_bind, StateT.run_pure, WalkPureAux.pure_ok, hd, WalkPureAux.ok_bind]
      | sort _ =>
        refine ⟨_, hm.ins h, ?_⟩
        simp only at hd
        simp only [StateT.run_bind, StateT.run_pure, WalkPureAux.pure_ok, hd, WalkPureAux.ok_bind]
      | const _ _ =>
        refine ⟨_, hm.ins h, ?_⟩
        simp only at hd
        simp only [StateT.run_bind, StateT.run_pure, WalkPureAux.pure_ok, hd, WalkPureAux.ok_bind]
      | natLit _ =>
        refine ⟨_, hm.ins h, ?_⟩
        simp only at hd
        simp only [StateT.run_bind, StateT.run_pure, WalkPureAux.pure_ok, hd, WalkPureAux.ok_bind]
      | strLit _ =>
        refine ⟨_, hm.ins h, ?_⟩
        simp only at hd
        simp only [StateT.run_bind, StateT.run_pure, WalkPureAux.pure_ok, hd, WalkPureAux.ok_bind]

theorem getStore_run (s : σ) : (getStore : AM σ Store).run s = .ok (IndCtx.store s, s) := rfl

/-- **(1b) below saturation**: the model's `bvarB` answers the header field `st.lbr e`. So `lbr = 0` is bounded and
`0 < lbr < satLbr` is not (`looseBVarsBoundedFast_run`). -/
theorem bvarB_run_unsat {s : σ} {e : Handle} (hv : ((IndCtx.store s).viewE? e).isSome = true)
    (hu : (IndCtx.store s).lbr e ≠ satLbr) (fuel : Nat) :
    (bvarB (σ := σ) fuel e).run s = .ok ((IndCtx.store s).lbr e, s) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv
  unfold bvarB
  rw [StateT.run_bind, getStore_run, WalkPureAux.ok_bind]
  simp only [hw]
  rw [ite_eq_right (by simpa using hu)]
  rfl

/-- **(1b) at saturation**: the model's `bvarB` answers the memo-free bound (the walk never runs out of fuel). -/
theorem bvarB_run_sat {s : σ} (hwf : (IndCtx.store s).WF) {e : Handle}
    (hv : ((IndCtx.store s).viewE? e).isSome = true) (h32 : e < 2 ^ 32) (hu : (IndCtx.store s).lbr e = satLbr) :
    (bvarB (σ := σ) coreWalkFuel e).run s = .ok (bvP (IndCtx.store s) e, s) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv
  obtain ⟨m', -, r⟩ := bvGo_run (σ := σ) hwf coreWalkFuel e ∅ hv (WalkPureAux.lt_fuel h32)
    (WalkPureAux.memo_empty _)
  unfold bvarB
  rw [StateT.run_bind, getStore_run, WalkPureAux.ok_bind]
  simp only [hw]
  rw [ite_eq_left (by simpa using hu)]
  simp only [StateT.run_bind, r, WalkPureAux.ok_bind, StateT.run_pure, WalkPureAux.pure_ok]

/-- The bound the model reads: the header field, or at saturation the memo-free bound. -/
def bvAns (st : Store) (e : Handle) : Nat := if st.lbr e = satLbr then bvP st e else st.lbr e

theorem bvarB_run {s : σ} (hwf : (IndCtx.store s).WF) {e : Handle}
    (hv : ((IndCtx.store s).viewE? e).isSome = true) (h32 : e < 2 ^ 32) :
    (bvarB (σ := σ) coreWalkFuel e).run s = .ok (bvAns (IndCtx.store s) e, s) := by
  unfold bvAns
  by_cases hu : (IndCtx.store s).lbr e = satLbr
  · rw [ite_eq_left hu]; exact bvarB_run_sat hwf hv h32 hu
  · rw [ite_eq_right hu]; exact bvarB_run_unsat hv hu _

theorem looseBVarsBoundedFast_run {s : σ} (hwf : (IndCtx.store s).WF) {e : Handle}
    (hv : ((IndCtx.store s).viewE? e).isSome = true) (h32 : e < 2 ^ 32) :
    (looseBVarsBoundedFast (σ := σ) coreWalkFuel 0 e).run s = .ok (decide (bvAns (IndCtx.store s) e ≤ 0), s) := by
  unfold looseBVarsBoundedFast
  rw [StateT.run_bind, bvarB_run hwf hv h32, WalkPureAux.ok_bind]
  rfl

theorem hasFvarFast_run {s : σ} {e : Handle} (hv : ((IndCtx.store s).viewE? e).isSome = true) (fuel : Nat) :
    (hasFvarFast (σ := σ) fuel e).run s = .ok ((IndCtx.store s).hasFV e, s) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv
  unfold hasFvarFast
  rw [StateT.run_bind, getStore_run, WalkPureAux.ok_bind]
  simp only [hw]
  rfl

/-! ## (1c) the callee's question: a loose bvar of relative index below `w` -/

/-- Every bvar node of a well-formed store has an index below `2^16` (`Node.fits`). -/
theorem bvar_fits {st : Store} (hwf : st.WF) {h : Handle} {j : Nat} (hv : st.viewE? h = some (.bvar j)) :
    j < 2 ^ 16 := by
  obtain ⟨ent, he, hev⟩ := live_ent hv
  have := hwf.fits h ent he
  rw [hev] at this
  simpa [Node.fits] using this

theorem dec_eq_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : decide p = decide q := by
  simp [h]

/-- The header cutoff of `looseBVarInS` (`lbrCut`: an exact range at most `d`) answers what the bound answers. -/
theorem cut_false {st : Store} (hwf : st.WF) {h : Handle} {E : Expr} {d : Nat} (hd : st.decodeE h = some E)
    (hc : lbrCut st h d = true) : some false = some (decide (d < E.bvarBound)) := by
  have hl := ConLecheX86.Link.lbr_spec hwf hd
  simp only [lbrCut, Bool.and_eq_true, decide_eq_true_eq] at hc
  have e := hl.2 hc.1
  have : ¬ d < E.bvarBound := by omega
  simp [this]

/-- **(1c)** `looseBVarInS` on a window `w ≥ 2^16` asks whether the
loose-bvar bound is above `d`. -/
theorem lbi_spec {st : Store} (hwf : st.WF) {w : Nat} (hw : 2 ^ 16 ≤ w) :
    ∀ {E : Expr} {h : Handle} {d : Nat}, st.decodeE h = some E →
      looseBVarInS st w h d = some (decide (d < E.bvarBound)) := by
  intro E
  induction E with
  | bvar j =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => exact cut_false hwf hd hc
    · have hv := ConLecheX86.Link.decodeE_bvar_inv hd
      have hj := bvar_fits hwf hv
      rw [hv]
      simp only [Expr.bvarBound, Option.some.injEq]
      by_cases h1 : d ≤ j
      · simp [h1, show j < d + w by omega, show d < j + 1 by omega]
      · simp [h1, show ¬ d < j + 1 by omega]
  | fvar idx T _ =>
    intro h d hd
    rw [looseBVarInS]
    split
    · simp [Expr.bvarBound]
    · obtain ⟨ty, hv, -, -⟩ := ConLecheX86.Link.decodeE_fvar_inv hd
      rw [hv]; simp [Expr.bvarBound]
  | sort u =>
    intro h d hd
    rw [looseBVarInS]
    split
    · simp [Expr.bvarBound]
    · obtain ⟨uh, hv, -, -⟩ := ConLecheX86.Link.decodeE_sort_inv hd
      rw [hv]; simp [Expr.bvarBound]
  | const n us =>
    intro h d hd
    rw [looseBVarInS]
    split
    · simp [Expr.bvarBound]
    · obtain ⟨nh, ush, hv, -⟩ := ConLecheX86.Link.decodeE_const_inv hd
      rw [hv]; simp [Expr.bvarBound]
  | lit l =>
    intro h d hd
    rw [looseBVarInS]
    split
    · simp [Expr.bvarBound]
    · cases l with
      | natVal v => rw [ConLecheX86.Link.decodeE_natLit_inv hd]; simp [Expr.bvarBound]
      | strVal x =>
        obtain ⟨sh, hv, -, -⟩ := ConLecheX86.Link.decodeE_strLit_inv hd
        rw [hv]; simp [Expr.bvarBound]
      | byteArrayVal x =>
        obtain ⟨sh, hv, -, -, -⟩ := ConLecheX86.Link.decodeE_byteLit_inv hd
        rw [hv]; simp [Expr.bvarBound]
  | app F A ihf iha =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => exact cut_false hwf hd hc
    · obtain ⟨f, a, hv, hf, ha, hdf, hda⟩ := ConLecheX86.Link.decodeE_app_inv hd
      simp only [hv, hf, ha, ↓reduceIte, ihf hdf, iha hda]
      have key : decide (d < (Expr.app F A).bvarBound) = (decide (d < F.bvarBound) || decide (d < A.bvarBound)) := by
        rw [← Bool.decide_or]; exact dec_eq_iff (by simp only [Expr.bvarBound]; omega)
      rw [key]; cases decide (d < F.bvarBound) <;> rfl
  | lam T B iht ihb =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => exact cut_false hwf hd hc
    · obtain ⟨ty, b, hv, hty, hb, hdt, hdb⟩ := ConLecheX86.Link.decodeE_lam_inv hd
      simp only [hv, hty, hb, ↓reduceIte, iht hdt, ihb hdb]
      have key : decide (d < (Expr.lam T B).bvarBound) =
          (decide (d < T.bvarBound) || decide (d + 1 < B.bvarBound)) := by
        rw [← Bool.decide_or]; exact dec_eq_iff (by simp only [Expr.bvarBound]; omega)
      rw [key]; cases decide (d < T.bvarBound) <;> rfl
  | forallE T B iht ihb =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => exact cut_false hwf hd hc
    · obtain ⟨ty, b, hv, hty, hb, hdt, hdb⟩ := ConLecheX86.Link.decodeE_forallE_inv hd
      simp only [hv, hty, hb, ↓reduceIte, iht hdt, ihb hdb]
      have key : decide (d < (Expr.forallE T B).bvarBound) =
          (decide (d < T.bvarBound) || decide (d + 1 < B.bvarBound)) := by
        rw [← Bool.decide_or]; exact dec_eq_iff (by simp only [Expr.bvarBound]; omega)
      rw [key]; cases decide (d < T.bvarBound) <;> rfl
  | letE T V B iht ihv ihb =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => exact cut_false hwf hd hc
    · obtain ⟨ty, v, b, hv, hty, hvl, hb, hdt, hdv, hdb⟩ := ConLecheX86.Link.decodeE_letE_inv hd
      simp only [hv, hty, hvl, hb, ↓reduceIte, iht hdt, ihv hdv, ihb hdb]
      have key : decide (d < (Expr.letE T V B).bvarBound) =
          (decide (d < T.bvarBound) || (decide (d < V.bvarBound) || decide (d + 1 < B.bvarBound))) := by
        rw [← Bool.decide_or, ← Bool.decide_or]; exact dec_eq_iff (by simp only [Expr.bvarBound]; omega)
      rw [key]; cases decide (d < T.bvarBound) <;> cases decide (d < V.bvarBound) <;> rfl
  | proj n ix S ih =>
    intro h d hd
    rw [looseBVarInS]
    split
    · next hc => exact cut_false hwf hd hc
    · obtain ⟨nh, eh, hv, -, he, -, hde⟩ := ConLecheX86.Link.decodeE_proj_inv hd
      simp only [hv, he, ↓reduceIte, ih hde]
      rfl

/-- **(1c) at the text's call** (`has_loose_bvar_in(0, 2^32 - 1, s)`): the callee answers `false` exactly when the
memoized walk's answer, the memo-free bound, is `0`. -/
theorem lbi_zero {st : Store} (hwf : st.WF) {h : Handle} (hv : (st.viewE? h).isSome = true) :
    looseBVarInS st (2 ^ 32 - 1) h 0 = some (decide (0 < bvP st h)) := by
  obtain ⟨E, hE⟩ := dec_of_view hwf hv
  rw [lbi_spec hwf (by decide) hE, bvP_of_dec hE]

/-! ## The model's `streamClosed` -/

/-- What `streamClosed s g` answers on a well-formed store. -/
def closedB (st : Store) (s g : Handle) : Bool := decide (bvAns st s ≤ 0) && !st.hasFV s && !st.hasFV g

/-- **The model's run**: at every `σ` whose store is well formed, `streamClosed s g` of two live expression nodes
returns `closedB st s g` and leaves the state as it was. -/
theorem streamClosed_run {s0 : σ} (hwf : (IndCtx.store s0).WF) {s g : Handle}
    (hs : ((IndCtx.store s0).viewE? s).isSome = true) (hg : ((IndCtx.store s0).viewE? g).isSome = true) :
    (streamClosed (σ := σ) s g).run s0 = .ok (closedB (IndCtx.store s0) s g, s0) := by
  obtain ⟨ws, hws⟩ := Option.isSome_iff_exists.mp hs
  have h32 := (ConLecheX86.Prove.Store.handle_bounds hwf (WalkPureAux.node_of_viewE hws)).2
  unfold streamClosed
  rw [StateT.run_bind, looseBVarsBoundedFast_run hwf hs h32, WalkPureAux.ok_bind]
  unfold closedB
  cases hb : decide (bvAns (IndCtx.store s0) s ≤ 0)
  · rfl
  · simp only [ite_true]
    rw [StateT.run_bind, hasFvarFast_run hs, WalkPureAux.ok_bind]
    cases hf : (IndCtx.store s0).hasFV s
    · simp only [Bool.false_eq_true, ite_false]
      rw [StateT.run_bind, hasFvarFast_run hg, WalkPureAux.ok_bind]
      rfl
    · rfl

end ModelRuns

/-! ## Part 2: the machine -/

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.F2.Prove.F5.Read ConLecheX86.Prove.Exit

/-- LBV's table at the state block `S` with some words: the length and the invariant kept (what `lbvReadC`'s post
hands back). -/
def LbvAny (x : LbvArgs) (S : BitVec 64) : SepProp :=
  ∃∗ ws' : List (BitVec 64), ⌜ws'.length = lbvWords ∧ LbvImg.OK ⟨x.li.base, ws'⟩ x.st⌝ ∗
    LbvImg.cells ⟨x.li.base, ws'⟩ S

/-- The table as handed over is one such table. -/
theorem cells_any {x : LbvArgs} {S : BitVec 64} (hlen : x.li.ws.length = lbvWords) (hok : x.li.OK x.st) :
    x.li.cells S ⊢ LbvAny x S := by
  unfold LbvAny
  exact Entails.sepExists_right x.li.ws (SepProp.pure_intro ⟨hlen, hok⟩)

/-- The handed-over table weakened to some table, in the fifth place of a cut's memory. -/
theorem lbv_weak {x : LbvArgs} {S : BitVec 64} {M1 M2 M3 M4 R : SepProp} (hlen : x.li.ws.length = lbvWords)
    (hok : x.li.OK x.st) :
    (M1 ∗ M2 ∗ (M3 ∗ M4 ∗ (x.li.cells S ∗ R))) ⊢ (M1 ∗ M2 ∗ (M3 ∗ M4 ∗ (LbvAny x S ∗ R))) :=
  sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (cells_any hlen hok)))))

/-- `lbvReadC`'s post is the reader's cells beside some table. -/
theorem post_eq (A : SepProp) (x : LbvArgs) (S : BitVec 64) :
    (∃∗ ws' : List (BitVec 64), ⌜ws'.length = lbvWords ∧ LbvImg.OK ⟨x.li.base, ws'⟩ x.st⌝ ∗
      (A ∗ LbvImg.cells ⟨x.li.base, ws'⟩ S)) = A ∗ LbvAny x S := by
  unfold LbvAny
  rw [SepProp.sepConj_sepExists]
  congr 1
  funext ws'
  exact (sepConj_pure_left_comm _ _ _).symm

variable [XHost]

/-- **The contract of `ib_stream_closed(rdi s, rsi g)`**: the arena
words, the stack-limit word and the stack area from `lo` up to the entry's `rsp` handed over and back; `rax` = the
Boolean the model's `streamClosed s g` returns, on every model state whose store is `st`, the state left as it was;
or a give-up (has_loose_bvar_in's stack guard). `lo + 32 ≤ rsp`: the function is unguarded and uses 32 bytes of the
area at `RANGE_SAT` (rdi, rsi, a pad word, the callee's return slot).
Lent LBV: the callee `has_loose_bvar_in` is `lbvReadC`, so this contract follows
`lbvReadC` by exactly `lbvReadC`'s delta over `readC`: LBV's cells in `pre`, the three LBV facts appended to `args`,
`lbvReadC`'s existential `post`, `x.li.acc` appended to `acc`; `res` and `ends` as they were. -/
def closedC : Contract LbvArgs where
  pre x t := LbvCells x t
  args x t := ConLecheX86.Prove.Store.StoreImgOK2 x.st x.img ∧ x.lo.toNat + 64 ≤ x.lim.toNat ∧
    x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat ∧
    (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧ (x.st.decodeE t.regs.rsi.toBitVec.toNat).isSome ∧
    x.li.ws.length = lbvWords ∧ x.li.base.toNat + 8 * lbvWords ≤ 2 ^ 64 ∧ x.li.OK x.st
  post x t _ := ∃∗ ws' : List (BitVec 64),
    ⌜ws'.length = lbvWords ∧ LbvImg.OK ⟨x.li.base, ws'⟩ x.st⌝ ∗
      (RdCells x.toRdArgs t ∗ LbvImg.cells ⟨x.li.base, ws'⟩ t.regs.r14.toBitVec)
  res x t s := ∃ b : Bool, (∀ {σ : Type} [IndCtx σ] (s0 : σ), IndCtx.store s0 = x.st →
      (streamClosed (σ := σ) t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat).run s0 = .ok (b, s0)) ∧
    s.regs.rax.toBitVec.toNat = b.toNat
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK t.regs.r15.toBitVec (4 * x.img.us.length) ∧ RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧
    StackArea x.lo t.regs.rsp.toBitVec ∧ x.li.acc t.regs.r14.toBitVec

inductive Cut | entry | fv | no

/-- What holds at every cut: the frame, the image, the arguments' facts, the access facts. -/
def Base (x : RdArgs) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  ConLecheX86.Prove.Store.StoreImgOK2 x.st x.img ∧ x.lo.toNat + 64 ≤ x.lim.toNat ∧
  x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat ∧
  (x.st.viewE? t.regs.rdi.toBitVec.toNat).isSome ∧ (x.st.viewE? t.regs.rsi.toBitVec.toNat).isSome ∧
  RdOK s.regs.r15.toBitVec (4 * x.img.us.length) ∧ RdOK (s.regs.r14.toBitVec + 56#64) 8 ∧
  StackArea x.lo s.regs.rsp.toBitVec ∧ RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 32) (32 + 8) ∧
  WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 32) (32 + 8) ∧ RdOK s.regs.rsp.toBitVec 8

/-- The memory at every cut: the return cell, the 32 bytes below it (the pushes' grant), the rest of the stack
area, the arena words and the stack-limit word, the caller's frame. -/
def CMem (x : RdArgs) (R : SepProp) (ra : Int64) (s : MachineData) : DataMem → Prop :=
  SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 32) 32 ∗
    (memRegion x.lo (s.regs.rsp.toBitVec.toNat - 32 - x.lo.toNat) ∗
      ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim)) ∗ R))

abbrev eS (t : MachineData) : Nat := t.regs.rdi.toBitVec.toNat
abbrev gS (t : MachineData) : Nat := t.regs.rsi.toBitVec.toNat

def cuts (x : LbvArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_stream_closed" | .fv => "ib_stream_closed__fv" | .no => "ib_stream_closed__no"
  pre
    | .entry => fun s => Base x.toRdArgs t s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧
        (x.li.ws.length = lbvWords ∧ x.li.base.toNat + 8 * lbvWords ≤ 2 ^ 64 ∧ x.li.OK x.st ∧
          x.li.acc s.regs.r14.toBitVec)
    | .fv => fun s => Base x.toRdArgs t s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        bvAns x.st (eS t) = 0
    | .no => fun s => Base x.toRdArgs t s ∧ closedB x.st (eS t) (gS t) = false
  mem
    | .entry => fun s => CMem x.toRdArgs (x.li.cells s.regs.r14.toBitVec ∗ R) ra s
    | .fv => fun s => CMem x.toRdArgs (LbvAny x s.regs.r14.toBitVec ∗ R) ra s
    | .no => fun s => CMem x.toRdArgs (LbvAny x s.regs.r14.toBitVec ∗ R) ra s
  meas
    | .entry => fun _ => 3
    | .fv => fun _ => 2
    | .no => fun _ => 1

/-- The model's run at every model state whose store is `x.st`: the result Boolean of the contract. -/
theorem res_of {x : LbvArgs} {t st : MachineData} (hok : ConLecheX86.Prove.Store.StoreImgOK2 x.st x.img)
    (hve : (x.st.viewE? (eS t)).isSome = true) (hvg : (x.st.viewE? (gS t)).isSome = true) {b : Bool}
    (hb : closedB x.st (eS t) (gS t) = b) (hax : st.regs.rax.toBitVec.toNat = b.toNat) :
    closedC.res x t.noMem st.noMem := by
  refine ⟨b, fun {σ} _ s0 hs0 => ?_, hax⟩
  have h := streamClosed_run (σ := σ) (s0 := s0) (by rw [hs0]; exact hok.wf) (by rw [hs0]; exact hve)
    (by rw [hs0]; exact hvg)
  rw [hs0, hb] at h
  exact h

omit [XHost] in
/-- The memory at a cut, with the stack area joined again: the contract's `post` beside the return cell. -/
theorem join_area {x : RdArgs} {L R : SepProp} {ra r B S : BitVec 64} (hlo : x.lo.toNat + 32 ≤ r.toNat) :
    ((r ↦₆₄ ra) ∗ memRegion (r - 32#64) 32 ∗ (memRegion x.lo (r.toNat - 32 - x.lo.toNat) ∗
        ((X86WP.Heap.pointsToWords32 B x.img.us) ∗ ((S + 56#64) ↦₆₄ x.lim)) ∗ (L ∗ R))) ⊢
      memRegion r 8 ∗ (((X86WP.Heap.pointsToWords32 B x.img.us) ∗ ((S + 56#64) ↦₆₄ x.lim) ∗ memRegion x.lo (r.toNat - x.lo.toNat)) ∗ L) ∗
        R := by
  rw [memRegion_split_below (n := 32) hlo]
  refine SepProp.entails_trans (SepProp.sepConj_mono_left (pointsTo64_memRegion _ _)) ?_
  xent

/-- A return of `ib_stream_closed`: what the contract's outcome asks, from the result and the memory at a cut. -/
theorem ret_out {x : LbvArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : closedC.res x t.noMem st.noMem) (hlo : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 32#64) 32 ∗
      (memRegion x.lo (t.regs.rsp.toBitVec.toNat - 32 - x.lo.toNat) ∗
        ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us) ∗ ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim)) ∗
          (LbvAny x t.regs.r14.toBitVec ∗ R))) :
    closedC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [closedC, RdCells, MachineData.noMem, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  rw [post_eq]
  exact SepProp.Satisfies.mono (join_area (x := x.toRdArgs) hlo) hm

open ConLecheX86.F2.Prove.F11.StreamClosedCode in
theorem r_no {k : Nat} (hk : XInfixAt code k) (x : LbvArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (closedC.Outcome 0 x R ra t) .no := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hok, hlim, hlo, hve, hvg, hr15, hr14, harea, hrd, hwr, hrR⟩, hcl⟩ := hpre
  unfold CMem at hmem ⊢
  xrun hk
  xend
  rw [hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
  exact ret_out (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
    (res_of hok hve hvg hcl rfl) (hsp ▸ hlo) hm

/-! ### The header bits in the forms the stepper leaves -/

omit [XHost] in
/-- A header unit is the low half of the header word `hdrAt` (the unit zero-extended). -/
theorem hdr_unit (us : List (BitVec 32)) (h : Nat) :
    BitVec.setWidth 32 (ConLecheX86.Prove.Store.hdrAt us h) = us.getD h 0#32 := by
  show BitVec.setWidth 32 (BitVec.setWidth 64 (us.getD h 0#32)) = us.getD h 0#32
  apply BitVec.eq_of_toNat_eq
  have := (us.getD h 0#32).isLt
  simp only [BitVec.toNat_setWidth]
  omega

omit [XHost] in
/-- `testl $256` of a header word: bit 8 (F_FVAR), in place. -/
theorem bit8_toNat (w : BitVec 64) :
    (BitVec.setWidth 32 w &&& 256#32).toNat = ConLecheX86.Prove.Store.fld w 8 1 * 2 ^ 8 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    show (256 : Nat) % 2 ^ 32 = (2 ^ 1 - 1) * 2 ^ 8 by decide,
    X86WP.Heap.land_shifted_mask _ 1 8 rfl, X86WP.Heap.fld_mod_low (by decide)]
  rfl

omit [XHost] in
theorem fld8_lt (w : BitVec 64) : ConLecheX86.Prove.Store.fld w 8 1 < 2 := by
  unfold ConLecheX86.Prove.Store.fld; exact Nat.mod_lt _ (by decide)

omit [XHost] in
/-- F_FVAR set in the header word of a live node (`testl $256` not zero): the node has an fvar. -/
theorem fv_of_bit {st : Store} {img : ConLecheX86.Prove.Store.StoreImg2}
    (hok : ConLecheX86.Prove.Store.StoreImgOK2 st img) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hb : (img.us.getD h 0#32 &&& 256#32 == 0#32) = false) : st.hasFV h = true := by
  have e : (ConLecheX86.Prove.Store.fld (ConLecheX86.Prove.Store.hdrAt img.us h) 8 1 = 1) = (st.hasFV h = true) :=
    hdr_fv hok hv
  rw [← hdr_unit] at hb
  generalize ConLecheX86.Prove.Store.hdrAt img.us h = W at hb e
  have hne : BitVec.setWidth 32 W &&& 256#32 ≠ 0#32 := by simpa using hb
  have hl := fld8_lt W
  have h1 : ConLecheX86.Prove.Store.fld W 8 1 = 1 := by
    rcases Nat.lt_or_ge (ConLecheX86.Prove.Store.fld W 8 1) 1 with h0 | h0
    · exfalso; apply hne; apply BitVec.eq_of_toNat_eq
      have h00 : ConLecheX86.Prove.Store.fld W 8 1 = 0 := by omega
      rw [bit8_toNat, h00]; rfl
    · omega
  rw [← e]; exact h1

omit [XHost] in
/-- F_FVAR clear in the header word of a live node (`testl $256` zero): the node has no fvar. -/
theorem nofv_of_bit {st : Store} {img : ConLecheX86.Prove.Store.StoreImg2}
    (hok : ConLecheX86.Prove.Store.StoreImgOK2 st img) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hb : img.us.getD h 0#32 &&& 256#32 = 0#32) : st.hasFV h = false := by
  have e : (ConLecheX86.Prove.Store.fld (ConLecheX86.Prove.Store.hdrAt img.us h) 8 1 = 1) = (st.hasFV h = true) :=
    hdr_fv hok hv
  rw [← hdr_unit] at hb
  generalize ConLecheX86.Prove.Store.hdrAt img.us h = W at hb e
  have h0 : ConLecheX86.Prove.Store.fld W 8 1 = 0 := by
    have := congrArg BitVec.toNat hb
    rw [bit8_toNat] at this; simp only [BitVec.toNat_ofNat] at this; omega
  cases hf : st.hasFV h
  · rfl
  · have : ConLecheX86.Prove.Store.fld W 8 1 = 1 := by rw [e]; exact hf
    omega

omit [XHost] in
theorem closedB_fv1 {st : Store} {e g : Handle} (h : st.hasFV e = true) : closedB st e g = false := by
  simp [closedB, h]

omit [XHost] in
theorem closedB_fv2 {st : Store} {e g : Handle} (h : st.hasFV g = true) : closedB st e g = false := by
  simp [closedB, h]

omit [XHost] in
theorem closedB_true {st : Store} {e g : Handle} (hb : bvAns st e = 0) (h1 : st.hasFV e = false)
    (h2 : st.hasFV g = false) : closedB st e g = true := by
  simp [closedB, hb, h1, h2]

open ConLecheX86.F2.Prove.F11.StreamClosedCode in
theorem r_fv {k : Nat} (hk : XInfixAt code k) (x : LbvArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (closedC.Outcome 0 x R ra t) .fv := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hok, hlim, hlo, hve, hvg, hr15, hr14, harea, hrd, hwr, hrR⟩, hdi, hsi, hbv⟩ := hpre
  unfold CMem at hmem ⊢
  obtain ⟨we, hwe⟩ := Option.isSome_iff_exists.mp hve
  obtain ⟨wg, hwg⟩ := Option.isSome_iff_exists.mp hvg
  obtain ⟨-, hel, he32⟩ := live_bounds hok hwe
  obtain ⟨-, hgl, hg32⟩ := live_bounds hok hwg
  have hdl : s.regs.rdi.toBitVec.toNat + 2 ≤ x.img.us.length := by rw [hdi]; exact hel
  have hd32 : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := by rw [hdi]; exact he32
  have hsl : s.regs.rsi.toBitVec.toNat + 2 ≤ x.img.us.length := by rw [hsi]; exact hgl
  have hs32 : s.regs.rsi.toBitVec.toNat < 2 ^ 32 := by rw [hsi]; exact hg32
  xrun hk
  ·
    have hb : (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 256#32 == 0#32) = false := by assumption
    rw [hdi] at hb
    have hfv := fv_of_bit hok hwe hb
    xcut .no
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hok, hlim, hlo, hve, hvg, hr15, hr14, harea, hrd, hwr, hrR⟩,
        closedB_fv1 hfv⟩
    all_goals first | (unfold CMem; exact hm) | decide
  ·
    have hb : (x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&& 256#32 == 0#32) = false := by assumption
    rw [hsi] at hb
    have hfv := fv_of_bit hok hwg hb
    xcut .no
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hok, hlim, hlo, hve, hvg, hr15, hr14, harea, hrd, hwr, hrR⟩,
        closedB_fv2 hfv⟩
    all_goals first | (unfold CMem; exact hm) | decide
  ·
    have hb1 : x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 256#32 = 0#32 := by assumption
    have hb2 : x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&& 256#32 = 0#32 := by assumption
    rw [hdi] at hb1
    rw [hsi] at hb2
    have hf1 := nofv_of_bit hok hwe hb1
    have hf2 := nofv_of_bit hok hwg hb2
    have hcl : closedB x.st (eS t) (gS t) = true := closedB_true hbv hf1 hf2
    xend
    rw [hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
    exact ret_out (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      (res_of hok hve hvg hcl rfl) (hsp ▸ hlo) hm

omit [XHost] in
theorem sub_toNat {r : BitVec 64} {n : Nat} (h : n ≤ r.toNat) (hn : n < 2 ^ 64) :
    (r - BitVec.ofNat 64 n).toNat = r.toNat - n := by
  have := r.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; omega

omit [XHost] in
theorem call_rsp {r : BitVec 64} : r - 24#64 - 8 = r - BitVec.ofNat 64 32 := by
  show r - 24#64 - 8#64 = r - 32#64
  apply BitVec.eq_of_toNat_eq
  have := r.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The memory at the call: the callee's return slot (the grant's lowest word), its cells and the area below
`rsp - 32`; the pad word and the two pushed words stay in the frame. -/
theorem call_mem {x : RdArgs} {L R : SepProp} {r A B C W S : BitVec 64} (hlo : x.lo.toNat + 32 ≤ r.toNat) :
    ((r - 16#64) ↦₆₄ A ∗ memRegion (r - 32#64) 16 ∗ (r - 8#64) ↦₆₄ B ∗ r ↦₆₄ C ∗
        memRegion x.lo (r.toNat - 32 - x.lo.toNat) ∗ ((X86WP.Heap.pointsToWords32 W x.img.us) ∗ (S + 56#64) ↦₆₄ x.lim) ∗ (L ∗ R)) ⊢
      memRegion (r - 24#64 - 8#64) 8 ∗
        ((((X86WP.Heap.pointsToWords32 W x.img.us) ∗ (S + 56#64) ↦₆₄ x.lim ∗ memRegion x.lo ((r - 24#64 - 8).toNat - x.lo.toNat)) ∗ L) ∗
          ((r - 16#64) ↦₆₄ A ∗ memRegion (r - 24#64) 8 ∗ (r - 8#64) ↦₆₄ B ∗ r ↦₆₄ C ∗ R)) := by
  have e1 : r - 24#64 - 8#64 = r - 32#64 := call_rsp
  have e1' : r - 24#64 - 8 = r - 32#64 := call_rsp
  have e2 : (r - 32#64).toNat = r.toNat - 32 := sub_toNat (by omega) (by decide)
  have hs : memRegion (r - 32#64) 16 = memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8 := by
    rw [show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
    congr 2
    apply BitVec.eq_of_toNat_eq
    have := r.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e1, e1', e2, hs]
  xent

omit [XHost] in
theorem addr_step {r : BitVec 64} {a b : Nat} (hab : b + 8 = a) (ha : a < 2 ^ 64) :
    r - BitVec.ofNat 64 a + 8#64 = r - BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  have := r.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The 32 bytes below `r` as four words. -/
theorem region32 (r : BitVec 64) : memRegion (r - 32#64) 32 =
    memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8)) :=
  calc memRegion (r - 32#64) 32 = memRegion (r - 32#64) (8 + 24) := rfl
    _ = memRegion (r - 32#64) 8 ∗ memRegion (r - 32#64 + 8#64) (8 + 16) := memRegion_split _ 8 24 (by decide)
    _ = memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) (8 + 16) := by
        rw [addr_step (a := 32) (b := 24) rfl (by decide)]
    _ = memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ memRegion (r - 24#64 + 8#64) (8 + 8)) := by
        rw [memRegion_split _ 8 16 (by decide)]
    _ = memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) (8 + 8)) := by
        rw [addr_step (a := 24) (b := 16) rfl (by decide)]
    _ = memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
          (memRegion (r - 16#64) 8 ∗ memRegion (r - 16#64 + 8#64) 8)) := by
        rw [memRegion_split _ 8 8 (by decide)]
    _ = _ := by rw [addr_step (a := 16) (b := 8) rfl (by decide)]

omit [XHost] in
/-- The memory after the call's return and the pops: the grant of 32 bytes again in one piece. -/
theorem ret_mem {x : RdArgs} {L R : SepProp} {r A B C W S : BitVec 64} (hlo : x.lo.toNat + 32 ≤ r.toNat) :
    (memRegion (r - 32#64) 8 ∗ ((((X86WP.Heap.pointsToWords32 W x.img.us) ∗ (S + 56#64) ↦₆₄ x.lim ∗
        memRegion x.lo ((r - 32#64).toNat - x.lo.toNat)) ∗ L) ∗
      ((r - 16#64) ↦₆₄ A ∗ memRegion (r - 24#64) 8 ∗ (r - 8#64) ↦₆₄ B ∗ r ↦₆₄ C ∗ R))) ⊢
    (r ↦₆₄ C) ∗ memRegion (r - 32#64) 32 ∗
      (memRegion x.lo (r.toNat - 32 - x.lo.toNat) ∗ ((X86WP.Heap.pointsToWords32 W x.img.us) ∗ (S + 56#64) ↦₆₄ x.lim) ∗ (L ∗ R)) := by
  have e2 : (r - 32#64).toNat = r.toNat - 32 := sub_toNat (by omega) (by decide)
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (pointsTo64_memRegion _ _)))) ?_
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _)))))) ?_
  rw [e2, region32]
  xent

omit [XHost] in
theorem b_false {v : BitVec 64} {b : Bool} (h : v.toNat = b.toNat) (hz : BitVec.setWidth 32 v = 0#32) :
    b = false := by
  cases b
  · rfl
  · exfalso
    have := congrArg BitVec.toNat hz
    rw [BitVec.toNat_setWidth, h] at this
    exact absurd this (by decide)

omit [XHost] in
theorem b_true {v : BitVec 64} {b : Bool} (h : v.toNat = b.toNat)
    (hz : (BitVec.setWidth 32 v == 0#32) = false) : b = true := by
  cases b
  · exfalso
    have hv : BitVec.setWidth 32 v = 0#32 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, h]; rfl
    rw [hv] at hz; exact absurd hz (by decide)
  · rfl

omit [XHost] in
/-- `movzwl 2(%r15,%rdi,4)` of a live node's header unit, widened: the node's `lbr` field. -/
theorem lbr_load {st : Store} {img : ConLecheX86.Prove.Store.StoreImg2}
    (hok : ConLecheX86.Prove.Store.StoreImgOK2 st img) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    (BitVec.setWidth 32 (BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16))).toNat = st.lbr h := by
  have e : ConLecheX86.Prove.Store.fld (ConLecheX86.Prove.Store.hdrAt img.us h) 16 16 = st.lbr h := hdr_lbr hok hv
  rw [← e]
  simp only [ConLecheX86.Prove.Store.fld, ConLecheX86.Prove.Store.hdrAt, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  show (img.us.getD h 0#32).toNat / 2 ^ 16 % 2 ^ 16 % 2 ^ 32 = (img.us.getD h 0#32).toNat % 2 ^ 64 / 2 ^ 16 % 2 ^ 16
  have := (img.us.getD h 0#32).isLt
  omega

omit [XHost] in
theorem toNat_ne_of_beq {w n : Nat} {v : BitVec w} (hn : n < 2 ^ w) (h : (v == BitVec.ofNat w n) = false) :
    v.toNat ≠ n := by
  intro he
  have : v = BitVec.ofNat w n := BitVec.eq_of_toNat_eq (by rw [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn])
  simp [this] at h

omit [XHost] in
theorem bvAns_zero {st : Store} {e : Handle} (h : st.lbr e = 0) : bvAns st e = 0 := by
  have hne : (0 : Nat) ≠ satLbr := by decide
  simp [bvAns, h, hne]

omit [XHost] in
theorem bvAns_sat {st : Store} {e : Handle} (h : st.lbr e = satLbr) : bvAns st e = bvP st e := by
  simp [bvAns, h]

omit [XHost] in
theorem closedB_lbr {st : Store} {e g : Handle} (h0 : st.lbr e ≠ 0) (hs : st.lbr e ≠ satLbr) :
    closedB st e g = false := by
  have : bvAns st e = st.lbr e := by simp [bvAns, hs]
  have h1 : decide (bvAns st e ≤ 0) = false := by rw [this]; exact decide_eq_false (by omega)
  unfold closedB; rw [h1, Bool.false_and, Bool.false_and]

omit [XHost] in
theorem closedB_pos {st : Store} {e g : Handle} (h : 0 < bvAns st e) : closedB st e g = false := by
  have h1 : decide (bvAns st e ≤ 0) = false := decide_eq_false (by omega)
  unfold closedB; rw [h1, Bool.false_and, Bool.false_and]

omit [XHost] in
theorem any_absorb' {A R : SepProp} {m} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

open ConLecheX86.F2.Prove.F11.StreamClosedCode in
theorem r_entry {k : Nat} (hk : XInfixAt code k)
    (hhlb : hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (x : LbvArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (closedC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hok, hlim, hlo, hve, hvg, hr15, hr14, harea, hrd, hwr, hrR⟩, hdi, hsi, hal,
    hlen, hbase, hliok, hlacc⟩ := hpre
  unfold CMem at hmem ⊢
  obtain ⟨we, hwe⟩ := Option.isSome_iff_exists.mp hve
  obtain ⟨wg, hwg⟩ := Option.isSome_iff_exists.mp hvg
  obtain ⟨-, hel, he32⟩ := live_bounds hok hwe
  obtain ⟨-, hgl, hg32⟩ := live_bounds hok hwg
  have hdl : s.regs.rdi.toBitVec.toNat + 2 ≤ x.img.us.length := by rw [hdi]; exact hel
  have hd32 : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := by rw [hdi]; exact he32
  have hsl : s.regs.rsi.toBitVec.toNat + 2 ≤ x.img.us.length := by rw [hsi]; exact hgl
  have hs32 : s.regs.rsi.toBitVec.toNat < 2 ^ 32 := by rw [hsi]; exact hg32
  have hL := lbr_load hok hwe
  rw [← hdi] at hL
  xrun hk
  ·
    have hz : BitVec.setWidth 32 (BitVec.setWidth 16 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)) =
        0#32 := by assumption
    have hl : x.st.lbr (eS t) = 0 := by
      show x.st.lbr t.regs.rdi.toBitVec.toNat = 0
      rw [← hdi, ← hL, hz]; rfl
    xcut .fv
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hok, hlim, hlo, hve, hvg, hr15, hr14, harea, hrd, hwr, hrR⟩, hdi, hsi,
        bvAns_zero hl⟩
    all_goals first | (unfold CMem; exact Satisfies.mono (lbv_weak hlen hliok) hm) | decide
  ·
    have hz : (BitVec.setWidth 32 (BitVec.setWidth 16 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)) ==
        0#32) = false := by assumption
    have hn : (BitVec.setWidth 32 (BitVec.setWidth 16 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)) ==
        65535#32) = false := by assumption
    have h0 := toNat_ne_of_beq (by decide) hz
    have h1 := toNat_ne_of_beq (by decide) hn
    rw [hL, hdi] at h0 h1
    xcut .no
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hok, hlim, hlo, hve, hvg, hr15, hr14, harea, hrd, hwr, hrR⟩,
        closedB_lbr h0 h1⟩
    all_goals first | (unfold CMem; exact Satisfies.mono (lbv_weak hlen hliok) hm) | decide
  ·
    have hsat : BitVec.setWidth 32 (BitVec.setWidth 16 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)) =
        65535#32 := by assumption
    have hls : x.st.lbr (eS t) = satLbr := by
      show x.st.lbr t.regs.rdi.toBitVec.toNat = satLbr
      rw [← hdi, ← hL, hsat]; rfl
    have hr32 : 32 ≤ s.regs.rsp.toBitVec.toNat := by omega
    have e24 := sub_toNat (r := s.regs.rsp.toBitVec) (n := 24) (by omega) (by decide)
    refine X86WP.Mech.wpS_callR' (x := x) (D := 8)
      (F := (s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rsi.toBitVec ∗ memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗
        (s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ R)
      (by xtgt) hhlb (by omega) (by decide) ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
    case hmem =>
      simp only [hasLooseBVarInC, lbvReadC, LbvCells, RdCells, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      exact call_mem hlo
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; rw [e24]; omega
    case hdf => exact hdf
    case hargs =>
      refine ⟨hok, hlim, hlen, hbase, hliok, ?_⟩
      show (x.st.decodeE s.regs.rdi.toBitVec.toNat).isSome = true
      rw [hdi]
      obtain ⟨E, hE⟩ := dec_of_view hok.wf hve
      rw [hE]; rfl
    case hacc =>
      refine ⟨hr15, hr14, ?_, hlacc⟩
      show StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8)
      rw [call_rsp]
      exact StackArea.below harea (by omega)
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8)
      rw [call_rsp]
      exact StackArea.guard (slack := 0) (StackArea.below harea (by omega))
        (by rw [sub_toNat (by omega) (by decide)]; omega)
    case hend =>
      intro ra' a' s3 hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans hends hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept,
        any_absorb' (any_absorb' (any_absorb' (any_absorb' hm')))⟩))
    case hret =>
      intro s3 hres
      obtain ⟨b, hb, hax⟩ := hres
      have hb' : looseBVarInS x.st (2 ^ 32 - 1) s.regs.rdi.toBitVec.toNat 0 = some b := by rw [← hb]; rfl
      rw [hdi, lbi_zero hok.wf hve] at hb'
      have hbb : decide (0 < bvP x.st (eS t)) = b := Option.some.inj hb'
      simp only [hasLooseBVarInC, lbvReadC, RdCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [post_eq]
      have hax' : s3.regs.rax.toBitVec.toNat = b.toNat := hax
      xrun hk
      ·
        have hz : BitVec.setWidth 32 s3.regs.rax.toBitVec = 0#32 := by assumption
        have hbf := b_false hax' hz
        have hbp : bvP x.st (eS t) = 0 := by
          rw [hbf] at hbb; have := of_decide_eq_false hbb; omega
        xcut .fv
        · exact ⟨⟨hsp, hsaved, rfl, hkept, hok, hlim, hlo, hve, hvg, hr15, hr14, harea, hrd, hwr, hrR⟩, hdi, hsi,
            by rw [bvAns_sat hls]; exact hbp⟩
        all_goals first | (unfold CMem; exact Satisfies.mono (ret_mem (x := x.toRdArgs) hlo) hm) | decide
      ·
        have hz : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := by assumption
        have hbt := b_true hax' hz
        have hbp : 0 < bvP x.st (eS t) := by
          rw [hbt] at hbb; exact of_decide_eq_true hbb
        xcut .no
        · exact ⟨⟨hsp, hsaved, rfl, hkept, hok, hlim, hlo, hve, hvg, hr15, hr14, harea, hrd, hwr, hrR⟩,
            closedB_pos (by rw [bvAns_sat hls]; exact hbp)⟩
        all_goals first | (unfold CMem; exact Satisfies.mono (ret_mem (x := x.toRdArgs) hlo) hm) | decide

omit [XHost] in
/-- The memory at the entry: the caller's (empty) reservation dropped, the 32 bytes of the pushes taken from the
top of the stack area. -/
theorem entry_mem {x : RdArgs} {L R : SepProp} {r C W S : BitVec 64} (hlo : x.lo.toNat + 32 ≤ r.toNat) :
    ((r ↦₆₄ C) ∗ memRegion (r - BitVec.ofNat 64 0) 0 ∗
        ((((X86WP.Heap.pointsToWords32 W x.img.us) ∗ ((S + 56#64) ↦₆₄ x.lim) ∗ memRegion x.lo (r.toNat - x.lo.toNat)) ∗ L) ∗ R)) ⊢
      (r ↦₆₄ C) ∗ memRegion (r - BitVec.ofNat 64 32) 32 ∗
        (memRegion x.lo (r.toNat - 32 - x.lo.toNat) ∗ ((X86WP.Heap.pointsToWords32 W x.img.us) ∗ ((S + 56#64) ↦₆₄ x.lim)) ∗ (L ∗ R)) := by
  rw [memRegion_zero, SepProp.emp_sepConj, memRegion_split_below (n := 32) hlo]
  xent

open ConLecheX86.F2.Prove.F11.StreamClosedCode in
theorem closed_meets_code {k : Nat} (hk : XInfixAt code k)
    (hhlb : hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in")) :
    closedC.Meets 0 (Kraken.Labels.label! "ib_stream_closed") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨hok, hlim, hlo, hde, hdg, hlen, hbase, hliok⟩ := hargs
  obtain ⟨hr15, hr14, harea, hlacc⟩ := hacc
  have hmem' : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
      ((((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us) ∗ ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ x.li.cells t.regs.r14.toBitVec) ∗ R) := hmem
  have hg := StackArea.guard (slack := 32) harea hlo
  exact (cuts x R ra t).runs_label (fun
      | .entry => r_entry hk hhlb x R ra t
      | .fv => r_fv hk x R ra t
      | .no => r_no hk x R ra t) .entry rfl
    ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hok, hlim, hlo,
      WalkPureAux.viewE_isSome_of_decodeE hde, WalkPureAux.viewE_isSome_of_decodeE hdg, hr15, hr14, harea,
      hg.1, hg.2, StackOK.ret hstk (by decide)⟩, rfl, rfl, hal, hlen, hbase, hliok, hlacc⟩
    (Satisfies.mono (entry_mem (x := x.toRdArgs) hlo) hmem')

omit [XHost] in
/-- The block is the reader's reading of the pinned text. -/
theorem code_eq_text' : F2.Prove.F11.StreamClosedCode.code = ConLecheX86.Text.F2.fn.ib_stream_closed :=
  F2.Prove.F11.StreamClosedCode.code_eq_text

/-- **`ib_stream_closed` meets its contract.** The code the reader reads from the pinned text of
`ib_stream_closed`, placed anywhere in any host program, meets `closedC` with reservation `0` whenever the code at
`has_loose_bvar_in` meets `hasLooseBVarInC` with reservation `0`: for every store image in memory (`StoreImgOK2`) and
live expression handles `s` in `rdi` and `g` in `rsi`, with 32 bytes of the stack area free below `rsp`, the call
returns with the System V registers kept, the cells handed back, and `rax` the Boolean `b` with
`(streamClosed s g).run s0 = .ok (b, s0)` on every model state `s0` whose store is the image's; or it ends at a
give-up of the callee with `r14`, `r15`, DF and the caller's frame kept. -/
theorem ib_stream_closed_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_stream_closed k)
    (hhlb : hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in")) :
    closedC.Meets 0 (Kraken.Labels.label! "ib_stream_closed") :=
  closed_meets_code (code_eq_text' ▸ hk) hhlb

end ConLecheX86.F2.Prove.F11.StreamClosed
