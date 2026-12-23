import ConLecheX86Text.F11Stream1
import ConLecheX86.Prove.F5.ReadC
import ConLecheX86.M4b.StreamRecs
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.Prove.Store.StoreLemmas
import X86WP.Heap.Field
import X86WP.Loop.Tactic
import X86WP.Mech.CallRoom
import Kraken.X64.Parser

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLeche

set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.StreamClosed

/-! ## (1a) the header word of a live node -/

theorem live_ent {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    ∃ ent, st.nodes[h]? = some ent ∧ ent.node = .e v :=
  ConLecheX86.Prove.Store.node?_eq_some (WalkPureAux.node_of_viewE hv)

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

/-! ## The model's `streamClosed` -/

end ModelRuns

/-! ## Part 2: the machine -/

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.F5.Read ConLecheX86.Prove.Exit

variable [XHost]

/-! ### The header bits in the forms the stepper leaves -/

end ConLecheX86.Prove.F11.StreamClosed
