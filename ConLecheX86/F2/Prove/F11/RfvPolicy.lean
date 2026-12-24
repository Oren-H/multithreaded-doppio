-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.M3k.Model
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Roots.Prove.View.RBitsIntern
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.RfvPolicy

open Kraken.X64

namespace ConLecheX86.F2.Prove.F11.Replace
open_if_ns ConLecheX86.Prove.F11.Replace
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Link

/-! ## 1. `FvMapOK` -/

/-! ## 2. The unfolding facts -/

section Unfold

variable {f : FvMap} {h : Handle} {st : Store}

theorem rfv_fvar {i : Nat} {ty : Handle} (hv : st.viewE? h = some (.fvar i ty)) (hi : i < 2 ^ 29) :
    rfv f h st =
      match fvAt f i st with
      | none => none
      | some (some r, st') => some (r, st')
      | some (none, st') => some (h, st') := by
  rw [rfv.eq_def f h st, hv]; dsimp only; rw [ite_eq_left hi]; try rfl

/-- At a name the walk gives up. -/
theorem rfv_name {i : Nat} {ty : Handle} (hv : st.viewE? h = some (.fvar i ty)) (hi : ¬ i < 2 ^ 29) : rfv f h st = none := by
  rw [rfv.eq_def f h st, hv]; dsimp only; rw [ite_eq_right hi]

theorem rfv_app {a b : Handle} (hv : st.viewE? h = some (.app a b)) (ha : a < h) (hb : b < h) :
    rfv f h st =
      match rfv f a st with
      | none => none
      | some (a2, st) =>
      match rfv f b st with
      | none => none
      | some (b2, st) => st.mkApp2 a2 b2 := by
  rw [rfv.eq_def f h st, hv]; dsimp only; rw [ite_eq_left ha, ite_eq_left hb]; try rfl

theorem rfv_lam {t b : Handle} (hv : st.viewE? h = some (.lam t b)) (ht : t < h) (hb : b < h) :
    rfv f h st =
      match rfv f t st with
      | none => none
      | some (t2, st) =>
      match rfv f b st with
      | none => none
      | some (b2, st) => st.mkLam2 t2 b2 := by
  rw [rfv.eq_def f h st, hv]; dsimp only; rw [ite_eq_left ht, ite_eq_left hb]; try rfl

theorem rfv_pi {t b : Handle} (hv : st.viewE? h = some (.forallE t b)) (ht : t < h) (hb : b < h) :
    rfv f h st =
      match rfv f t st with
      | none => none
      | some (t2, st) =>
      match rfv f b st with
      | none => none
      | some (b2, st) => st.mkForallE2 t2 b2 := by
  rw [rfv.eq_def f h st, hv]; dsimp only; rw [ite_eq_left ht, ite_eq_left hb]; try rfl

theorem rfv_let {t v b : Handle} (hv : st.viewE? h = some (.letE t v b)) (ht : t < h) (hv' : v < h)
    (hb : b < h) :
    rfv f h st =
      match rfv f t st with
      | none => none
      | some (t2, st) =>
      match rfv f v st with
      | none => none
      | some (v2, st) =>
      match rfv f b st with
      | none => none
      | some (b2, st) => st.mkLetE2 t2 v2 b2 := by
  rw [rfv.eq_def f h st, hv]; dsimp only; rw [ite_eq_left ht, ite_eq_left hv', ite_eq_left hb]; try rfl

theorem rfv_proj {s : Handle} {i : Nat} {x : Handle} (hv : st.viewE? h = some (.proj s i x)) (hx : x < h) :
    rfv f h st =
      match rfv f x st with
      | none => none
      | some (x2, st) => st.mkProj2 s i x2 := by
  rw [rfv.eq_def f h st, hv]; dsimp only; rw [ite_eq_left hx]; try rfl

theorem rfv_bvar {i : Nat} (hv : st.viewE? h = some (.bvar i)) : rfv f h st = some (h, st) := by
  rw [rfv.eq_def f h st, hv]; try rfl

theorem rfv_sort {u : Handle} (hv : st.viewE? h = some (.sort u)) : rfv f h st = some (h, st) := by
  rw [rfv.eq_def f h st, hv]; try rfl

theorem rfv_const {n us : Handle} (hv : st.viewE? h = some (.const n us)) : rfv f h st = some (h, st) := by
  rw [rfv.eq_def f h st, hv]; try rfl

theorem rfv_natLit {k : Nat} (hv : st.viewE? h = some (.natLit k)) : rfv f h st = some (h, st) := by
  rw [rfv.eq_def f h st, hv]; try rfl

theorem rfv_strLit {s : Handle} (hv : st.viewE? h = some (.strLit s)) : rfv f h st = some (h, st) := by
  rw [rfv.eq_def f h st, hv]; try rfl

theorem rfv_leaf {v : NodeE} (hv : st.viewE? h = some v) (hl : ConLecheX86.Prove.F11.Replace.IsLeafR v) : rfv f h st = some (h, st) := by
  cases v <;> simp only [ConLecheX86.Prove.F11.Replace.IsLeafR] at hl
  · exact rfv_bvar hv
  · exact rfv_sort hv
  · exact rfv_const hv
  · exact rfv_natLit hv
  · exact rfv_strLit hv

theorem rfv_none (hv : st.viewE? h = none) : rfv f h st = none := by
  rw [rfv.eq_def f h st, hv]; try rfl

/-! The guards from `Store.WF` (the `'` forms). -/

theorem lt_of_wf_app {a b : Handle} (hwf : st.WF2) (hv : st.viewE? h = some (.app a b)) : a < h ∧ b < h := by
  have hk := hwf.toWF.kids_lt (node?_of_viewE hv)
  exact ⟨hk a (by simp [Node.kids]), hk b (by simp [Node.kids])⟩

theorem lt_of_wf_lam {t b : Handle} (hwf : st.WF2) (hv : st.viewE? h = some (.lam t b)) : t < h ∧ b < h := by
  have hk := hwf.toWF.kids_lt (node?_of_viewE hv)
  exact ⟨hk t (by simp [Node.kids]), hk b (by simp [Node.kids])⟩

theorem lt_of_wf_pi {t b : Handle} (hwf : st.WF2) (hv : st.viewE? h = some (.forallE t b)) : t < h ∧ b < h := by
  have hk := hwf.toWF.kids_lt (node?_of_viewE hv)
  exact ⟨hk t (by simp [Node.kids]), hk b (by simp [Node.kids])⟩

theorem lt_of_wf_let {t v b : Handle} (hwf : st.WF2) (hv : st.viewE? h = some (.letE t v b)) :
    t < h ∧ v < h ∧ b < h := by
  have hk := hwf.toWF.kids_lt (node?_of_viewE hv)
  exact ⟨hk t (by simp [Node.kids]), hk v (by simp [Node.kids]), hk b (by simp [Node.kids])⟩

theorem lt_of_wf_proj {s : Handle} {i : Nat} {x : Handle} (hwf : st.WF2) (hv : st.viewE? h = some (.proj s i x)) :
    x < h := by
  have hk := hwf.toWF.kids_lt (node?_of_viewE hv)
  exact hk x (by simp [Node.kids])

theorem rfv_app' {a b : Handle} (hwf : st.WF2) (hv : st.viewE? h = some (.app a b)) :
    rfv f h st =
      match rfv f a st with
      | none => none
      | some (a2, st) =>
      match rfv f b st with
      | none => none
      | some (b2, st) => st.mkApp2 a2 b2 :=
  rfv_app hv (lt_of_wf_app hwf hv).1 (lt_of_wf_app hwf hv).2

theorem rfv_lam' {t b : Handle} (hwf : st.WF2) (hv : st.viewE? h = some (.lam t b)) :
    rfv f h st =
      match rfv f t st with
      | none => none
      | some (t2, st) =>
      match rfv f b st with
      | none => none
      | some (b2, st) => st.mkLam2 t2 b2 :=
  rfv_lam hv (lt_of_wf_lam hwf hv).1 (lt_of_wf_lam hwf hv).2

theorem rfv_pi' {t b : Handle} (hwf : st.WF2) (hv : st.viewE? h = some (.forallE t b)) :
    rfv f h st =
      match rfv f t st with
      | none => none
      | some (t2, st) =>
      match rfv f b st with
      | none => none
      | some (b2, st) => st.mkForallE2 t2 b2 :=
  rfv_pi hv (lt_of_wf_pi hwf hv).1 (lt_of_wf_pi hwf hv).2

theorem rfv_let' {t v b : Handle} (hwf : st.WF2) (hv : st.viewE? h = some (.letE t v b)) :
    rfv f h st =
      match rfv f t st with
      | none => none
      | some (t2, st) =>
      match rfv f v st with
      | none => none
      | some (v2, st) =>
      match rfv f b st with
      | none => none
      | some (b2, st) => st.mkLetE2 t2 v2 b2 :=
  rfv_let hv (lt_of_wf_let hwf hv).1 (lt_of_wf_let hwf hv).2.1 (lt_of_wf_let hwf hv).2.2

theorem rfv_proj' {s : Handle} {i : Nat} {x : Handle} (hwf : st.WF2) (hv : st.viewE? h = some (.proj s i x)) :
    rfv f h st =
      match rfv f x st with
      | none => none
      | some (x2, st) => st.mkProj2 s i x2 :=
  rfv_proj hv (lt_of_wf_proj hwf hv)

theorem fvAt_hole {ctx : NestCtx} {prog : List NestHole} {n i : Nat} :
    fvAt (.holeImg ctx prog n) i st = holeS ctx prog n i st := by
  rw [fvAt.eq_def]; try rfl

theorem fvAt_key {ds holes : List Handle} {i : Nat} :
    fvAt (.keyMap ds holes) i st = some (nestKeyMap ds holes i, st) := by
  rw [fvAt.eq_def]; try rfl

theorem fvAt_erase {i : Nat} :
    fvAt .erase i st =
      match st.mkLZero2 with
      | none => none
      | some (z, st) =>
      match st.mkSort2 z with
      | none => none
      | some (s, st) =>
      match st.mkFVar2 i s with
      | none => none
      | some (v, st) => some (some v, st) := by
  rw [fvAt.eq_def]; try rfl

theorem fvAt_canon {pfvs : List Handle} {i : Nat} : fvAt (.canon pfvs) i st = some (pfvs[i]?, st) := by
  rw [fvAt.eq_def]; try rfl

theorem holeS_zero {ctx : NestCtx} {prog : List NestHole} {i : Nat} :
    holeS ctx prog 0 i st =
      if ctx.nP ≤ i ∧ i < ctx.hiAt 0 then
        match st.mkConst2 (ctx.names.getD (i - ctx.nP) default) ctx.lvls with
        | none => none
        | some (hd, st) =>
        match mkAppNWF2 st hd ctx.params with
        | none => none
        | some (r, st) => some (some r, st)
      else some (none, st) := by
  rw [holeS.eq_def]; try rfl

theorem holeS_succ {ctx : NestCtx} {prog : List NestHole} {n i : Nat} :
    holeS ctx prog (n + 1) i st =
      if i = ctx.hiAt n then
        match rfvList (.holeImg ctx prog n) (prog.getD n default).key.ds st with
        | none => none
        | some (ds, st) =>
        match st.mkConst2 (prog.getD n default).key.cname (prog.getD n default).key.lvls with
        | none => none
        | some (hd, st) =>
        match mkAppNWF2 st hd ds with
        | none => none
        | some (r, st) => some (some r, st)
      else holeS ctx prog n i st := by
  rw [holeS.eq_def]; try rfl

theorem rfvList_nil : rfvList f [] st = some ([], st) := by
  rw [rfvList.eq_def]; try rfl

theorem rfvList_cons {x : Handle} {xs : List Handle} :
    rfvList f (x :: xs) st =
      match rfv f x st with
      | none => none
      | some (y, st) =>
      match rfvList f xs st with
      | none => none
      | some (ys, st) => some (y :: ys, st) := by
  rw [rfvList.eq_def]; try rfl

end Unfold

namespace RfvAux

open_if_ns ConLecheX86.Prove.F11.Replace.RfvAux
def Re {α : Type} (Q : Store → α → Prop) (run : Store → Option (α × Store)) (st : Store) : Prop :=
  ∀ r st1, run st = some (r, st1) →
    st1.WF2 ∧ Ext st st1 ∧ Q st1 r ∧ (∀ st2, Ext st1 st2 → st2.WF2 → run st2 = some (r, st2)) ∧
      ConLecheX86.Prove.View.RStep st st1

theorem Re.congr {α : Type} {Q : Store → α → Prop} {run run' : Store → Option (α × Store)} {st : Store}
    (h : Re Q run st) (he : ∀ s, Ext st s → run' s = run s) : Re Q run' st := by
  intro r st1 hr
  rw [he st (Ext.refl _)] at hr
  obtain ⟨a, b, c, d, e⟩ := h r st1 hr
  exact ⟨a, b, c, fun st2 hx hw => by rw [he st2 (b.trans hx)]; exact d st2 hx hw, e⟩

theorem Re.bind {α β : Type} {Q1 : Store → α → Prop} {Q2 : Store → β → Prop}
    {run1 : Store → Option (α × Store)} {run2 : α × Store → Option (β × Store)} {st : Store}
    (h1 : Re Q1 run1 st)
    (h2 : ∀ a sa, run1 st = some (a, sa) → sa.WF2 → Ext st sa → Q1 sa a → Re Q2 (fun s => run2 (a, s)) sa) :
    Re Q2 (fun s => (run1 s).bind run2) st := by
  intro r st1 hr
  obtain ⟨⟨a, sa⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨w1, x1, q1, rw1, s1⟩ := h1 a sa e1
  obtain ⟨w2, x2, q2, rw2, s2⟩ := h2 a sa e1 w1 x1 q1 r st1 e2
  refine ⟨w2, x1.trans x2, q2, fun st2 hx hw => ?_, ConLecheX86.Prove.View.RStep.trans x1 s1 s2⟩
  show (run1 st2).bind run2 = _
  rw [rw1 st2 (x2.trans hx) hw, Option.bind_some]
  exact rw2 st2 hx hw

theorem Re.map {α β : Type} {Q1 : Store → α → Prop} {Q2 : Store → β → Prop}
    {run : Store → Option (α × Store)} {g : α → β} {st : Store} (h : Re Q1 run st)
    (hq : ∀ s a, Ext st s → s.WF2 → Q1 s a → Q2 s (g a)) :
    Re Q2 (fun s => (run s).map (fun p => (g p.1, p.2))) st := by
  intro r st1 hr
  obtain ⟨⟨a, sa⟩, e1, e2⟩ := Option.map_eq_some_iff.mp hr
  cases e2
  obtain ⟨w1, x1, q1, rw1, s1⟩ := h a sa e1
  refine ⟨w1, x1, hq sa a x1 w1 q1, fun st2 hx hw => ?_, s1⟩
  show (run st2).map _ = _
  rw [rw1 st2 hx hw]; rfl

theorem Re.pure {α : Type} {Q : Store → α → Prop} {a : α} {st : Store} (hwf : st.WF2) (hq : Q st a) :
    Re Q (fun s => some (a, s)) st := by
  intro r st1 hr
  cases hr
  exact ⟨hwf, Ext.refl _, hq, fun st2 _ _ => rfl, ConLecheX86.Prove.View.RStep.refl _⟩

theorem intern_found {st st2 : Store} {v : Node} {r : Handle} (h2 : st2.WF2) (hx : Ext st st2)
    (hn : st.node? r = some v) : st2.intern2 v = some (r, st2) := by
  have hn2 := hx.node? hn
  have hidx : st2.index[v]? = some r := (h2.index v r).mpr hn2
  unfold Store.intern2; rw [hidx]

theorem RStep_intern2 {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF2) (hk : st.KidsOK v)
    (hi : st.intern2 v = some (h, st')) : ConLecheX86.Prove.View.RStep st st' := by
  refine ⟨?_, ?_, ?_, ConLecheX86.F2.Prove.View.storeStepR_intern hwf.toWF hk hi⟩ <;>
    rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, rfl, rfl⟩ <;> rfl

/-- `Walk.internE_ext` at `internE2`. -/
theorem internE2_ext {st st' : Store} {v : NodeE} {r : Handle} (hwf : st.WF2)
    (hi : st.internE2 v = some (r, st')) : Ext st st' := by
  rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact Ext.refl _
  · exact ConLecheX86.Link.addNode2_ext hwf.toWF _

theorem Re.internE {st : Store} {v : NodeE} (hwf : st.WF2) (hk : st.KidsOK (.e v)) :
    Re ConLecheX86.Prove.F11.Replace.RfvAux.ROK (fun s => s.internE2 v) st := by
  intro r st1 hr
  obtain ⟨w, x, n, -⟩ := intern2_spec_WF2 hwf hk hr
  exact ⟨w, x, Walk.decodeE_isSome_view w.toWF (Walk.viewE_of_nodeE n),
    fun st2 hx hw => intern_found hw hx n, RStep_intern2 hwf hk hr⟩

/-- The maker of a variable, with its door. -/
theorem Re.mkFVar {st : Store} {i : Nat} {ty : Handle} (hwf : st.WF2) (hk : st.KidsOK (.e (.fvar i ty))) :
    Re ROK (fun s => s.mkFVar2 i ty) st := by
  by_cases hi : i < 2 ^ 29
  · exact Re.congr (Re.internE hwf hk) (fun s _ => by unfold Store.mkFVar2; exact ite_eq_left hi)
  · intro r st1 hr
    exact absurd (mkFVar2_ok hr).1 hi

theorem Re.internL {st : Store} {v : NodeL} (hwf : st.WF2) (hk : st.KidsOK (.l v)) :
    Re (fun s r => (s.decodeL r).isSome) (fun s => s.internL2 v) st := by
  intro r st1 hr
  obtain ⟨w, x, n, -⟩ := intern2_spec_WF2 hwf hk hr
  exact ⟨w, x, decodeL_isSome_of_view w.toWF (viewL_of_node n), fun st2 hx hw => intern_found hw hx n,
    RStep_intern2 hwf hk hr⟩

/-! ### The models in bind form (at every store where the node is the same) -/

section BindForm

variable {f : FvMap} {h : Handle} {s : Store}

theorem rfv_fvar_b {i : Nat} {ty : Handle} (hv : s.viewE? h = some (.fvar i ty)) (hi : i < 2 ^ 29) :
    rfv f h s = (fvAt f i s).map (fun p => (p.1.getD h, p.2)) := by
  rw [rfv_fvar hv hi]; rcases fvAt f i s with _ | ⟨_ | r, s1⟩ <;> rfl

theorem rfv_app_b {a b : Handle} (hv : s.viewE? h = some (.app a b)) (ha : a < h) (hb : b < h) :
    rfv f h s = (rfv f a s).bind (fun p => (rfv f b p.2).bind (fun q => q.2.mkApp2 p.1 q.1)) := by
  rw [rfv_app hv ha hb]
  rcases rfv f a s with _ | ⟨a2, s1⟩
  · rfl
  · dsimp only [Option.bind_some]; rcases rfv f b s1 with _ | ⟨b2, s2⟩ <;> rfl

theorem rfv_lam_b {t b : Handle} (hv : s.viewE? h = some (.lam t b)) (ht : t < h) (hb : b < h) :
    rfv f h s = (rfv f t s).bind (fun p => (rfv f b p.2).bind (fun q => q.2.mkLam2 p.1 q.1)) := by
  rw [rfv_lam hv ht hb]
  rcases rfv f t s with _ | ⟨a2, s1⟩
  · rfl
  · dsimp only [Option.bind_some]; rcases rfv f b s1 with _ | ⟨b2, s2⟩ <;> rfl

theorem rfv_pi_b {t b : Handle} (hv : s.viewE? h = some (.forallE t b)) (ht : t < h) (hb : b < h) :
    rfv f h s = (rfv f t s).bind (fun p => (rfv f b p.2).bind (fun q => q.2.mkForallE2 p.1 q.1)) := by
  rw [rfv_pi hv ht hb]
  rcases rfv f t s with _ | ⟨a2, s1⟩
  · rfl
  · dsimp only [Option.bind_some]; rcases rfv f b s1 with _ | ⟨b2, s2⟩ <;> rfl

theorem rfv_let_b {t v b : Handle} (hv : s.viewE? h = some (.letE t v b)) (ht : t < h) (hv' : v < h)
    (hb : b < h) :
    rfv f h s = (rfv f t s).bind (fun p => (rfv f v p.2).bind (fun q => (rfv f b q.2).bind
      (fun w => w.2.mkLetE2 p.1 q.1 w.1))) := by
  rw [rfv_let hv ht hv' hb]
  rcases rfv f t s with _ | ⟨a2, s1⟩
  · rfl
  · dsimp only [Option.bind_some]; rcases rfv f v s1 with _ | ⟨b2, s2⟩
    · rfl
    · dsimp only [Option.bind_some]; rcases rfv f b s2 with _ | ⟨c2, s3⟩ <;> rfl

theorem rfv_proj_b {sn : Handle} {i : Nat} {x : Handle} (hv : s.viewE? h = some (.proj sn i x)) (hx : x < h) :
    rfv f h s = (rfv f x s).bind (fun p => p.2.mkProj2 sn i p.1) := by
  rw [rfv_proj hv hx]
  rcases rfv f x s with _ | ⟨a2, s1⟩ <;> rfl

theorem rfvList_cons_b {x : Handle} {xs : List Handle} :
    rfvList f (x :: xs) s = (rfv f x s).bind (fun p => (rfvList f xs p.2).map (fun q => (p.1 :: q.1, q.2))) := by
  rw [rfvList_cons]
  rcases rfv f x s with _ | ⟨y, s1⟩
  · rfl
  · dsimp only [Option.bind_some]; rcases rfvList f xs s1 with _ | ⟨ys, s2⟩ <;> rfl

theorem fvAt_erase_b {i : Nat} :
    fvAt .erase i s = s.mkLZero2.bind (fun p => (p.2.mkSort2 p.1).bind
      (fun q => (q.2.mkFVar2 i q.1).map (fun w => (some w.1, w.2)))) := by
  rw [fvAt_erase]
  rcases s.mkLZero2 with _ | ⟨z, s1⟩
  · rfl
  · dsimp only [Option.bind_some]; rcases s1.mkSort2 z with _ | ⟨so, s2⟩
    · rfl
    · dsimp only [Option.bind_some]; rcases s2.mkFVar2 i so with _ | ⟨v, s3⟩ <;> rfl

theorem holeS_zero_pos {ctx : NestCtx} {prog : List NestHole} {i : Nat} (c : ctx.nP ≤ i ∧ i < ctx.hiAt 0) :
    holeS ctx prog 0 i s = (s.mkConst2 (ctx.names.getD (i - ctx.nP) default) ctx.lvls).bind
      (fun p => (mkAppNWF2 p.2 p.1 ctx.params).map (fun q => (some q.1, q.2))) := by
  rw [holeS_zero, ite_eq_left c]
  rcases s.mkConst2 (ctx.names.getD (i - ctx.nP) default) ctx.lvls with _ | ⟨hd, s1⟩
  · rfl
  · dsimp only [Option.bind_some]; rcases mkAppNWF2 s1 hd ctx.params with _ | ⟨r, s2⟩ <;> rfl

theorem holeS_zero_neg {ctx : NestCtx} {prog : List NestHole} {i : Nat} (c : ¬(ctx.nP ≤ i ∧ i < ctx.hiAt 0)) :
    holeS ctx prog 0 i s = some (none, s) := by
  rw [holeS_zero, ite_eq_right c]

theorem holeS_succ_pos {ctx : NestCtx} {prog : List NestHole} {n i : Nat} (c : i = ctx.hiAt n) :
    holeS ctx prog (n + 1) i s = (rfvList (.holeImg ctx prog n) (prog.getD n default).key.ds s).bind
      (fun p => (p.2.mkConst2 (prog.getD n default).key.cname (prog.getD n default).key.lvls).bind
        (fun q => (mkAppNWF2 q.2 q.1 p.1).map (fun w => (some w.1, w.2)))) := by
  rw [holeS_succ, ite_eq_left c]
  rcases rfvList (.holeImg ctx prog n) (prog.getD n default).key.ds s with _ | ⟨ds, s1⟩
  · rfl
  · dsimp only [Option.bind_some]; rcases s1.mkConst2 (prog.getD n default).key.cname (prog.getD n default).key.lvls with _ | ⟨hd, s2⟩
    · rfl
    · dsimp only [Option.bind_some]; rcases mkAppNWF2 s2 hd ds with _ | ⟨r, s3⟩ <;> rfl

theorem holeS_succ_neg {ctx : NestCtx} {prog : List NestHole} {n i : Nat} (c : ¬ i = ctx.hiAt n) :
    holeS ctx prog (n + 1) i s = holeS ctx prog n i s := by
  rw [holeS_succ, ite_eq_right c]

theorem mkAppNW_cons_b {hd a : Handle} {as : List Handle} :
    mkAppNWF2 s hd (a :: as) = (s.mkApp2 hd a).bind (fun p => mkAppNWF2 p.2 p.1 as) := by
  show (match s.mkApp2 hd a with | none => none | some (fa, st) => mkAppNWF2 st fa as) = _
  rcases s.mkApp2 hd a with _ | ⟨fa, s1⟩ <;> rfl

end BindForm

/-! ### The induction -/

theorem mkAppNW_re : ∀ (as : List Handle) (hd : Handle) (st : Store), st.WF2 → ConLecheX86.Prove.F11.Replace.RfvAux.ROK st hd → ConLecheX86.Prove.F11.Replace.RfvAux.LOK st as →
    Re ConLecheX86.Prove.F11.Replace.RfvAux.ROK (fun s => mkAppNWF2 s hd as) st
  | [], hd, st, hwf, hh, _ => Re.congr (Re.pure hwf hh) (fun s _ => rfl)
  | a :: as, hd, st, hwf, hh, has => by
    refine Re.congr ?_ (fun s _ => mkAppNW_cons_b)
    refine Re.bind (Re.internE hwf ⟨hh, has a List.mem_cons_self⟩) fun fa sa _ wa xa qa => ?_
    exact mkAppNW_re as fa sa wa qa (fun x hx => isSome_decodeE_ext xa (has x (List.mem_cons_of_mem _ hx)))

theorem rfv_re_of (f : FvMap) (hfv : ∀ i st, st.WF2 → FvMapOK st f → Re ConLecheX86.Prove.F11.Replace.RfvAux.OOK (fvAt f i) st) :
    ∀ h st, st.WF2 → FvMapOK st f → (st.decodeE h).isSome → Re ConLecheX86.Prove.F11.Replace.RfvAux.ROK (rfv f h) st := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro st hwf hok hd
  obtain ⟨v, hv⟩ := Walk.view_of_isSome hd
  cases v with
  | bvar i => exact Re.congr (Re.pure hwf hd) (fun s hx => rfv_bvar (hx.viewE? hv))
  | sort u => exact Re.congr (Re.pure hwf hd) (fun s hx => rfv_sort (hx.viewE? hv))
  | const n us => exact Re.congr (Re.pure hwf hd) (fun s hx => rfv_const (hx.viewE? hv))
  | natLit k => exact Re.congr (Re.pure hwf hd) (fun s hx => rfv_natLit (hx.viewE? hv))
  | strLit x => exact Re.congr (Re.pure hwf hd) (fun s hx => rfv_strLit (hx.viewE? hv))
  | fvar i ty =>
    by_cases hi : i < 2 ^ 29
    case neg => intro r st1 hr; rw [rfv_name hv hi] at hr; cases hr
    refine Re.congr (Re.map (g := fun o => o.getD h) (hfv i st hwf hok) ?_) (fun s hx => rfv_fvar_b (hx.viewE? hv) hi)
    intro s o hx _ ho
    cases o with
    | none => exact isSome_decodeE_ext hx hd
    | some r => exact ho r rfl
  | app a b =>
    obtain ⟨ha, hb⟩ := lt_of_wf_app hwf hv
    obtain ⟨ka, kb⟩ := Walk.kids_app hwf.toWF hv
    refine Re.congr ?_ (fun s hx => rfv_app_b (hx.viewE? hv) ha hb)
    refine Re.bind (ih a ha st hwf hok ka) fun a2 sa _ wa xa qa => ?_
    refine Re.bind (ih b hb sa wa ((fun hx => ConLecheX86.Prove.F11.Replace.FvMapOK.mono hx hok) xa) (isSome_decodeE_ext xa kb)) fun b2 sb _ wb xb qb => ?_
    exact Re.internE wb ⟨isSome_decodeE_ext xb qa, qb⟩
  | lam t b =>
    obtain ⟨ht, hb⟩ := lt_of_wf_lam hwf hv
    obtain ⟨kt, kb⟩ := Walk.kids_lam hwf.toWF hv
    refine Re.congr ?_ (fun s hx => rfv_lam_b (hx.viewE? hv) ht hb)
    refine Re.bind (ih t ht st hwf hok kt) fun a2 sa _ wa xa qa => ?_
    refine Re.bind (ih b hb sa wa ((fun hx => ConLecheX86.Prove.F11.Replace.FvMapOK.mono hx hok) xa) (isSome_decodeE_ext xa kb)) fun b2 sb _ wb xb qb => ?_
    exact Re.internE wb ⟨isSome_decodeE_ext xb qa, qb⟩
  | forallE t b =>
    obtain ⟨ht, hb⟩ := lt_of_wf_pi hwf hv
    obtain ⟨kt, kb⟩ := Walk.kids_forallE hwf.toWF hv
    refine Re.congr ?_ (fun s hx => rfv_pi_b (hx.viewE? hv) ht hb)
    refine Re.bind (ih t ht st hwf hok kt) fun a2 sa _ wa xa qa => ?_
    refine Re.bind (ih b hb sa wa ((fun hx => ConLecheX86.Prove.F11.Replace.FvMapOK.mono hx hok) xa) (isSome_decodeE_ext xa kb)) fun b2 sb _ wb xb qb => ?_
    exact Re.internE wb ⟨isSome_decodeE_ext xb qa, qb⟩
  | letE t x b =>
    obtain ⟨ht, hx', hb⟩ := lt_of_wf_let hwf hv
    obtain ⟨kt, kx, kb⟩ := Walk.kids_letE hwf.toWF hv
    refine Re.congr ?_ (fun s hx => rfv_let_b (hx.viewE? hv) ht hx' hb)
    refine Re.bind (ih t ht st hwf hok kt) fun a2 sa _ wa xa qa => ?_
    refine Re.bind (ih x hx' sa wa ((fun hx => ConLecheX86.Prove.F11.Replace.FvMapOK.mono hx hok) xa) (isSome_decodeE_ext xa kx)) fun b2 sb _ wb xb qb => ?_
    refine Re.bind (ih b hb sb wb ((fun hx => ConLecheX86.Prove.F11.Replace.FvMapOK.mono hx hok) (xa.trans xb)) (isSome_decodeE_ext (xa.trans xb) kb))
      fun c2 sc _ wc xc qc => ?_
    exact Re.internE wc ⟨isSome_decodeE_ext (xb.trans xc) qa, isSome_decodeE_ext xc qb, qc⟩
  | proj sn i x =>
    have hx' := lt_of_wf_proj hwf hv
    obtain ⟨kn, kx⟩ := Walk.kids_proj hwf.toWF hv
    refine Re.congr ?_ (fun s hx => rfv_proj_b (hx.viewE? hv) hx')
    refine Re.bind (ih x hx' st hwf hok kx) fun a2 sa _ wa xa qa => ?_
    exact Re.internE wa ⟨isSome_decodeN_ext xa kn, qa⟩

theorem rfvList_re_of (f : FvMap)
    (hr : ∀ h st, st.WF2 → FvMapOK st f → (st.decodeE h).isSome → Re ConLecheX86.Prove.F11.Replace.RfvAux.ROK (rfv f h) st) :
    ∀ xs st, st.WF2 → FvMapOK st f → ConLecheX86.Prove.F11.Replace.RfvAux.LOK st xs → Re ConLecheX86.Prove.F11.Replace.RfvAux.LOK (rfvList f xs) st
  | [], st, hwf, _, _ => Re.congr (Re.pure hwf (by intro r hr; cases hr)) (fun s _ => rfvList_nil)
  | x :: xs, st, hwf, hok, hxs => by
    refine Re.congr ?_ (fun s _ => rfvList_cons_b)
    refine Re.bind (hr x st hwf hok (hxs x List.mem_cons_self)) fun y sy _ wy xy qy => ?_
    refine Re.map (g := fun ys => y :: ys) (rfvList_re_of f hr xs sy wy ((fun hx => ConLecheX86.Prove.F11.Replace.FvMapOK.mono hx hok) xy)
      (fun z hz => isSome_decodeE_ext xy (hxs z (List.mem_cons_of_mem _ hz)))) ?_
    intro s ys hx _ hys r hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact isSome_decodeE_ext hx qy
    · exact hys r hm

theorem holeS_re (ctx : NestCtx) (prog : List NestHole) :
    ∀ n i st, st.WF2 → FvMapOK st (.holeImg ctx prog n) → Re ConLecheX86.Prove.F11.Replace.RfvAux.OOK (holeS ctx prog n i) st := by
  intro n
  induction n with
  | zero =>
    intro i st hwf hok
    obtain ⟨_, hnames, hlvls, hparams, _⟩ := hok
    by_cases c : ctx.nP ≤ i ∧ i < ctx.hiAt 0
    · refine Re.congr ?_ (fun s _ => holeS_zero_pos c)
      have hmem : ctx.names.getD (i - ctx.nP) default ∈ ctx.names := by
        apply ConLecheX86.Prove.F11.Replace.RfvAux.getD_mem; unfold NestCtx.hiAt at c; omega
      refine Re.bind (Re.internE hwf ⟨hnames _ hmem, hlvls⟩) fun hd sh _ wh xh qh => ?_
      refine Re.map (g := some) (mkAppNW_re ctx.params hd sh wh qh
        (fun x hx => isSome_decodeE_ext xh (hparams x hx))) ?_
      intro s r _ _ hr r' e; cases e; exact hr
    · exact Re.congr (Re.pure hwf (by intro r e; cases e)) (fun s _ => holeS_zero_neg c)
  | succ n ih =>
    intro i st hwf hok
    by_cases c : i = ctx.hiAt n
    · refine Re.congr ?_ (fun s _ => holeS_succ_pos c)
      have hlen : n < prog.length := hok.1
      obtain ⟨hcn, hcl, hcd⟩ := hok.2.2.2.2 _ (ConLecheX86.Prove.F11.Replace.RfvAux.getD_mem hlen)
      have hfv : ∀ i st, st.WF2 → FvMapOK st (.holeImg ctx prog n) →
          Re ConLecheX86.Prove.F11.Replace.RfvAux.OOK (fvAt (.holeImg ctx prog n) i) st :=
        fun i st w o => Re.congr (ih i st w o) (fun s _ => fvAt_hole)
      refine Re.bind (rfvList_re_of _ (rfv_re_of _ hfv) _ st hwf ((fun hm => ConLecheX86.Prove.F11.Replace.FvMapOK.atLevel hok hm) (Nat.le_succ n)) hcd)
        fun ds sd _ wd xd qd => ?_
      refine Re.bind (Re.internE (v := .const (prog.getD n default).key.cname (prog.getD n default).key.lvls) wd
        ⟨isSome_decodeN_ext xd hcn, isSome_decodeLs_ext xd hcl⟩)
        fun hd sh _ wh xh qh => ?_
      refine Re.map (g := some) (mkAppNW_re ds hd sh wh qh (fun x hx => isSome_decodeE_ext xh (qd x hx))) ?_
      intro s r _ _ hr r' e; cases e; exact hr
    · exact Re.congr (ih i st hwf ((fun hm => ConLecheX86.Prove.F11.Replace.FvMapOK.atLevel hok hm) (Nat.le_succ n))) (fun s _ => holeS_succ_neg c)

theorem fvAt_re : ∀ (f : FvMap) (i : Nat) (st : Store), st.WF2 → FvMapOK st f → Re ConLecheX86.Prove.F11.Replace.RfvAux.OOK (fvAt f i) st
  | .holeImg ctx prog n, i, st, hwf, hok => Re.congr (holeS_re ctx prog n i st hwf hok) (fun s _ => fvAt_hole)
  | .keyMap ds holes, i, st, hwf, hok =>
    Re.congr (Re.pure hwf (fun r e => hok r (ConLecheX86.Prove.F11.Replace.RfvAux.nestKeyMap_mem e))) (fun s _ => fvAt_key)
  | .erase, i, st, hwf, _ => by
    refine Re.congr ?_ (fun s _ => fvAt_erase_b)
    refine Re.bind (Re.internL hwf trivial) fun z sz _ wz xz qz => ?_
    refine Re.bind (Re.internE wz qz) fun so ss _ ws xs qs => ?_
    refine Re.map (g := some) (Re.mkFVar ws qs) ?_
    intro s r _ _ hr r' e; cases e; exact hr
  | .canon pfvs, i, st, hwf, hok =>
    Re.congr (Re.pure hwf (fun r e => hok r (List.mem_of_getElem? e))) (fun s _ => fvAt_canon)

theorem rfv_re (f : FvMap) : ∀ h st, st.WF2 → FvMapOK st f → (st.decodeE h).isSome → Re ConLecheX86.Prove.F11.Replace.RfvAux.ROK (rfv f h) st :=
  rfv_re_of f (fvAt_re f)

theorem rfvList_re (f : FvMap) : ∀ xs st, st.WF2 → FvMapOK st f → ConLecheX86.Prove.F11.Replace.RfvAux.LOK st xs → Re ConLecheX86.Prove.F11.Replace.RfvAux.LOK (rfvList f xs) st :=
  rfvList_re_of f (rfv_re f)

end RfvAux

open RfvAux

section GrowsRewalk

variable {f : FvMap} {st st1 : Store}

/-- **GROWS** of `rfv`. -/
theorem rfv_grows {h r : Handle} (hwf : st.WF2) (hok : FvMapOK st f) (hd : (st.decodeE h).isSome)
    (hrun : rfv f h st = some (r, st1)) : st1.WF2 ∧ Ext st st1 ∧ (st1.decodeE r).isSome :=
  let ⟨a, b, c, _⟩ := rfv_re f h st hwf hok hd r st1 hrun; ⟨a, b, c⟩

/-- **REWALK** of `rfv`. -/
theorem rfv_rewalk {h r : Handle} (hwf : st.WF2) (hok : FvMapOK st f) (hd : (st.decodeE h).isSome)
    (hrun : rfv f h st = some (r, st1)) {st2 : Store} (hx : Ext st1 st2) (hw : st2.WF2) :
    rfv f h st2 = some (r, st2) :=
  (rfv_re f h st hwf hok hd r st1 hrun).2.2.2.1 st2 hx hw

/-- **The store facts of `rfv`** (a walk made of interns): the name words, the literal bits, the R clause. -/
theorem rfv_rstep {h r : Handle} (hwf : st.WF2) (hok : FvMapOK st f) (hd : (st.decodeE h).isSome)
    (hrun : rfv f h st = some (r, st1)) : ConLecheX86.Prove.View.RStep st st1 :=
  (rfv_re f h st hwf hok hd r st1 hrun).2.2.2.2

/-- **GROWS** of `fvAt`. -/
theorem fvAt_grows {i : Nat} {o : Option Handle} (hwf : st.WF2) (hok : FvMapOK st f)
    (hrun : fvAt f i st = some (o, st1)) :
    st1.WF2 ∧ Ext st st1 ∧ ∀ r, o = some r → (st1.decodeE r).isSome :=
  let ⟨a, b, c, _⟩ := fvAt_re f i st hwf hok o st1 hrun; ⟨a, b, c⟩

/-- **GROWS** of `rfvList`. -/
theorem rfvList_grows {xs rs : List Handle} (hwf : st.WF2) (hok : FvMapOK st f)
    (hxs : ∀ x ∈ xs, (st.decodeE x).isSome) (hrun : rfvList f xs st = some (rs, st1)) :
    st1.WF2 ∧ Ext st st1 ∧ ∀ r ∈ rs, (st1.decodeE r).isSome :=
  let ⟨a, b, c, _⟩ := rfvList_re f xs st hwf hok hxs rs st1 hrun; ⟨a, b, c⟩

/-- **GROWS** of `mkAppNW`. -/
theorem mkAppNW_grows {hd r : Handle} {as : List Handle} (hwf : st.WF2) (hh : (st.decodeE hd).isSome)
    (has : ∀ x ∈ as, (st.decodeE x).isSome) (hrun : mkAppNWF2 st hd as = some (r, st1)) :
    st1.WF2 ∧ Ext st st1 ∧ (st1.decodeE r).isSome :=
  let ⟨a, b, c, _⟩ := mkAppNW_re as hd st hwf hh has r st1 hrun; ⟨a, b, c⟩

end GrowsRewalk

/-! ### `Stable` -/

/-- A memo entry `h ↦ r` is STABLE at `st`: the memo-free walk from `st` returns `r` and leaves `st` as it is. -/
def Stable (f : FvMap) (st : Store) (h r : Handle) : Prop := rfv f h st = some (r, st)

/-- A run that succeeded starts at a node (so its input decodes). -/
theorem rfv_isSome {f : FvMap} {h : Handle} {st : Store} {p : Handle × Store} (hwf : st.WF2)
    (hrun : rfv f h st = some p) : (st.decodeE h).isSome := by
  cases hv : st.viewE? h with
  | none => rw [rfv_none hv] at hrun; cases hrun
  | some v => exact decodeE_isSome_of_view hwf.toWF hv

/-- A run's result is stable at every well-formed store above its end store. -/
theorem Stable.of_run {f : FvMap} {h r : Handle} {st st1 : Store} (hwf : st.WF2) (hok : FvMapOK st f)
    (hrun : rfv f h st = some (r, st1)) {st2 : Store} (hx : Ext st1 st2) (hw : st2.WF2) : Stable f st2 h r :=
  rfv_rewalk hwf hok (rfv_isSome hwf hrun) hrun hx hw

/-- A run's result is stable at its own end store. -/
theorem Stable.self {f : FvMap} {h r : Handle} {st st1 : Store} (hwf : st.WF2) (hok : FvMapOK st f)
    (hrun : rfv f h st = some (r, st1)) : Stable f st1 h r :=
  Stable.of_run hwf hok hrun (Ext.refl _) (rfv_grows hwf hok (rfv_isSome hwf hrun) hrun).1

/-- A stable entry stays stable as the store grows. -/
theorem Stable.mono {f : FvMap} {h r : Handle} {st : Store} (hs : Stable f st h r) (hwf : st.WF2)
    (hok : FvMapOK st f) {st' : Store} (hx : Ext st st') (hw : st'.WF2) : Stable f st' h r :=
  Stable.of_run hwf hok hs hx hw

namespace RfvAux

open_if_ns ConLecheX86.Prove.F11.Replace.RfvAux

theorem intern_run'F2 (I : IndCtx RState) (hs : ∀ s, I.store s = s.store)
    (hss : ∀ s st, I.setStore s st = { s with store := st }) {σ : RState} {v : Node} {r : Handle} {st' : Store}
    (hi : σ.store.intern2 v = some (r, st')) : @internF2 RState I v σ = .ok (r, { σ with store := st' }) := by
  simp only [Ind.internF2, getStore, setStore, hs, hss, fail, CheckError.exit]
  simp [hi, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Except.bind]

/-- The same for a FIXED-kind node (`chunk2 = false`: app, lam, pi, let, proj, sort, fvar, const, lzero ..., the
makers of `rfv` / `fvAt` / `holeS`) from its find-first `intern2` step. -/
theorem intern_run'F2X (I : IndCtx RState) (hs : ∀ s, I.store s = s.store)
    (hss : ∀ s st, I.setStore s st = { s with store := st }) {σ : RState} {v : Node} {r : Handle} {st' : Store}
    (hi : σ.store.intern2 v = some (r, st')) (hfix : v.chunk2 = false) :
    @internF2 RState I v σ = .ok (r, { σ with store := st' }) :=
  intern_run'F2 I hs hss hi

/-- The block's maker of a variable, run at the plain context. -/
theorem fvar_run'2 (I : IndCtx RState) (hs : ∀ s, I.store s = s.store)
    (hss : ∀ s st, I.setStore s st = { s with store := st }) {σ : RState} {i : Nat} {ty r : Handle} {st' : Store}
    (hi : σ.store.mkFVar2 i ty = some (r, st')) : @internFVarEF2 RState I i ty σ = .ok (r, { σ with store := st' }) := by
  simp only [Ind.internFVarEF2, getStore, setStore, hs, hss, fail, CheckError.exit]
  simp [hi, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Except.bind]

/-- The memo invariant: every entry is stable at the store. -/
def MStable (f : FvMap) (st : Store) (m : Std.HashMap Handle Handle) : Prop :=
  ∀ k r, m[k]? = some r → Stable f st k r

theorem MStable.mono {f : FvMap} {st st' : Store} {m : Std.HashMap Handle Handle} (hm : MStable f st m)
    (hwf : st.WF2) (hok : FvMapOK st f) (hx : Ext st st') (hw : st'.WF2) : MStable f st' m :=
  fun k r hk => (hm k r hk).mono hwf hok hx hw

theorem MStable.insert {f : FvMap} {st : Store} {m : Std.HashMap Handle Handle} (hm : MStable f st m)
    {h r : Handle} (hs : Stable f st h r) : MStable f st (m.insert h r) := by
  intro k r' hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i he; cases hk; rw [← eq_of_beq he]; exact hs
  · exact hm k r' hk

theorem MStable.empty (f : FvMap) (st : Store) : MStable f st ∅ := by
  intro k r hk; rw [Std.HashMap.getElem?_empty] at hk; cases hk

theorem lt_2_32 {st : Store} (hwf : st.WF2) {e : Handle} (hd : (st.decodeE e).isSome) : e < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := Walk.view_of_isSome hd
  have hn := node?_of_viewE hv
  unfold Store.node? at hn
  obtain ⟨ent, he, -⟩ := Option.map_eq_some_iff.mp hn
  have h1 := hwf.toWF.span e ent he
  have h2 := hwf.toWF.top_le
  have h3 := hwf.toWF.cap_le
  have h4 := Node.words_pos ent.node
  simp only [Handle] at *
  omega

theorem mkAppN_run'F2 (I : IndCtx RState) (hs : ∀ s, I.store s = s.store)
    (hss : ∀ s st, I.setStore s st = { s with store := st }) :
    ∀ (as : List Handle) (hd : Handle) (σ : RState) (r : Handle) (st' : Store),
    mkAppNWF2 σ.store hd as = some (r, st') → @mkAppNF2 RState I hd as σ = .ok (r, { σ with store := st' })
  | [], hd, σ, r, st', hrun => by
    simp only [mkAppNWF2, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    rfl
  | a :: as, hd, σ, r, st', hrun => by
    rw [mkAppNW_cons_b] at hrun
    obtain ⟨⟨fa, s1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp hrun
    rw [mkAppNF2.eq_2, Ind.internEF2, ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok (intern_run'F2X I hs hss e1 rfl)]
    exact mkAppN_run'F2 I hs hss as fa { σ with store := s1 } r st' e2

/-- `fvMapAt f` is `fvAt f` at `I`. -/
def FvLink (I : IndCtx RState) (f : FvMap) : Prop :=
  ∀ (i : Nat) (σ : RState) (o : Option Handle) (st' : Store), σ.store.WF2 → FvMapOK σ.store f →
    fvAt f i σ.store = some (o, st') → @fvMapAtF2 RState I f i σ = .ok (o, { σ with store := st' })

theorem rfvGo_run_of (I : IndCtx RState) (hs : ∀ s, I.store s = s.store)
    (hss : ∀ s st, I.setStore s st = { s with store := st }) (f : FvMap) (hfv : FvLink I f) :
    ∀ (fuel : Nat) (h : Handle) (memo : Std.HashMap Handle Handle) (σ : RState) (r : Handle) (st' : Store),
    σ.store.WF2 → FvMapOK σ.store f → h < 3 * fuel → MStable f σ.store memo →
    rfv f h σ.store = some (r, st') →
    ∃ m', MStable f st' m' ∧ @replaceFVarsGoF2 RState I f memo fuel h σ = .ok ((r, m'), { σ with store := st' }) := by
  intro fuel
  induction fuel with
  | zero => intro h memo σ r st' _ _ hlt; simp at hlt
  | succ fuel ih =>
  intro h memo σ r st' hwf hok hlt hm hrun
  have hrun0 := hrun
  have hd := rfv_isSome hwf hrun
  obtain ⟨w, hv⟩ := Walk.view_of_isSome hd
  have hk := WalkPureAux.kids hwf.toWF hv
  have fl := fun {c : Nat} (hc : c + 3 ≤ h) => WalkPureAux.fuel_lt hc hlt
  rw [replaceFVarsGoF2.eq_2, ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok (ConLecheX86.Prove.F11.Replace.RfvAux.view_run' I hs hv)]
  cases w with
  | bvar i => rw [rfv_bvar hv] at hrun; cases hrun; exact ⟨memo, hm, rfl⟩
  | sort u => rw [rfv_sort hv] at hrun; cases hrun; exact ⟨memo, hm, rfl⟩
  | const n us => rw [rfv_const hv] at hrun; cases hrun; exact ⟨memo, hm, rfl⟩
  | natLit k => rw [rfv_natLit hv] at hrun; cases hrun; exact ⟨memo, hm, rfl⟩
  | strLit x => rw [rfv_strLit hv] at hrun; cases hrun; exact ⟨memo, hm, rfl⟩
  | fvar i ty =>
    by_cases hi : i < 2 ^ 29
    case neg => rw [rfv_name hv hi] at hrun; cases hrun
    rw [rfv_fvar_b hv hi] at hrun
    obtain ⟨⟨o, s1⟩, e1, e2⟩ := Option.map_eq_some_iff.mp hrun
    cases e2
    have g := fvAt_grows hwf hok e1
    dsimp only
    rw [ite_eq_left hi, ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok (hfv i σ o s1 hwf hok e1)]
    refine ⟨memo, hm.mono hwf hok g.2.1 g.1, ?_⟩
    cases o <;> rfl
  | app a b =>
    obtain ⟨⟨-, ha3⟩, ⟨-, hb3⟩⟩ := hk
    obtain ⟨ka, kb⟩ := Walk.kids_app hwf.toWF hv
    have ha := WalkPureAux.lt3 ha3
    have hb := WalkPureAux.lt3 hb3
    dsimp only
    cases hmh : memo[h]? with
    | some r0 =>
      have e : rfv f h σ.store = some (r0, σ.store) := hm h r0 hmh
      rw [e] at hrun; cases hrun
      exact ⟨memo, hm, rfl⟩
    | none =>
      dsimp only
      rw [rfv_app_b hv ha hb] at hrun
      obtain ⟨⟨a2, s1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp hrun
      dsimp only at e2
      obtain ⟨⟨b2, s2⟩, e3, e4⟩ := Option.bind_eq_some_iff.mp e2
      dsimp only at e4
      have g1 := rfv_grows hwf hok ka e1
      have g2 := rfv_grows g1.1 ((fun hx => ConLecheX86.Prove.F11.Replace.FvMapOK.mono hx hok) g1.2.1) (isSome_decodeE_ext g1.2.1 kb) e3
      have x3 := internE2_ext g2.1 e4
      have g := rfv_grows hwf hok hd hrun0
      obtain ⟨m1, hm1, r1⟩ := ih a memo σ a2 s1 hwf hok (fl ha3) hm e1
      rw [ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok r1]; dsimp only
      obtain ⟨m2, hm2, r2⟩ := ih b m1 { σ with store := s1 } b2 s2 g1.1 ((fun hx => ConLecheX86.Prove.F11.Replace.FvMapOK.mono hx hok) g1.2.1) (fl hb3) hm1 e3
      rw [ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok r2]; dsimp only
      rw [internAppEF2, Ind.internEF2, ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok (intern_run'F2X I hs hss (σ := { σ with store := s2 }) e4 rfl)]
      exact ⟨_, (hm2.mono g2.1 ((fun hx => ConLecheX86.Prove.F11.Replace.FvMapOK.mono hx hok) (g1.2.1.trans g2.2.1)) x3 g.1).insert (Stable.self hwf hok hrun0), rfl⟩
  | lam a b =>
    obtain ⟨⟨-, ha3⟩, ⟨-, hb3⟩⟩ := hk
    obtain ⟨ka, kb⟩ := Walk.kids_lam hwf.toWF hv
    have ha := WalkPureAux.lt3 ha3
    have hb := WalkPureAux.lt3 hb3
    dsimp only
    cases hmh : memo[h]? with
    | some r0 =>
      have e : rfv f h σ.store = some (r0, σ.store) := hm h r0 hmh
      rw [e] at hrun; cases hrun
      exact ⟨memo, hm, rfl⟩
    | none =>
      dsimp only
      rw [rfv_lam_b hv ha hb] at hrun
      obtain ⟨⟨a2, s1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp hrun
      dsimp only at e2
      obtain ⟨⟨b2, s2⟩, e3, e4⟩ := Option.bind_eq_some_iff.mp e2
      dsimp only at e4
      have g1 := rfv_grows hwf hok ka e1
      have g2 := rfv_grows g1.1 ((fun hx => ConLecheX86.Prove.F11.Replace.FvMapOK.mono hx hok) g1.2.1) (isSome_decodeE_ext g1.2.1 kb) e3
      have x3 := internE2_ext g2.1 e4
      have g := rfv_grows hwf hok hd hrun0
      obtain ⟨m1, hm1, r1⟩ := ih a memo σ a2 s1 hwf hok (fl ha3) hm e1
      rw [ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok r1]; dsimp only
      obtain ⟨m2, hm2, r2⟩ := ih b m1 { σ with store := s1 } b2 s2 g1.1 ((fun hx => ConLecheX86.Prove.F11.Replace.FvMapOK.mono hx hok) g1.2.1) (fl hb3) hm1 e3
      rw [ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok r2]; dsimp only
      rw [internLamEF2, Ind.internEF2, ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok (intern_run'F2X I hs hss (σ := { σ with store := s2 }) e4 rfl)]
      exact ⟨_, (hm2.mono g2.1 ((fun hx => ConLecheX86.Prove.F11.Replace.FvMapOK.mono hx hok) (g1.2.1.trans g2.2.1)) x3 g.1).insert (Stable.self hwf hok hrun0), rfl⟩
  | forallE a b =>
    obtain ⟨⟨-, ha3⟩, ⟨-, hb3⟩⟩ := hk
    obtain ⟨ka, kb⟩ := Walk.kids_forallE hwf.toWF hv
    have ha := WalkPureAux.lt3 ha3
    have hb := WalkPureAux.lt3 hb3
    dsimp only
    cases hmh : memo[h]? with
    | some r0 =>
      have e : rfv f h σ.store = some (r0, σ.store) := hm h r0 hmh
      rw [e] at hrun; cases hrun
      exact ⟨memo, hm, rfl⟩
    | none =>
      dsimp only
      rw [rfv_pi_b hv ha hb] at hrun
      obtain ⟨⟨a2, s1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp hrun
      dsimp only at e2
      obtain ⟨⟨b2, s2⟩, e3, e4⟩ := Option.bind_eq_some_iff.mp e2
      dsimp only at e4
      have g1 := rfv_grows hwf hok ka e1
      have g2 := rfv_grows g1.1 ((fun hx => ConLecheX86.Prove.F11.Replace.FvMapOK.mono hx hok) g1.2.1) (isSome_decodeE_ext g1.2.1 kb) e3
      have x3 := internE2_ext g2.1 e4
      have g := rfv_grows hwf hok hd hrun0
      obtain ⟨m1, hm1, r1⟩ := ih a memo σ a2 s1 hwf hok (fl ha3) hm e1
      rw [ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok r1]; dsimp only
      obtain ⟨m2, hm2, r2⟩ := ih b m1 { σ with store := s1 } b2 s2 g1.1 ((fun hx => ConLecheX86.Prove.F11.Replace.FvMapOK.mono hx hok) g1.2.1) (fl hb3) hm1 e3
      rw [ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok r2]; dsimp only
      rw [internForallEEF2, Ind.internEF2,
        ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok (intern_run'F2X I hs hss (σ := { σ with store := s2 }) e4 rfl)]
      exact ⟨_, (hm2.mono g2.1 ((fun hx => ConLecheX86.Prove.F11.Replace.FvMapOK.mono hx hok) (g1.2.1.trans g2.2.1)) x3 g.1).insert (Stable.self hwf hok hrun0), rfl⟩
  | letE a b c =>
    obtain ⟨⟨-, ha3⟩, ⟨-, hb3⟩, ⟨-, hc3⟩⟩ := hk
    obtain ⟨ka, kb, kc⟩ := Walk.kids_letE hwf.toWF hv
    have ha := WalkPureAux.lt3 ha3
    have hb := WalkPureAux.lt3 hb3
    have hc := WalkPureAux.lt3 hc3
    dsimp only
    cases hmh : memo[h]? with
    | some r0 =>
      have e : rfv f h σ.store = some (r0, σ.store) := hm h r0 hmh
      rw [e] at hrun; cases hrun
      exact ⟨memo, hm, rfl⟩
    | none =>
      dsimp only
      rw [rfv_let_b hv ha hb hc] at hrun
      obtain ⟨⟨a2, s1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp hrun
      dsimp only at e2
      obtain ⟨⟨b2, s2⟩, e3, e4⟩ := Option.bind_eq_some_iff.mp e2
      dsimp only at e4
      obtain ⟨⟨c2, s3⟩, e5, e6⟩ := Option.bind_eq_some_iff.mp e4
      dsimp only at e6
      have g1 := rfv_grows hwf hok ka e1
      have g2 := rfv_grows g1.1 ((fun hx => ConLecheX86.Prove.F11.Replace.FvMapOK.mono hx hok) g1.2.1) (isSome_decodeE_ext g1.2.1 kb) e3
      have g3 := rfv_grows g2.1 ((fun hx => ConLecheX86.Prove.F11.Replace.FvMapOK.mono hx hok) (g1.2.1.trans g2.2.1)) (isSome_decodeE_ext (g1.2.1.trans g2.2.1) kc) e5
      have x4 := internE2_ext g3.1 e6
      have g := rfv_grows hwf hok hd hrun0
      obtain ⟨m1, hm1, r1⟩ := ih a memo σ a2 s1 hwf hok (fl ha3) hm e1
      rw [ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok r1]; dsimp only
      obtain ⟨m2, hm2, r2⟩ := ih b m1 { σ with store := s1 } b2 s2 g1.1 ((fun hx => ConLecheX86.Prove.F11.Replace.FvMapOK.mono hx hok) g1.2.1) (fl hb3) hm1 e3
      rw [ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok r2]; dsimp only
      obtain ⟨m3, hm3, r3⟩ := ih c m2 { σ with store := s2 } c2 s3 g2.1 ((fun hx => ConLecheX86.Prove.F11.Replace.FvMapOK.mono hx hok) (g1.2.1.trans g2.2.1))
        (fl hc3) hm2 e5
      rw [ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok r3]; dsimp only
      rw [internLetEEF2, Ind.internEF2, ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok (intern_run'F2X I hs hss (σ := { σ with store := s3 }) e6 rfl)]
      exact ⟨_, (hm3.mono g3.1 ((fun hx => ConLecheX86.Prove.F11.Replace.FvMapOK.mono hx hok) ((g1.2.1.trans g2.2.1).trans g3.2.1)) x4 g.1).insert
        (Stable.self hwf hok hrun0), rfl⟩
  | proj sn i a =>
    obtain ⟨-, ha3⟩ := hk
    obtain ⟨kn, ka⟩ := Walk.kids_proj hwf.toWF hv
    have ha := WalkPureAux.lt3 ha3
    dsimp only
    cases hmh : memo[h]? with
    | some r0 =>
      have e : rfv f h σ.store = some (r0, σ.store) := hm h r0 hmh
      rw [e] at hrun; cases hrun
      exact ⟨memo, hm, rfl⟩
    | none =>
      dsimp only
      rw [rfv_proj_b hv ha] at hrun
      obtain ⟨⟨a2, s1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp hrun
      dsimp only at e2
      have g1 := rfv_grows hwf hok ka e1
      have x2 := internE2_ext g1.1 e2
      have g := rfv_grows hwf hok hd hrun0
      obtain ⟨m1, hm1, r1⟩ := ih a memo σ a2 s1 hwf hok (fl ha3) hm e1
      rw [ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok r1]; dsimp only
      rw [internProjEF2, Ind.internEF2, ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok (intern_run'F2X I hs hss (σ := { σ with store := s1 }) e2 rfl)]
      exact ⟨_, (hm1.mono g1.1 ((fun hx => ConLecheX86.Prove.F11.Replace.FvMapOK.mono hx hok) g1.2.1) x2 g.1).insert (Stable.self hwf hok hrun0), rfl⟩

theorem rfvTop_run_of (I : IndCtx RState) (hs : ∀ s, I.store s = s.store)
    (hss : ∀ s st, I.setStore s st = { s with store := st }) (f : FvMap) (hfv : FvLink I f)
    (e : Handle) (σ : RState) (r : Handle) (st' : Store) (hwf : σ.store.WF2) (hok : FvMapOK σ.store f)
    (hrun : rfv f e σ.store = some (r, st')) :
    @replaceFVarsF2 RState I f e σ = .ok (r, { σ with store := st' }) := by
  have hlt := WalkPureAux.lt_fuel (lt_2_32 hwf (rfv_isSome hwf hrun))
  obtain ⟨m', -, r1⟩ := rfvGo_run_of I hs hss f hfv coreWalkFuel e ∅ σ r st' hwf hok hlt (MStable.empty f _) hrun
  rw [replaceFVarsF2.eq_1, ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok r1]; rfl

theorem mapM_run_of (I : IndCtx RState) (hs : ∀ s, I.store s = s.store)
    (hss : ∀ s st, I.setStore s st = { s with store := st }) (f : FvMap) (hfv : FvLink I f) :
    ∀ (xs : List Handle) (σ : RState) (ys : List Handle) (st' : Store), σ.store.WF2 → FvMapOK σ.store f →
    rfvList f xs σ.store = some (ys, st') →
    List.mapM (fun x => @replaceFVarsF2 RState I f x) xs σ = .ok (ys, { σ with store := st' })
  | [], σ, ys, st', _, _, hrun => by
    rw [rfvList_nil] at hrun; cases hrun
    rw [List.mapM_nil]; rfl
  | x :: xs, σ, ys, st', hwf, hok, hrun => by
    rw [rfvList_cons_b] at hrun
    obtain ⟨⟨y, s1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp hrun
    dsimp only at e2
    obtain ⟨⟨zs, s2⟩, e3, e4⟩ := Option.map_eq_some_iff.mp e2
    cases e4
    have g1 := rfv_grows hwf hok (rfv_isSome hwf e1) e1
    rw [List.mapM_cons, ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok (rfvTop_run_of I hs hss f hfv x σ y s1 hwf hok e1)]
    dsimp only
    rw [ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok (mapM_run_of I hs hss f hfv xs { σ with store := s1 } zs s2 g1.1 ((fun hx => ConLecheX86.Prove.F11.Replace.FvMapOK.mono hx hok) g1.2.1) e3)]
    rfl

theorem holeS_run_all (I : IndCtx RState) (hs : ∀ s, I.store s = s.store)
    (hss : ∀ s st, I.setStore s st = { s with store := st }) (ctx : NestCtx) (prog : List NestHole) :
    ∀ (n i : Nat) (σ : RState) (o : Option Handle) (st' : Store), σ.store.WF2 →
    FvMapOK σ.store (.holeImg ctx prog n) → holeS ctx prog n i σ.store = some (o, st') →
    @nestHoleImgF2 RState I ctx prog n i σ = .ok (o, { σ with store := st' }) := by
  intro n
  induction n with
  | zero =>
    intro i σ o st' hwf hok hrun
    rw [nestHoleImgF2.eq_1]
    by_cases c : ctx.nP ≤ i ∧ i < ctx.hiAt 0
    · have c' : (decide (ctx.nP ≤ i) && decide (i < ctx.hiAt 0)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact c
      rw [ite_eq_left c']
      rw [holeS_zero_pos c] at hrun
      obtain ⟨⟨hd, s1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp hrun
      dsimp only at e2
      obtain ⟨⟨r, s2⟩, e3, e4⟩ := Option.map_eq_some_iff.mp e2
      cases e4
      try dsimp only
      rw [internConstEF2, Ind.internEF2, ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok (intern_run'F2X I hs hss e1 rfl)]
      try dsimp only
      rw [ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok (mkAppN_run'F2 I hs hss ctx.params hd { σ with store := s1 } r s2 e3)]
      rfl
    · have c' : ¬ (decide (ctx.nP ≤ i) && decide (i < ctx.hiAt 0)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact c
      rw [ite_eq_right c']
      rw [holeS_zero_neg c] at hrun; cases hrun
      rfl
  | succ n ih =>
    intro i σ o st' hwf hok hrun
    rw [nestHoleImgF2.eq_2]
    by_cases c : i = ctx.hiAt n
    · have c' : (i == ctx.hiAt n) = true := by simp only [beq_iff_eq]; exact c
      rw [ite_eq_left c']
      rw [holeS_succ_pos c] at hrun
      obtain ⟨⟨ds, s1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp hrun
      dsimp only at e2
      obtain ⟨⟨hd, s2⟩, e3, e4⟩ := Option.bind_eq_some_iff.mp e2
      dsimp only at e4
      obtain ⟨⟨r, s3⟩, e5, e6⟩ := Option.map_eq_some_iff.mp e4
      cases e6
      have hok' := (fun hm => ConLecheX86.Prove.F11.Replace.FvMapOK.atLevel hok hm) (Nat.le_succ n)
      have hfv : FvLink I (.holeImg ctx prog n) := fun i σ o st' w ok h => by
        rw [fvMapAtF2.eq_1]; exact ih i σ o st' w ok (fvAt_hole ▸ h)
      try dsimp only
      rw [ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok (mapM_run_of I hs hss _ hfv _ σ ds s1 hwf hok' e1)]
      try dsimp only
      rw [internConstEF2, Ind.internEF2, ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok (intern_run'F2X I hs hss (σ := { σ with store := s1 }) e3 rfl)]
      try dsimp only
      rw [ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok (mkAppN_run'F2 I hs hss ds hd { σ with store := s2 } r s3 e5)]
      rfl
    · have c' : ¬ (i == ctx.hiAt n) = true := by simp only [beq_iff_eq]; exact c
      rw [ite_eq_right c']
      rw [holeS_succ_neg c] at hrun
      exact ih i σ o st' hwf ((fun hm => ConLecheX86.Prove.F11.Replace.FvMapOK.atLevel hok hm) (Nat.le_succ n)) hrun

theorem fvLink_all (I : IndCtx RState) (hs : ∀ s, I.store s = s.store)
    (hss : ∀ s st, I.setStore s st = { s with store := st }) : ∀ f : FvMap, FvLink I f
  | .holeImg ctx prog n => fun i σ o st' hwf hok hrun => by
    rw [fvMapAtF2.eq_1]; exact holeS_run_all I hs hss ctx prog n i σ o st' hwf hok (fvAt_hole ▸ hrun)
  | .keyMap ds holes => fun i σ o st' _ _ hrun => by
    rw [fvAt_key] at hrun; cases hrun
    rw [fvMapAtF2.eq_2]; rfl
  | .erase => fun i σ o st' hwf _ hrun => by
    rw [fvAt_erase_b] at hrun
    obtain ⟨⟨z, s1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp hrun
    dsimp only at e2
    obtain ⟨⟨so, s2⟩, e3, e4⟩ := Option.bind_eq_some_iff.mp e2
    dsimp only at e4
    obtain ⟨⟨v, s3⟩, e5, e6⟩ := Option.map_eq_some_iff.mp e4
    cases e6
    rw [fvMapAtF2.eq_3, zeroLevelF2, internLNodeF2, ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok (intern_run'F2X I hs hss e1 rfl)]
    try dsimp only
    rw [internSortEF2, Ind.internEF2, ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok (intern_run'F2X I hs hss (σ := { σ with store := s1 }) e3 rfl)]
    try dsimp only
    rw [ConLecheX86.Prove.F11.Replace.RfvAux.bind_ok (fvar_run'2 I hs hss (σ := { σ with store := s2 }) e5)]
    rfl
  | .canon pfvs => fun i σ o st' _ _ hrun => by
    rw [fvAt_canon] at hrun; cases hrun
    rw [fvMapAtF2.eq_4]; rfl

end RfvAux

section LinkM4b

variable (I : IndCtx RState) (hs : ∀ s, I.store s = s.store)
  (hss : ∀ s st, I.setStore s st = { s with store := st })

include hs hss

/-- **`replaceFVars` (M4b) is the memo-free `rfv`** (handle and store). The fuel never runs out: every handle of a
well-formed store is below `2^32`. -/
theorem replaceFVars_run {f : FvMap} {e : Handle} {σ : RState} {r : Handle} {st' : Store} (hwf : σ.store.WF2)
    (hok : FvMapOK σ.store f) (hrun : rfv f e σ.store = some (r, st')) :
    @replaceFVarsF2 RState I f e σ = .ok (r, { σ with store := st' }) :=
  rfvTop_run_of I hs hss f (fvLink_all I hs hss f) e σ r st' hwf hok hrun

end LinkM4b

end ConLecheX86.F2.Prove.F11.Replace
