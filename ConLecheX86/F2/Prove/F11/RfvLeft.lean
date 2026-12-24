import ConLecheX86.F2.Prove.F11.RfvPolicy

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F11.Replace
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace

structure Left {α : Type} (run : Store → Option (α × Store)) (st stp : Store) : Prop where
  wf : stp.WF2
  ext : Ext st stp
  run : run stp = run st

namespace Left

theorem refl {α : Type} {run : Store → Option (α × Store)} {st : Store} (h : st.WF2) : Left run st st := ⟨h, Ext.refl _, rfl⟩

theorem congr {α : Type} {run run' : Store → Option (α × Store)} {st stp : Store} (h : Left run st stp) (he : ∀ s, Ext st s → run' s = run s) : Left run' st stp :=
  ⟨h.wf, h.ext, by rw [he _ h.ext, he _ (Ext.refl _)]; exact h.run⟩

theorem fst {α β : Type} {r1 : Store → Option (α × Store)} {r2 : α × Store → Option (β × Store)} {st stp : Store} (h : Left r1 st stp) : Left (fun s => (r1 s).bind r2) st stp :=
  ⟨h.wf, h.ext, by show (r1 stp).bind r2 = (r1 st).bind r2; rw [h.run]⟩

theorem snd {α β : Type} {Q : Store → α → Prop} {r1 : Store → Option (α × Store)} {r2 : α × Store → Option (β × Store)} {st st1 stp : Store} {a : α} (hr : RfvAux.Re Q r1 st) (h1 : r1 st = some (a, st1))
    (h : Left (fun s => r2 (a, s)) st1 stp) : Left (fun s => (r1 s).bind r2) st stp := by
  obtain ⟨-, hx, -, hw, -⟩ := hr a st1 h1
  refine ⟨h.wf, hx.trans h.ext, ?_⟩
  show (r1 stp).bind r2 = (r1 st).bind r2
  rw [hw stp h.ext h.wf, h1]; exact h.run

theorem map {α β : Type} {r : Store → Option (α × Store)} {g : α × Store → β × Store} {st stp : Store} (h : Left r st stp) : Left (fun s => (r s).map g) st stp :=
  ⟨h.wf, h.ext, by show (r stp).map g = (r st).map g; rw [h.run]⟩

end Left

section
variable {f : FvMap} {st st1 st2 stp : Store} {h a b c a2 b2 : Handle}

theorem left_app1 (hw : st.WF2) (hv : st.viewE? h = some (.app a b)) (hl : Left (rfv f a) st stp) : Left (rfv f h) st stp :=
  (Left.fst hl).congr fun _ hx => RfvAux.rfv_app_b (hx.viewE? hv) (lt_of_wf_app hw hv).1 (lt_of_wf_app hw hv).2

theorem left_app2 (hw : st.WF2) (hf : FvMapOK st f) (hv : st.viewE? h = some (.app a b)) (h1 : rfv f a st = some (a2, st1)) (hl : Left (rfv f b) st1 stp) : Left (rfv f h) st stp :=
  (Left.snd (RfvAux.rfv_re f a st hw hf (rfv_isSome hw h1)) h1 (by dsimp only; exact Left.fst hl)).congr fun _ hx => RfvAux.rfv_app_b (hx.viewE? hv) (lt_of_wf_app hw hv).1 (lt_of_wf_app hw hv).2

theorem left_lam1 (hw : st.WF2) (hv : st.viewE? h = some (.lam a b)) (hl : Left (rfv f a) st stp) : Left (rfv f h) st stp :=
  (Left.fst hl).congr fun _ hx => RfvAux.rfv_lam_b (hx.viewE? hv) (lt_of_wf_lam hw hv).1 (lt_of_wf_lam hw hv).2

theorem left_lam2 (hw : st.WF2) (hf : FvMapOK st f) (hv : st.viewE? h = some (.lam a b)) (h1 : rfv f a st = some (a2, st1)) (hl : Left (rfv f b) st1 stp) : Left (rfv f h) st stp :=
  (Left.snd (RfvAux.rfv_re f a st hw hf (rfv_isSome hw h1)) h1 (by dsimp only; exact Left.fst hl)).congr fun _ hx => RfvAux.rfv_lam_b (hx.viewE? hv) (lt_of_wf_lam hw hv).1 (lt_of_wf_lam hw hv).2

theorem left_pi1 (hw : st.WF2) (hv : st.viewE? h = some (.forallE a b)) (hl : Left (rfv f a) st stp) : Left (rfv f h) st stp :=
  (Left.fst hl).congr fun _ hx => RfvAux.rfv_pi_b (hx.viewE? hv) (lt_of_wf_pi hw hv).1 (lt_of_wf_pi hw hv).2

theorem left_pi2 (hw : st.WF2) (hf : FvMapOK st f) (hv : st.viewE? h = some (.forallE a b)) (h1 : rfv f a st = some (a2, st1)) (hl : Left (rfv f b) st1 stp) : Left (rfv f h) st stp :=
  (Left.snd (RfvAux.rfv_re f a st hw hf (rfv_isSome hw h1)) h1 (by dsimp only; exact Left.fst hl)).congr fun _ hx => RfvAux.rfv_pi_b (hx.viewE? hv) (lt_of_wf_pi hw hv).1 (lt_of_wf_pi hw hv).2

theorem left_let1 (hw : st.WF2) (hv : st.viewE? h = some (.letE a b c)) (hl : Left (rfv f a) st stp) : Left (rfv f h) st stp :=
  (Left.fst hl).congr fun _ hx => RfvAux.rfv_let_b (hx.viewE? hv) (lt_of_wf_let hw hv).1 (lt_of_wf_let hw hv).2.1 (lt_of_wf_let hw hv).2.2

theorem left_let2 (hw : st.WF2) (hf : FvMapOK st f) (hv : st.viewE? h = some (.letE a b c)) (h1 : rfv f a st = some (a2, st1)) (hl : Left (rfv f b) st1 stp) : Left (rfv f h) st stp :=
  (Left.snd (RfvAux.rfv_re f a st hw hf (rfv_isSome hw h1)) h1 (by dsimp only; exact Left.fst hl)).congr fun _ hx => RfvAux.rfv_let_b (hx.viewE? hv) (lt_of_wf_let hw hv).1 (lt_of_wf_let hw hv).2.1 (lt_of_wf_let hw hv).2.2

theorem left_let3 (hw : st.WF2) (hf : FvMapOK st f) (hv : st.viewE? h = some (.letE a b c)) (h1 : rfv f a st = some (a2, st1)) (h2 : rfv f b st1 = some (b2, st2)) (hl : Left (rfv f c) st2 stp) :
    Left (rfv f h) st stp := by
  obtain ⟨w1, x1, -⟩ := rfv_grows hw hf (rfv_isSome hw h1) h1
  exact (Left.snd (RfvAux.rfv_re f a st hw hf (rfv_isSome hw h1)) h1 (by
      dsimp only; exact Left.snd (RfvAux.rfv_re f b st1 w1 (hf.mono x1) (rfv_isSome w1 h2)) h2 (by dsimp only; exact Left.fst hl))).congr fun _ hx =>
    RfvAux.rfv_let_b (hx.viewE? hv) (lt_of_wf_let hw hv).1 (lt_of_wf_let hw hv).2.1 (lt_of_wf_let hw hv).2.2

theorem left_proj {sn : Handle} {i : Nat} (hw : st.WF2) (hv : st.viewE? h = some (.proj sn i a)) (hl : Left (rfv f a) st stp) : Left (rfv f h) st stp :=
  (Left.fst hl).congr fun _ hx => RfvAux.rfv_proj_b (hx.viewE? hv) (lt_of_wf_proj hw hv)

theorem left_fvar {i : Nat} {ty : Handle} (hv : st.viewE? h = some (.fvar i ty)) (hi : i < 2 ^ 29) (hl : Left (fvAt f i) st stp) : Left (rfv f h) st stp :=
  (Left.map hl).congr fun _ hx => RfvAux.rfv_fvar_b (hx.viewE? hv) hi

theorem left_list : ∀ {pre : List Handle} {x : Handle} {post : List Handle} {st st1 stp : Store} {rs : List Handle}, st.WF2 → FvMapOK st f → rfvList f pre st = some (rs, st1) → Left (rfv f x) st1 stp →
    Left (rfvList f (pre ++ x :: post)) st stp
  | [], x, post, st, st1, stp, rs, hw, hf, h1, hl => by
    rw [rfvList_nil] at h1; cases h1
    exact (Left.fst hl).congr fun _ _ => RfvAux.rfvList_cons_b
  | y :: pre, x, post, st, st1, stp, rs, hw, hf, h1, hl => by
    rw [RfvAux.rfvList_cons_b] at h1
    obtain ⟨⟨y2, s1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨⟨ys, s2⟩, e3, e4⟩ := Option.map_eq_some_iff.mp e2
    cases e4
    obtain ⟨w1, x1, -⟩ := rfv_grows hw hf (rfv_isSome hw e1) e1
    exact (Left.snd (RfvAux.rfv_re f y st hw hf (rfv_isSome hw e1)) e1 (by dsimp only; exact Left.map (left_list w1 (hf.mono x1) e3 hl))).congr fun _ _ => RfvAux.rfvList_cons_b

theorem holeS_down {ctx : NestCtx} {prog : List NestHole} {i m : Nat} (hi : i = ctx.hiAt m) : ∀ (n : Nat), m < n → ∀ st, holeS ctx prog n i st = holeS ctx prog (m + 1) i st
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, h, st => by
    rcases Nat.lt_or_ge m n with h1 | h1
    · rw [RfvAux.holeS_succ_neg (by rw [hi]; simp only [NestCtx.hiAt]; lia)]; exact holeS_down hi n h1 st
    · rw [show n = m by lia]

theorem left_hole {ctx : NestCtx} {prog : List NestHole} {n i : Nat} (hi : i = ctx.hiAt n) (hl : Left (rfvList (.holeImg ctx prog n) (prog.getD n default).key.ds) st stp) :
    Left (holeS ctx prog (n + 1) i) st stp :=
  (Left.fst hl).congr fun _ _ => RfvAux.holeS_succ_pos hi

end

end ConLecheX86.F2.Prove.F11.Replace
