import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.M3b.Runs
import ConLecheX86.F2.Prove.F7.KFacts

open Kraken.X64

open ConLeche ConLecheX86.Model
open ConLecheX86.Link.Head

namespace ConLecheX86.F2.Prove.Head

section

variable {L : Lim2} {P : WmP} {s : MS} {σ : RState}

theorem getBind {β : Type} (g : RState → RM β) (σ : RState) : ((get : RM RState) >>= g) σ = g σ σ := rfl

theorem view_run {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) : Red.view h σ = .ok (v, σ) := by
  delta Red.view Red.readS
  rw [getBind]; dsimp only; rw [hv]
  rfl

theorem lbrM_run (h : Handle) : lbrM h σ = .ok (σ.store.lbr h, σ) := rfl
theorem hasLPM_run (h : Handle) : hasLPM h σ = .ok (σ.store.hasLP h, σ) := rfl

/-- The head's node chooses the arm. -/
theorem step_disp {v : NodeE} (hv : σ.store.viewE? s.t = some v) : wmStepF2 L P .disp s σ = (match (generalizing := false) v with
    | .app f x => rApp P s f x
    | .const n _ => rConstF2 P s n
    | .lam .. => rLam s
    | .proj S i x => if s.mode = 1 then pure (.hand, s) else do if (← lbrM s.t) = 0 then pure (.pk, s) else rProjOpenF2 P s S i x
    | .bvar j => rBvar s j
    | .letE _ v b => rLet s v b
    | _ => pure (.stop, s) : RM Next) σ := by
  show (Red.view s.t >>= _) σ = _
  rw [runBind (view_run hv)]; cases v <;> rfl

theorem step_ldisp {v : NodeE} (hv : σ.store.viewE? s.t = some v) : wmStepF2 L P .ldisp s σ = (match (generalizing := false) v with
    | .app f x => rLapp P s f x
    | .lam .. => rLlam P s
    | .bvar j => rBvar s j
    | .letE _ v b => rLlet P s v b
    | _ => rLconv P s : RM Next) σ := by
  show (Red.view s.t >>= _) σ = _
  rw [runBind (view_run hv)]; cases v <;> rfl

/-! ## Peeling -/

theorem peelTo_zero (t : Handle) (e : Nat) : peelTo 0 t e σ = .ok ((t, e), σ) := rfl

theorem peelTo_lam {n : Nat} {t ty b : Handle} {e : Nat} (hv : σ.store.viewE? t = some (.lam ty b)) :
    peelTo (n + 1) t e σ = peelTo n b (e + 1) σ := by
  show (Red.view t >>= _) σ = _
  rw [runBind (view_run hv)]

theorem peelTo_other {n : Nat} {t : Handle} {v : NodeE} {e : Nat} (hv : σ.store.viewE? t = some v) (hn : ∀ ty b, v ≠ .lam ty b) :
    peelTo n t e σ = .ok ((t, e), σ) := by
  cases n with
  | zero => rfl
  | succ n =>
    show (Red.view t >>= _) σ = _
    rw [runBind (view_run hv)]
    cases v with
    | lam ty b => exact absurd rfl (hn ty b)
    | _ => rfl

/-! ## A lambda -/

theorem lamStep_no {next : Lab} {no full : MS → RM Next} (h0 : σ.store.lbr s.t ≠ 0) (h1 : s.a < σ.store.lbr s.t) :
    lamStep next s no full σ = no s σ := by
  unfold lamStep; rw [runBind (lbrM_run s.t)]
  simp only [ite_eq_left (show σ.store.lbr s.t ≠ 0 ∧ s.a < σ.store.lbr s.t from ⟨h0, h1⟩)]

theorem lamStep_go {next : Lab} {no full : MS → RM Next} {t' : Handle} {e' : Nat} (h : σ.store.lbr s.t ≤ s.a)
    (hp : peelTo (s.sb - s.a) s.t s.a σ = .ok ((t', e'), σ)) :
    lamStep next s no full σ = (
      let A := s.A.copyDown s.a s.e (σ.store.lbr s.t)
      let b := s.a - σ.store.lbr s.t
      if e' = s.sb then pure (next, { s with A := A, t := t', e := e', a := b, sb := b })
      else if b < s.sb - e' then full { s with A := A, t := t', e := e', a := e' }
      else pure (next, { s with A := A.copyDown b s.sb (s.sb - e'), t := t', e := e', a := b - (s.sb - e'), sb := b }) : RM Next) σ := by
  unfold lamStep; rw [runBind (lbrM_run s.t)]
  have hc : ¬ (σ.store.lbr s.t ≠ 0 ∧ s.a < σ.store.lbr s.t) := by omega
  simp only [ite_eq_right hc]
  rw [runBind hp]

theorem rLam_stop (h : s.a = s.sb) : rLam s σ = .ok ((.stop, s), σ) := by
  unfold rLam; rw [ite_eq_left h]; rfl

theorem rLam_zero (h : s.a ≠ s.sb) (h0 : s.c = 0) : rLam s σ = .ok ((.hand, s), σ) := by
  unfold rLam; rw [ite_eq_right h, ite_eq_left h0]; rfl

theorem rLam_go (h : s.a ≠ s.sb) (h0 : s.c ≠ 0) :
    rLam s σ = lamStep .disp { s with c := s.c - 1 } (fun s => pure (.hand, s)) (fun s => pure (.hand, s)) σ := by
  unfold rLam; rw [ite_eq_right h, ite_eq_right h0]

theorem rLlam_conv (h : s.a = s.sb ∨ s.c = 0) : rLlam P s σ = rLconv P s σ := by
  unfold rLlam
  by_cases h1 : s.a = s.sb
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_left (h.resolve_left h1)]

theorem rLlam_go (h : s.a ≠ s.sb) (h0 : s.c ≠ 0) :
    rLlam P s σ = lamStep .ldisp { s with c := s.c - 1 } (rLconv P) (fun s => do
      let v ← P.C.lv s.t s.L
      pure (.hand, { s with t := v })) σ := by
  unfold rLlam; rw [ite_eq_right h, ite_eq_right h0]

/-- The levels put into the head. -/
theorem rLconv_run {v : Handle} {σ' : RState} (h : P.C.lv s.t s.L σ = .ok (v, σ')) : rLconv P s σ = .ok ((.disp, { s with t := v }), σ') := by
  unfold rLconv; rw [runBind h]; rfl

/-! ## A let -/

theorem letRoom_iff (n : Nat) : letRoom s n = true ↔ s.sb - s.a + 1 + n ≤ s.a ∧ s.A.nx ≤ Area.recHi := by
  simp only [letRoom, Area.room, Bool.and_eq_true, decide_eq_true_eq]

theorem rLet_hand {v b : Handle} (h : ¬ (s.sb - s.a + 1 + σ.store.lbr s.t ≤ s.a ∧ s.A.nx ≤ Area.recHi) ∨ s.c = 0) :
    rLet s v b σ = .ok ((.hand, s), σ) := by
  unfold rLet; rw [runBind (lbrM_run s.t)]
  have hc : (!letRoom s (σ.store.lbr s.t)) = true ∨ s.c = 0 := by
    rcases h with h | h
    · left; rw [← letRoom_iff] at h; simpa using h
    · exact .inr h
  rw [ite_eq_left hc]; rfl

/-- The value's slot filled. -/
def letA (s : MS) (v : Handle) (closed : Prop) [Decidable closed] (L : Handle) : Area :=
  if closed then s.A.setH (s.a - 1) v else (s.A.newRec v s.e L).setRec (s.a - 1) s.A.nx

theorem rLet_go {v b : Handle} (h1 : s.sb - s.a + 1 + σ.store.lbr s.t ≤ s.a) (h2 : s.A.nx ≤ Area.recHi) (h0 : s.c ≠ 0) :
    rLet s v b σ = .ok (letStep .disp { s with c := s.c - 1 } (letA s v (σ.store.lbr v = 0) 0) (σ.store.lbr s.t) b, σ) := by
  unfold rLet; rw [runBind (lbrM_run s.t)]
  have hr : letRoom s (σ.store.lbr s.t) = true := (letRoom_iff _).mpr ⟨h1, h2⟩
  have hc : ¬ ((!letRoom s (σ.store.lbr s.t)) = true ∨ s.c = 0) := by simp [hr, h0]
  rw [ite_eq_right hc, runBind (lbrM_run v)]; rfl

theorem rLlet_conv {v b : Handle} (h : ¬ (s.sb - s.a + 1 + σ.store.lbr s.t ≤ s.a ∧ s.A.nx ≤ Area.recHi) ∨ s.c = 0) :
    rLlet P s v b σ = rLconv P s σ := by
  unfold rLlet; rw [runBind (lbrM_run s.t)]
  have hc : (!letRoom s (σ.store.lbr s.t)) = true ∨ s.c = 0 := by
    rcases h with h | h
    · left; rw [← letRoom_iff] at h; simpa using h
    · exact .inr h
  rw [ite_eq_left hc]

theorem rLlet_go {v b : Handle} (h1 : s.sb - s.a + 1 + σ.store.lbr s.t ≤ s.a) (h2 : s.A.nx ≤ Area.recHi) (h0 : s.c ≠ 0) :
    rLlet P s v b σ = .ok (letStep .ldisp { s with c := s.c - 1 }
      (letA s v (σ.store.hasLP v = false ∧ σ.store.lbr v = 0) (if σ.store.hasLP v = true then s.L else 0)) (σ.store.lbr s.t) b, σ) := by
  unfold rLlet; rw [runBind (lbrM_run s.t)]
  have hr : letRoom s (σ.store.lbr s.t) = true := (letRoom_iff _).mpr ⟨h1, h2⟩
  have hc : ¬ ((!letRoom s (σ.store.lbr s.t)) = true ∨ s.c = 0) := by simp [hr, h0]
  rw [ite_eq_right hc, runBind (hasLPM_run v), runBind (lbrM_run v)]
  unfold letA
  cases hl : σ.store.hasLP v <;> by_cases hz : σ.store.lbr v = 0 <;> simp [hz] <;> rfl

/-! ## A variable -/

theorem rBvar_h {j : Nat} (h : s.A.h (s.e - 1 - j) ≠ 0) : rBvar s j σ = .ok ((.disp, { s with t := s.A.h (s.e - 1 - j) }), σ) := by
  unfold rBvar; simp only [ite_eq_left h]; rfl

theorem rBvar_rh {j : Nat} (h : s.A.h (s.e - 1 - j) = 0) (h1 : s.A.rh (s.A.p (s.e - 1 - j)) ≠ 0) :
    rBvar s j σ = .ok ((.disp, { s with t := s.A.rh (s.A.p (s.e - 1 - j)) }), σ) := by
  unfold rBvar; simp only [ite_eq_right (not_not_intro h), ite_eq_left h1]; rfl

theorem rBvar_rec {j : Nat} (h : s.A.h (s.e - 1 - j) = 0) (h1 : s.A.rh (s.A.p (s.e - 1 - j)) = 0) (h2 : s.A.rl (s.A.p (s.e - 1 - j)) = 0) :
    rBvar s j σ = .ok ((.disp, { s with t := s.A.rt (s.A.p (s.e - 1 - j)), e := Area.ix (s.A.rtop (s.A.p (s.e - 1 - j))) }), σ) := by
  unfold rBvar; simp only [ite_eq_right (not_not_intro h), ite_eq_right (not_not_intro h1), ite_eq_left h2]; rfl

theorem rBvar_recL {j : Nat} (h : s.A.h (s.e - 1 - j) = 0) (h1 : s.A.rh (s.A.p (s.e - 1 - j)) = 0) (h2 : s.A.rl (s.A.p (s.e - 1 - j)) ≠ 0) :
    rBvar s j σ = .ok ((.ldisp, { s with
      t := s.A.rt (s.A.p (s.e - 1 - j))
      L := s.A.rl (s.A.p (s.e - 1 - j))
      e := Area.ix (s.A.rtop (s.A.p (s.e - 1 - j))) }), σ) := by
  unfold rBvar; simp only [ite_eq_right (not_not_intro h), ite_eq_right (not_not_intro h1), ite_eq_right h2]; rfl

/-! ## An application -/

variable {f x : Handle}

theorem rApp_zero (h : s.a = 0) : rApp P s f x σ = .ok ((.hand, s), σ) := by
  unfold rApp; rw [ite_eq_left h]; rfl

theorem rApp_closed (h : s.a ≠ 0) (hx : σ.store.lbr x = 0) :
    rApp P s f x σ = .ok ((.disp, { s with A := s.A.setH (s.a - 1) x, a := s.a - 1, t := f }), σ) := by
  unfold rApp; rw [ite_eq_right h]; dsimp only; rw [runBind (lbrM_run x), ite_eq_left hx]; rfl

theorem rApp_bvar {j : Nat} (h : s.a ≠ 0) (hx : σ.store.lbr x ≠ 0) (hv : σ.store.viewE? x = some (.bvar j)) :
    rApp P s f x σ = .ok ((.disp, { s with A := s.A.copy (s.a - 1) (s.e - 1 - j), a := s.a - 1, t := f }), σ) := by
  unfold rApp; rw [ite_eq_right h]; dsimp only; rw [runBind (lbrM_run x), ite_eq_right hx, runBind (view_run hv)]; rfl

theorem rApp_rec {v : NodeE} (h : s.a ≠ 0) (hx : σ.store.lbr x ≠ 0) (hv : σ.store.viewE? x = some v) (hb : ∀ j, v ≠ .bvar j) (hr : s.A.room = true) :
    rApp P s f x σ = .ok ((.disp, { s with A := (s.A.newRec x s.e 0).setRec (s.a - 1) s.A.nx, a := s.a - 1, t := f }), σ) := by
  unfold rApp; rw [ite_eq_right h]; dsimp only; rw [runBind (lbrM_run x), ite_eq_right hx, runBind (view_run hv)]
  cases v with
  | bvar j => exact absurd rfl (hb j)
  | _ => dsimp only; rw [ite_eq_left hr]; rfl

theorem rApp_full {v : NodeE} {w : Handle} {A' : Area} {σ' : RState} (h : s.a ≠ 0) (hx : σ.store.lbr x ≠ 0) (hv : σ.store.viewE? x = some v)
    (hb : ∀ j, v ≠ .bvar j) (hr : s.A.room = false) (hi : P.C.inst s.A x s.e σ = .ok ((w, A'), σ')) :
    rApp P s f x σ = .ok ((.disp, { s with A := A'.setH (s.a - 1) w, a := s.a - 1, t := f }), σ') := by
  unfold rApp; rw [ite_eq_right h]; dsimp only; rw [runBind (lbrM_run x), ite_eq_right hx, runBind (view_run hv)]
  have hr' : ¬ s.A.room = true := by simp [hr]
  cases v with
  | bvar j => exact absurd rfl (hb j)
  | _ => dsimp only; rw [ite_eq_right hr', runBind hi]; rfl

theorem rLapp_zero (h : s.a = 0) : rLapp P s f x σ = rLconv P s σ := by
  unfold rLapp; rw [ite_eq_left h]

theorem rLapp_lp (h : s.a ≠ 0) (hx : σ.store.hasLP x = true) (hr : s.A.room = true) :
    rLapp P s f x σ = .ok ((.ldisp, { s with A := (s.A.newRec x s.e s.L).setRec (s.a - 1) s.A.nx, a := s.a - 1, t := f }), σ) := by
  unfold rLapp; rw [ite_eq_right h]; dsimp only; rw [runBind (hasLPM_run x), ite_eq_left hx, ite_eq_left hr]; rfl

theorem rLapp_lp_full (h : s.a ≠ 0) (hx : σ.store.hasLP x = true) (hr : s.A.room = false) : rLapp P s f x σ = rLconv P s σ := by
  unfold rLapp; rw [ite_eq_right h]; dsimp only; rw [runBind (hasLPM_run x), ite_eq_left hx, ite_eq_right (by simp [hr])]

theorem rLapp_closed (h : s.a ≠ 0) (hl : σ.store.hasLP x = false) (hx : σ.store.lbr x = 0) :
    rLapp P s f x σ = .ok ((.ldisp, { s with A := s.A.setH (s.a - 1) x, a := s.a - 1, t := f }), σ) := by
  unfold rLapp; rw [ite_eq_right h]; dsimp only
  rw [runBind (hasLPM_run x), ite_eq_right (by simp [hl]), runBind (lbrM_run x), ite_eq_left hx]; rfl

theorem rLapp_bvar {j : Nat} (h : s.a ≠ 0) (hl : σ.store.hasLP x = false) (hx : σ.store.lbr x ≠ 0) (hv : σ.store.viewE? x = some (.bvar j)) :
    rLapp P s f x σ = .ok ((.ldisp, { s with A := s.A.copy (s.a - 1) (s.e - 1 - j), a := s.a - 1, t := f }), σ) := by
  unfold rLapp; rw [ite_eq_right h]; dsimp only
  rw [runBind (hasLPM_run x), ite_eq_right (by simp [hl]), runBind (lbrM_run x), ite_eq_right hx, runBind (view_run hv)]; rfl

theorem rLapp_rec {v : NodeE} (h : s.a ≠ 0) (hl : σ.store.hasLP x = false) (hx : σ.store.lbr x ≠ 0) (hv : σ.store.viewE? x = some v)
    (hb : ∀ j, v ≠ .bvar j) (hr : s.A.room = true) :
    rLapp P s f x σ = .ok ((.ldisp, { s with A := (s.A.newRec x s.e 0).setRec (s.a - 1) s.A.nx, a := s.a - 1, t := f }), σ) := by
  unfold rLapp; rw [ite_eq_right h]; dsimp only
  rw [runBind (hasLPM_run x), ite_eq_right (by simp [hl]), runBind (lbrM_run x), ite_eq_right hx, runBind (view_run hv)]
  cases v with
  | bvar j => exact absurd rfl (hb j)
  | _ => dsimp only; rw [ite_eq_left hr]; rfl

theorem rLapp_rec_full {v : NodeE} (h : s.a ≠ 0) (hl : σ.store.hasLP x = false) (hx : σ.store.lbr x ≠ 0) (hv : σ.store.viewE? x = some v)
    (hb : ∀ j, v ≠ .bvar j) (hr : s.A.room = false) : rLapp P s f x σ = rLconv P s σ := by
  unfold rLapp; rw [ite_eq_right h]; dsimp only
  rw [runBind (hasLPM_run x), ite_eq_right (by simp [hl]), runBind (lbrM_run x), ite_eq_right hx, runBind (view_run hv)]
  cases v with
  | bvar j => exact absurd rfl (hb j)
  | _ => dsimp only; rw [ite_eq_right (by simp [hr])]

end

end ConLecheX86.F2.Prove.Head
