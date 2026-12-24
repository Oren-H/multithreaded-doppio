module

public import ConLecheX86.F2.Models.Head.AskOut

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c

/-- Every answer of `m` has the units `n`. -/
def KeepsN (n : Nat) (m : RM Next) : Prop := ∀ (σ σ' : RState) (v : Next), m σ = .ok (v, σ') → v.2.n = n

theorem KeepsN.bind {α : Type} {n : Nat} {m : RM α} {f : α → RM Next} (h : ∀ a, KeepsN n (f a)) : KeepsN n (m >>= f) := by
  intro σ σ' v hr
  cases hm : m σ with
  | error e =>
    have : (m >>= f) σ = .error e := by show (m σ >>= fun q => f q.1 q.2) = _; rw [hm]; rfl
    rw [this] at hr; cases hr
  | ok p => obtain ⟨a, σ₁⟩ := p; rw [runBind hm] at hr; exact h a σ₁ σ' v hr

theorem KeepsN.pure {n : Nat} {l : Lab} {s : MS} (h : s.n = n) : KeepsN n (Pure.pure (l, s)) := by
  intro σ σ' v hr; cases hr; exact h

theorem KeepsN.throw {n : Nat} {e : Stop} : KeepsN n (throw e) := by
  intro σ σ' v hr; cases hr

variable {P : WmP}

theorem keepsN_enter (s : MS) : KeepsN s.n (rEnter s) := by
  unfold rEnter; refine .bind fun _ => ?_; split <;> exact .pure rfl

theorem keepsN_lconv (s : MS) : KeepsN s.n (rLconv P s) := .bind fun _ => .pure rfl

theorem keepsN_app (s : MS) (f x : Handle) : KeepsN s.n (rApp P s f x) := by
  unfold rApp
  split
  · exact .pure rfl
  refine .bind fun _ => ?_
  split
  · exact .pure rfl
  refine .bind fun v => ?_
  split
  · exact .pure rfl
  · split
    · exact .pure rfl
    · exact .bind fun _ => .pure rfl

theorem keepsN_lapp (s : MS) (f x : Handle) : KeepsN s.n (rLapp P s f x) := by
  unfold rLapp
  split
  · exact keepsN_lconv s
  have hw : ∀ L : Handle, KeepsN s.n (if s.A.room then Pure.pure (Lab.ldisp, { s with A := (s.A.newRec x s.e L).setRec (s.a - 1) s.A.nx, a := s.a - 1, t := f })
      else rLconv P s) := by
    intro L; split
    · exact .pure rfl
    · exact keepsN_lconv s
  refine .bind fun _ => ?_
  split
  · exact hw _
  refine .bind fun _ => ?_
  split
  · exact .pure rfl
  refine .bind fun v => ?_
  split
  · exact .pure rfl
  · exact hw _

theorem keepsN_bvar (s : MS) (j : Nat) : KeepsN s.n (rBvar s j) := by
  unfold rBvar; dsimp only; repeat' split
  all_goals exact .pure rfl

theorem AskOut.n {s s' : MS} {v : Handle} {A : Area} {l' : Lab} (h : AskOut s v A l' s') : s'.n = s.n := by cases h <;> rfl

theorem keepsN_const (s : MS) (n : Handle) : KeepsN s.n (rConst P s n) := by
  unfold rConst; dsimp only
  split
  · unfold rCval
    refine .bind fun v => ?_
    split
    · exact .pure rfl
    refine .bind fun _ => ?_
    split
    · exact .pure rfl
    refine .bind fun _ => ?_
    split
    · exact .pure rfl
    split
    · exact fun _ _ _ h => (rAsk_ok h).choose_spec.2.n
    · exact fun _ _ _ h => (AskOut.ofKept (s := s) (A := s.A) h).2.n
  split
  · exact .pure rfl
  · unfold rNat
    repeat' split
    all_goals first | exact .pure rfl | skip
    refine .bind fun _ => .bind fun _ => .bind fun _ => .bind fun v => .bind fun _ => ?_
    split
    · exact .pure rfl
    · refine .bind fun _ => ?_
      split <;> exact .pure rfl

theorem keepsN_defnV (s : MS) (v : Handle) : KeepsN s.n (rDefnV s v) := by
  unfold rDefnV; refine .bind fun _ => ?_; split <;> exact .pure rfl

theorem keepsN_defnX (s : MS) (x : Handle) : KeepsN s.n (rDefnX P s x) := by
  unfold rDefnX; dsimp only
  have hc : KeepsN s.n (asks (constValH P.fe s.t) >>= fun v => rDefnV s v) := .bind fun v => keepsN_defnV s v
  refine .bind fun _ => .bind fun _ => ?_
  split
  · refine .bind fun _ => ?_
    split
    · exact .pure rfl
    · exact hc
  · exact hc

theorem keepsN_lim (s : MS) : KeepsN s.n (rLim P s) := by
  unfold rLim
  refine .bind fun v => ?_
  split
  · split
    · exact .pure rfl
    split
    · exact .pure rfl
    split
    · exact .pure rfl
    refine .bind fun c => ?_
    split
    · split
      · exact .pure rfl
      refine .bind fun _ => ?_
      split
      · exact .pure rfl
      split
      · exact .pure rfl
      refine .bind fun v => ?_
      split
      · exact keepsN_defnV { s with c := s.c - 1 } _
      · exact keepsN_defnX { s with c := s.c - 1 } _
    · exact .pure rfl
  · exact .throw

theorem keepsN_clink (s : MS) : KeepsN s.n (rClink P s) := by
  unfold rClink
  refine .bind fun v => ?_
  split
  · refine .bind fun c => ?_
    split
    · exact .pure rfl
    · unfold rDefn
      refine .bind fun _ => ?_
      split
      · exact .pure rfl
      split
      · exact .pure rfl
      refine .bind fun v => ?_
      split
      · exact keepsN_defnV { s with u := s.u - 1 } _
      · exact keepsN_defnX { s with u := s.u - 1 } _
    · exact .pure rfl
    · repeat' split
      all_goals exact .pure rfl
    · exact .pure rfl
  · exact .throw

theorem keepsN_recOld (s : MS) (c us : Handle) (ci : CInfoH) (m : Nat) : KeepsN s.n (rRecOld P s c us ci m) := by
  unfold rRecOld
  refine .bind fun _ => .bind fun r => ?_
  split
  · exact .pure rfl
  · dsimp only
    split
    · exact .pure rfl
    · exact keepsN_enter { s with A := _, t := _, e := s.a + m, a := s.a + m, c := s.c - 1 }

theorem keepsN_fire (s : MS) (m p : Nat) (body major : Handle) (nf : Nat) : KeepsN s.n (rFire s m p body major nf) := by
  unfold rFire
  refine .bind fun _ => ?_
  split
  · exact .pure rfl
  · exact .bind fun _ => .pure rfl

theorem keepsN_recY (s : MS) (c us : Handle) (cv : CValH) (mI rP : Nat) (isK : Bool) (rules : List RecRuleH) : KeepsN s.n (rRecY P s c us cv mI rP isK rules) := by
  unfold rRecY
  refine .bind fun q => .bind fun a => ?_
  split
  · exact .pure rfl
  · exact keepsN_recOld { s with A := q.2 } _ _ _ _
  · refine .bind fun _ => ?_
    split
    · exact keepsN_recOld { s with A := q.2 } _ _ _ _
    · exact keepsN_fire { s with A := q.2 } _ _ _ _ _

theorem keepsN_recr (s : MS) : KeepsN s.n (rRecr P s) := by
  unfold rRecr
  refine .bind fun v => ?_
  split
  · refine .bind fun c => ?_
    split
    · unfold rRec
      refine .bind fun _ => ?_
      split
      · exact .pure rfl
      split
      · exact .pure rfl
      intro σ σ' v h
      obtain ⟨o, _, h1, h⟩ := RM.bind_ok.mp h
      split at h
      · obtain ⟨e, _⟩ := RM.pure_ok.mp h; cases e
        obtain ⟨-, _, h2⟩ := rHot_some h1
        obtain ⟨-, h3⟩ := rHotHit_ok h2
        obtain ⟨_, _, _, _, _, _, h4⟩ := h3 _ rfl
        exact (rChain_to h4).2.out.2.1
      · exact keepsN_recY s _ _ _ _ _ _ _ _ _ _ h
    · exact .throw
  · exact .throw

theorem keepsN_lamStep (next : Lab) (s : MS) (no full : MS → RM Next) (h1 : ∀ s' : MS, KeepsN s'.n (no s')) (h2 : ∀ s' : MS, KeepsN s'.n (full s')) :
    KeepsN s.n (lamStep next s no full) := by
  unfold lamStep
  refine .bind fun _ => ?_
  split
  · exact h1 s
  refine .bind fun q => ?_
  dsimp only
  split
  · exact .pure rfl
  split
  · exact h2 { s with A := _, t := _, e := _, a := _ }
  · exact .pure rfl

theorem keepsN_lam (s : MS) : KeepsN s.n (rLam s) := by
  unfold rLam
  split
  · exact .pure rfl
  split
  · exact .pure rfl
  · exact keepsN_lamStep _ { s with c := s.c - 1 } _ _ (fun _ => .pure rfl) (fun _ => .pure rfl)

theorem keepsN_llam (s : MS) : KeepsN s.n (rLlam P s) := by
  unfold rLlam
  split
  · exact keepsN_lconv s
  split
  · exact keepsN_lconv s
  · exact keepsN_lamStep _ { s with c := s.c - 1 } _ _ (fun s => keepsN_lconv s) (fun _ => .bind fun _ => .pure rfl)

theorem keepsN_let (s : MS) (v b : Handle) : KeepsN s.n (rLet s v b) := by
  unfold rLet
  refine .bind fun _ => ?_
  split
  · exact .pure rfl
  · exact .bind fun _ => .pure rfl

theorem keepsN_llet (s : MS) (v b : Handle) : KeepsN s.n (rLlet P s v b) := by
  unfold rLlet
  refine .bind fun _ => ?_
  split
  · exact keepsN_lconv s
  · exact .bind fun _ => .bind fun _ => .pure rfl

theorem keepsN_pkAns (s : MS) (v : Handle) : KeepsN s.n (rPkAns s v) := by
  unfold rPkAns
  split
  · exact .pure rfl
  split
  · exact .pure rfl
  · exact keepsN_enter { s with t := v, c := s.c - 1 }

theorem keepsN_openRest (s : MS) (S : Handle) (i : Nat) (y : Handle) (e : Nat) : KeepsN s.n (rOpenRest P s S i y e) := by
  unfold rOpenRest
  dsimp only
  have hb : KeepsN s.n (P.C.inst s.A s.t s.e >>= fun p => Pure.pure (Lab.pk, { s with A := p.2, t := p.1 })) := .bind fun _ => .pure rfl
  refine .bind fun _ => .bind fun v => ?_
  split
  · refine .bind fun _ => .bind fun o => ?_
    split
    · split
      · exact .pure rfl
      · split
        · exact .pure rfl
        · exact .throw
    · exact hb
  · exact hb

theorem keepsN_projOpen (s : MS) (S : Handle) (i : Nat) (x : Handle) : KeepsN s.n (rProjOpen P s S i x) := by
  unfold rProjOpen
  refine .bind fun q => ?_
  dsimp only
  split
  · refine .bind fun t => .bind fun o => ?_
    split
    · exact keepsN_pkAns { s with A := q.1, t := t } _
    · exact keepsN_openRest { s with A := q.1, t := t } _ _ _ _
  · exact keepsN_openRest { s with A := q.1 } _ _ _ _

theorem keepsN_pk (s : MS) : KeepsN s.n (rPk P s) := by
  unfold rPk
  refine .bind fun v => ?_
  split
  · refine .bind fun o => ?_
    split
    · exact keepsN_pkAns s _
    · dsimp only
      have ho : KeepsN s.n (P.k.whnfCore false P.d s.t >>= fun v => rPkAns s v) := .bind fun v => keepsN_pkAns s v
      refine .bind fun _ => ?_
      split
      · refine .bind fun _ => ?_
        split
        · exact ho
        split
        · exact .pure rfl
        · exact .pure rfl
      · exact ho
  · exact .throw

theorem keepsN_frBuilt (s : MS) (v : Handle) : KeepsN s.n (rFrBuilt P s v) := by
  unfold rFrBuilt
  exact .bind fun r => .bind fun _ => keepsN_enter { unframe s v with t := r, e := Area.nSlots }

theorem keepsN_ctor (s : MS) : KeepsN s.n (rCtor P s) := by
  unfold rCtor
  refine .bind fun v => ?_
  split
  · refine .bind fun q => .bind fun o => ?_
    split
    · exact .pure rfl
    split
    · exact .bind fun _ => .pure rfl
    · unfold rFrField
      split
      · exact keepsN_frBuilt s _
      dsimp only
      split
      · exact keepsN_frBuilt s _
      refine .bind fun _ => ?_
      split
      · exact .bind fun p => keepsN_frBuilt { s with A := p.2 } _
      · exact .pure rfl
  · exact .throw

theorem keepsN_frRes (s : MS) (r : Option Handle) : KeepsN s.n (rFrRes P s r) := by
  unfold rFrRes
  dsimp only
  split
  · exact keepsN_enter (unframe s _)
  · exact .bind fun _ => .pure rfl

theorem keepsN_stop (s : MS) (l : Lab) : KeepsN s.n (P.C.inst s.A s.t s.e >>= fun q => Pure.pure (l, { s with A := q.2, t := q.1 })) := .bind fun _ => .pure rfl

theorem keepsN_give (s : MS) (l : Lab) {m : RM Next} (hm : KeepsN s.n m) :
    KeepsN s.n (rGive P s >>= fun o => match o with | some s' => Pure.pure (l, s') | none => m) := by
  unfold rGive
  split
  · intro σ σ' v h; exact hm σ σ' v h
  · intro σ σ' v h
    rw [bind_assoc] at h
    refine KeepsN.bind (fun q => ?_) σ σ' v h
    intro σ σ' v h
    rw [bind_assoc] at h
    refine KeepsN.bind (fun t => ?_) σ σ' v h
    intro σ σ' v h
    cases h; rfl

/-- **What a step takes.** -/
def Lab.cost : Lab → Nat
  | .round => 65537
  | .old => 1
  | _ => 0

/-- **The units left after a step.** -/
theorem units_step {l l' : Lab} {s s' : MS} {σ σ' : RState} (h : wmStep P l s σ = .ok ((l', s'), σ')) : s'.n + l.cost = s.n := by
  have hk : ∀ {m : RM Next}, KeepsN s.n m → m σ = .ok ((l', s'), σ') → s'.n + 0 = s.n := fun hm hr => hm σ σ' _ hr
  cases l with
  | round =>
    simp only [wmStep] at h
    split at h
    · cases h
    · cases h; simp only [rRound, Lab.cost]; lia
  | old =>
    simp only [wmStep, rOld] at h
    split at h
    · cases h
    · rename_i h0
      have hm : KeepsN (s.n - 1) (giveM >>= fun _ => P.k.whnfCore false P.d s.t >>= fun e₁ => reduceNatH P.k P.fe P.d e₁ >>= fun o => match o with
          | some v => takeM >>= fun _ => isLitH v >>= fun b => if b then Pure.pure (Lab.ret false, { s with t := v, n := s.n - 1 }) else Pure.pure (Lab.again, { s with t := v, n := s.n - 1 })
          | none => asks (unfoldDefinitionH P.fe e₁) >>= fun o => match o with
            | some v => takeM >>= fun _ => Pure.pure (Lab.again, { s with t := v, n := s.n - 1 })
            | none => takeM >>= fun _ => Pure.pure (Lab.ret false, { s with t := e₁, n := s.n - 1 })) := by
        refine .bind fun _ => .bind fun _ => .bind fun o => ?_
        split
        · refine .bind fun _ => .bind fun _ => ?_
          split <;> exact .pure rfl
        · refine .bind fun o => ?_
          split <;> exact .bind fun _ => .pure rfl
      have := hm σ σ' _ h
      simp only [Lab.cost]; simp only at this; lia
  | disp =>
    refine hk (.bind fun v => ?_) h
    split
    · exact keepsN_app s _ _
    · exact keepsN_const s _
    · exact keepsN_lam s
    · split
      · exact .pure rfl
      · refine .bind fun _ => ?_
        split
        · exact .pure rfl
        · exact keepsN_projOpen s _ _ _
    · exact keepsN_bvar s _
    · exact keepsN_let s _ _
    · exact .pure rfl
  | ldisp =>
    refine hk (.bind fun v => ?_) h
    split
    · exact keepsN_lapp s _ _
    · exact keepsN_llam s
    · exact keepsN_bvar s _
    · exact keepsN_llet s _ _
    · exact keepsN_lconv s
  | clink => exact hk (keepsN_clink s) h
  | lim => exact hk (keepsN_lim s) h
  | recr => exact hk (keepsN_recr s) h
  | ctor => exact hk (keepsN_ctor s) h
  | pk => exact hk (keepsN_pk s) h
  | halt => exact hk (keepsN_stop s _) h
  | hand => exact hk (keepsN_stop s _) h
  | stopT => exact hk (keepsN_give s _ (by split <;> exact .pure rfl)) h
  | handT =>
    refine hk (keepsN_give s _ ?_) h
    split
    · exact .bind fun _ => .bind fun _ => .bind fun _ => .pure rfl
    · split <;> exact .pure rfl
  | again => refine hk (.bind fun _ => ?_) h; split <;> exact .pure rfl
  | frStop => exact hk (.bind fun _ => .bind fun _ => .bind fun _ => keepsN_frRes s _) h
  | frHand => cases h
  | ret _ => cases h

end ConLecheX86.Link.Head
