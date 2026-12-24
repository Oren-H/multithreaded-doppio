module

public import ConLecheX86.F2.Models.Head.Machine
public import ConLecheX86.M3b.Runs

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link

variable {P : WmP} {s s' : MS} {σ σ' : RState} {l' : Lab} {v : Handle}

theorem rKept_run (s : MS) (v : Handle) (σ : RState) :
    rKept s v σ = .ok (if s.u = 0 then (.lim, s) else (.disp, { s with t := v, u := s.u - 1 }), σ) := by
  unfold rKept
  by_cases h : s.u = 0
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

/-- The area as the hash leaves it. -/
def askArea (σ : RState) (s : MS) : Area := (askHash σ.store s.A s.a (s.sb - s.a) (BitVec.ofNat 64 s.t)).1

/-- The reduction state with another table of the states met before. -/
def withAsk (σ : RState) (m : Std.HashMap Nat AskSlot) : RState := { σ with hm := { σ.hm with ask := m } }

theorem withAsk_self (σ : RState) : withAsk σ σ.hm.ask = σ := rfl

def withAskN (σ : RState) (q : Std.HashMap Nat AskSlot × BitVec 64) : RState := withAsk (σ.cnt q.2) q.1

theorem withAskN_self (σ : RState) : withAskN σ (σ.hm.ask, σ.hm.w.deepSeen) = σ := rfl

/-- What the question leaves. -/
inductive AskOut (s : MS) (v : Handle) (A : Area) : Lab → MS → Prop
  | lim : s.u = 0 → AskOut s v A .lim { s with A := A }
  | go : s.u ≠ 0 → AskOut s v A .disp { s with A := A, t := v, u := s.u - 1 }
  | hit {w : Handle} : AskOut s v A .stopT { s with A := A, t := w, a := s.sb }

theorem AskOut.ofKept {A : Area} (h : rKept { s with A := A } v σ = .ok ((l', s'), σ')) : σ' = σ ∧ AskOut s v A l' s' := by
  rw [rKept_run] at h
  by_cases hu : s.u = 0
  · rw [ite_eq_left (show ({ s with A := A } : MS).u = 0 from hu)] at h; cases h; exact ⟨rfl, .lim hu⟩
  · rw [ite_eq_right (show ¬ ({ s with A := A } : MS).u = 0 from hu)] at h; cases h; exact ⟨rfl, .go hu⟩

/-- `frameK` and `askTerm` only read. -/
theorem askTerm_state {s : MS} {e : Handle} (h : askTerm s σ = .ok (e, σ')) : σ' = σ := by
  unfold askTerm at h
  split at h
  · exact (RM.pure_ok.mp h).2
  · obtain ⟨q, σ₁, h1, h2⟩ := RM.bind_ok.mp h
    unfold frameK at h1
    obtain ⟨w, σ₂, h3, h4⟩ := RM.bind_ok.mp h1
    obtain rfl := (Red.readS_ok.mp h3).2
    have e2 : σ' = σ₁ := (RM.pure_ok.mp h2).2
    split at h4
    · rw [e2]; exact (RM.pure_ok.mp h4).2
    · exact absurd h4 RM.throw_ok

theorem askGot_ok {eager : Bool} {fe : EnvV} {sl : Model.Slot} {k : Handle} {o : Option Handle} (h : askGot (probeU fe eager sl k) σ = .ok (o, σ')) :
    ∃ n, σ' = σ.cnt n ∧ (o = none → σ.cnt n = σ) := by
  unfold askGot at h
  obtain ⟨a, σ₁, h1, h2⟩ := RM.bind_ok.mp h
  have e1 : σ₁ = σ := by rw [probeU_run] at h1; cases h1; rfl
  subst e1
  cases a with
  | none => cases h2; exact ⟨_, (cnt_self _).symm, fun _ => rfl⟩
  | some a => cases h2; exact ⟨_, rfl, fun h => by cases h⟩

theorem rAskAt_ok {e : Handle} {i : Nat} (h : rAskAt P s v e i σ = .ok ((l', s'), σ')) : ∃ m, σ' = withAskN σ m ∧ AskOut s v s.A l' s' := by
  unfold rAskAt at h
  have new : ∀ q : AskSlot, (putAsk i q >>= fun _ => rKept s v) σ = .ok ((l', s'), σ') → ∃ m, σ' = withAskN σ m ∧ AskOut s v s.A l' s' := fun q h => by
    obtain ⟨_, σ₁, h1, h2⟩ := RM.bind_ok.mp h
    have e1 : σ₁ = withAsk σ (σ.hm.ask.insert i q) := by unfold putAsk at h1; cases h1; rfl
    obtain ⟨e2, o⟩ := AskOut.ofKept (s := s) (A := s.A) h2
    exact ⟨(σ.hm.ask.insert i q, σ.hm.w.deepSeen), e2.trans e1, o⟩
  have old : rKept s v σ = .ok ((l', s'), σ') → ∃ m, σ' = withAskN σ m ∧ AskOut s v s.A l' s' := fun h =>
    let ⟨e, o⟩ := AskOut.ofKept (s := s) (A := s.A) h
    ⟨_, e.trans (withAskN_self σ).symm, o⟩
  dsimp only at h
  rw [runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl)] at h
  generalize σ.hm.ask.get? i = q at h
  cases q with
  | none => exact new _ h
  | some q' =>
    dsimp only at h
    split at h
    · split at h
      · exact old h
      · obtain ⟨o, σ₁, h1, h2⟩ := RM.bind_ok.mp h
        obtain ⟨n, rfl, hn⟩ := askGot_ok h1
        cases o with
        | some w => cases h2; exact ⟨(σ.hm.ask, n), rfl, .hit⟩
        | none => rw [hn rfl] at h2; exact new _ h2
    · exact new _ h

/-- **The answers of the question.** -/
theorem rAsk_ok (h : rAsk P s v σ = .ok ((l', s'), σ')) : ∃ m, σ' = withAskN σ m ∧ AskOut s v (askArea σ s) l' s' := by
  unfold rAsk at h
  rw [runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl)] at h
  unfold askArea
  dsimp only at h
  have old : ∀ A, rKept { s with A := A } v σ = .ok ((l', s'), σ') → ∃ m, σ' = withAskN σ m ∧ AskOut s v A l' s' := fun A h =>
    let ⟨e, o⟩ := AskOut.ofKept (s := s) (A := A) h
    ⟨_, e.trans (withAskN_self σ).symm, o⟩
  cases hq : askHash σ.store s.A s.a (s.sb - s.a) (BitVec.ofNat 64 s.t) with
  | mk A o =>
  rw [hq] at h
  cases o with
  | none => exact old A h
  | some x =>
    dsimp only at h ⊢
    split at h
    · exact old A h
    · obtain ⟨e, σ₁, h1, h2⟩ := RM.bind_ok.mp h
      obtain rfl := askTerm_state h1
      split at h2
      · exact old A h2
      · split at h2
        · exact old A h2
        · obtain ⟨m, e1, o1⟩ := rAskAt_ok h2
          refine ⟨m, e1, ?_⟩
          generalize hs : ({ s with A := A } : MS) = s₁ at o1
          cases o1 with
          | lim hu => subst hs; exact .lim hu
          | go hu => subst hs; exact .go hu
          | hit => subst hs; exact .hit

/-- The chain only reads. -/
theorem chainNext_read {Q : Handle} {σ σ' : RState} {o : Option (Handle × Handle)} (h : chainNext P Q σ = .ok (o, σ')) :
    σ' = σ ∧ ∀ q x, o = some (q, x) → ∃ ty b H f y ty' b', σ.store.viewE? Q = some (.lam ty b) ∧ σ.store.viewE? b = some (.app H x) ∧ σ.store.lbr H = 0 ∧
      σ.store.viewE? H = some (.app f y) ∧ wantGetH P.eager P.fe H σ = .ok (some q, σ) ∧ σ.store.viewE? q = some (.lam ty' b') ∧
      (∀ t b'', σ.store.viewE? b' ≠ some (.lam t b'')) ∧ σ.store.lbr q = 0 := by
  have rd : ∀ {h : Handle} {v : NodeE} {σ₁ : RState}, Red.view h σ = .ok (v, σ₁) → σ.store.viewE? h = some v ∧ σ₁ = σ := fun h => Red.readS_ok.mp h
  unfold chainNext at h
  obtain ⟨v, σ₁, h1, hh⟩ := RM.bind_ok.mp h; clear h; have h := hh; clear hh
  obtain ⟨g1, rfl⟩ := rd h1
  split at h
  · rename_i ty b
    obtain ⟨v, σ₂, h1, hh⟩ := RM.bind_ok.mp h; clear h; have h := hh; clear hh
    obtain ⟨g2, rfl⟩ := rd h1
    split at h
    · rename_i H x
      rw [runBind (show lbrM H σ₂ = .ok (σ₂.store.lbr H, σ₂) from rfl)] at h
      split at h
      · cases h; exact ⟨rfl, fun _ _ h => nomatch h⟩
      rename_i h0
      obtain ⟨v, σ₃, h1, hh⟩ := RM.bind_ok.mp h; clear h; have h := hh; clear hh
      obtain ⟨g3, rfl⟩ := rd h1
      split at h
      · rename_i f y
        have hw : wantGetH P.eager P.fe H σ₃ = .ok (if P.eager || !P.fe.ovl.isEmpty then none else σ₃.getW H, σ₃) := rfl
        rw [runBind hw] at h
        generalize (if P.eager || !P.fe.ovl.isEmpty then none else σ₃.getW H) = w at h hw
        cases w with
        | none => cases h; exact ⟨rfl, fun _ _ h => nomatch h⟩
        | some q =>
          dsimp only at h
          obtain ⟨v, σ₄, h1, hh⟩ := RM.bind_ok.mp h; clear h; have h := hh; clear hh
          obtain ⟨g4, rfl⟩ := rd h1
          split at h
          · rename_i ty' b'
            obtain ⟨v, σ₅, h1, hh⟩ := RM.bind_ok.mp h; clear h; have h := hh; clear hh
            obtain ⟨g5, rfl⟩ := rd h1
            split at h
            · cases h; exact ⟨rfl, fun _ _ h => nomatch h⟩
            · rename_i hv
              rw [runBind (show lbrM q σ₅ = .ok (σ₅.store.lbr q, σ₅) from rfl)] at h
              split at h
              · rename_i h2
                cases h
                refine ⟨rfl, fun q' x' e => ?_⟩
                cases e
                exact ⟨ty, b, H, f, y, ty', b', g1, g2, Decidable.of_not_not h0, g3, hw, g4, fun t b'' e => hv t b'' (Option.some.inj (g5.symm.trans e)), h2⟩
              · cases h; exact ⟨rfl, fun _ _ h => nomatch h⟩
          · cases h; exact ⟨rfl, fun _ _ h => nomatch h⟩
      · cases h; exact ⟨rfl, fun _ _ h => nomatch h⟩
    · cases h; exact ⟨rfl, fun _ _ h => nomatch h⟩
  · cases h; exact ⟨rfl, fun _ _ h => nomatch h⟩

theorem chainPush_read {s s' : MS} {q x : Handle} {σ σ' : RState} (h : chainPush s q x σ = .ok (s', σ')) :
    σ' = σ ∧ ∃ A', s' = { s with t := q, e := s.a + 1, sb := s.a, a := s.a - 1, A := A' } := by
  unfold chainPush at h
  dsimp only at h
  rw [runBind (show lbrM x σ = .ok (σ.store.lbr x, σ) from rfl)] at h
  split at h
  · cases h; exact ⟨rfl, _, rfl⟩
  · obtain ⟨v, σ₁, h1, hh⟩ := RM.bind_ok.mp h; clear h; have h := hh; clear hh
    obtain ⟨-, rfl⟩ := Red.readS_ok.mp h1
    split at h <;> (cases h; exact ⟨rfl, _, rfl⟩)

/-- The three ways to push the next argument. -/
theorem chainPush_cases {s s' : MS} {q x : Handle} {σ σ' : RState} (h : chainPush s q x σ = .ok (s', σ')) :
    (σ.store.lbr x = 0 ∧ s' = { s with t := q, e := s.a + 1, sb := s.a, a := s.a - 1, A := s.A.setH (s.a - 1) x }) ∨
    (∃ j, σ.store.viewE? x = some (.bvar j) ∧ s' = { s with t := q, e := s.a + 1, sb := s.a, a := s.a - 1, A := s.A.copy (s.a - 1) s.a }) ∨
    s' = { s with t := q, e := s.a + 1, sb := s.a, a := s.a - 1, A := (s.A.newRec x (s.a + 1) 0).setRec (s.a - 1) s.A.nx } := by
  unfold chainPush at h
  dsimp only at h
  rw [runBind (show lbrM x σ = .ok (σ.store.lbr x, σ) from rfl)] at h
  split at h
  · rename_i h0; cases h; exact .inl ⟨h0, rfl⟩
  · obtain ⟨v, σ₁, h1, hh⟩ := RM.bind_ok.mp h; clear h; have h := hh; clear hh
    obtain ⟨g1, rfl⟩ := Red.readS_ok.mp h1
    split at h
    · rename_i j; cases h; exact .inr (.inl ⟨j, g1, rfl⟩)
    · cases h; exact .inr (.inr rfl)

/-- **How a chain ends**: no step is left; or the form is the next head, a step fewer; or there is one link more. -/
inductive ChainTo (P : WmP) (σ : RState) : Nat → MS → Next → Prop
  | last {s : MS} : ChainTo P σ 0 s (.handT, { s with c := 0 })
  | stay {c : Nat} {s : MS} : ChainTo P σ (c + 1) s (.disp, { s with c := c })
  | link {c : Nat} {s s' : MS} {g x : Handle} {r : Next} : s.sb - s.a = 1 → 1 < s.a → s.A.room = true → chainNext P s.t σ = .ok (some (g, x), σ) →
      chainPush s g x σ = .ok (s', σ) → ChainTo P σ c s' r → ChainTo P σ (c + 1) s r

theorem rChain_to : ∀ {c : Nat} {s : MS} {σ σ' : RState} {r : Next}, rChain P c s σ = .ok (r, σ') → σ' = σ ∧ ChainTo P σ c s r
  | 0, s, σ, σ', r, h => by rw [rChain] at h; cases h; exact ⟨rfl, .last⟩
  | c + 1, s, σ, σ', r, h => by
    rw [rChain] at h
    split at h
    · cases h; exact ⟨rfl, .stay⟩
    rename_i hc
    simp only [not_or, Decidable.not_not, Nat.not_le, Bool.not_eq_false] at hc
    obtain ⟨c1, c2, c3⟩ := hc
    obtain ⟨o, σ₁, h1, hh⟩ := RM.bind_ok.mp h; clear h; have h := hh; clear hh
    obtain ⟨rfl, -⟩ := chainNext_read h1
    cases o with
    | none => cases h; exact ⟨rfl, .stay⟩
    | some gx =>
      obtain ⟨g, x⟩ := gx
      obtain ⟨s', σ₂, h2, hh⟩ := RM.bind_ok.mp h; clear h; have h := hh; clear hh
      obtain ⟨rfl, -⟩ := chainPush_read h2
      obtain ⟨rfl, h3⟩ := rChain_to h
      exact ⟨rfl, .link c1 c2 c3 h1 h2 h3⟩

/-- What a chain leaves as it was, and its steps. -/
theorem ChainTo.out {σ : RState} {c : Nat} {s : MS} {r : Next} (h : ChainTo P σ c s r) :
    r.2.u = s.u ∧ r.2.n = s.n ∧ r.2.mode = s.mode ∧ r.2.e0 = s.e0 ∧ ((c = 0 ∧ r.1 = .handT ∧ r.2.c = 0) ∨ (0 < c ∧ r.2.c < c)) := by
  induction h with
  | last => exact ⟨rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  | stay => exact ⟨rfl, rfl, rfl, rfl, .inr ⟨Nat.succ_pos _, Nat.lt_succ_self _⟩⟩
  | link _ _ _ _ h2 _ ih =>
    obtain ⟨-, A', rfl⟩ := chainPush_read h2
    obtain ⟨g1, g2, g3, g4, g5⟩ := ih
    exact ⟨g1, g2, g3, g4, .inr ⟨Nat.succ_pos _, by lia⟩⟩

theorem rChain_read : ∀ {c : Nat} {s : MS} {σ σ' : RState} {r : Next}, rChain P c s σ = .ok (r, σ') → σ' = σ
  | 0, s, σ, σ', r, h => by rw [rChain] at h; cases h; rfl
  | c + 1, s, σ, σ', r, h => by
    rw [rChain] at h
    split at h
    · cases h; rfl
    obtain ⟨o, σ₁, h1, hh⟩ := RM.bind_ok.mp h; clear h; have h := hh; clear hh
    obtain ⟨rfl, -⟩ := chainNext_read h1
    cases o with
    | none => cases h; rfl
    | some qx =>
      obtain ⟨s', σ₂, h1, hh⟩ := RM.bind_ok.mp h; clear h; have h := hh; clear hh
      obtain ⟨rfl, -⟩ := chainPush_read h1
      exact rChain_read h

/-- What a hit gives: a kept form of the range 0, and nothing is written. -/
theorem rHotHit_ok {s : MS} {m : Nat} {p : Handle} {σ σ' : RState} {o : Option Next} (h : rHotHit P s m p σ = .ok (o, σ')) :
    σ' = σ ∧ ∀ r, o = some r → ∃ q, wantGetH P.eager P.fe p σ = .ok (some q, σ) ∧ spineIs σ.store s.A s.t s.a m p = true ∧ s.mode ≠ 1 ∧ σ.store.lbr q = 0 ∧
      lamsLe σ.store (s.sb - (s.a + m)) q = true ∧ rChain P s.c { s with t := q, a := s.a + m } σ = .ok (r, σ) := by
  unfold rHotHit at h
  split at h
  · cases h; exact ⟨rfl, fun _ h => nomatch h⟩
  rename_i hm
  rw [runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl)] at h
  split at h
  · cases h; exact ⟨rfl, fun _ h => nomatch h⟩
  rename_i hs
  have h1 : wantGetH P.eager P.fe p σ = .ok (if P.eager || !P.fe.ovl.isEmpty then none else σ.getW p, σ) := rfl
  rw [runBind h1] at h
  generalize (if P.eager || !P.fe.ovl.isEmpty then none else σ.getW p) = w at h h1
  cases w with
  | none => cases h; exact ⟨rfl, fun _ h => nomatch h⟩
  | some q =>
  dsimp only at h
  rw [runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl)] at h
  split at h
  · rename_i hq
    obtain ⟨r₀, σ₁, h2, h3⟩ := RM.bind_ok.mp h
    obtain rfl := rChain_read h2
    cases h3
    exact ⟨rfl, fun r hr => by obtain rfl := Option.some.inj hr; exact ⟨q, h1, by simpa using hs, hm, hq.1, hq.2, h2⟩⟩
  · cases h; exact ⟨rfl, fun _ h => nomatch h⟩

/-- An answer of the table's question is a hit's. -/
theorem rHot_some {s : MS} {mI : Nat} {σ σ' : RState} {r : Next} (h : rHot P s mI σ = .ok (some r, σ')) :
    mI + 1 < s.sb - s.a ∧ ∃ p, rHotHit P s (mI + 1) p σ = .ok (some r, σ') := by
  unfold rHot at h
  split at h
  · cases h
  rename_i h1
  dsimp only at h
  split at h
  · cases h
  obtain ⟨v, σ₀, h2, h3⟩ := RM.bind_ok.mp h
  rw [(Red.readS_ok.mp h2).2] at h3
  revert h3
  clear h
  intro h
  split at h
  · split at h
    · cases h
    rw [runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl)] at h
    split at h
    · obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h; cases h
    split at h
    · obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h; cases h
    split at h
    · obtain ⟨_, _, _, h⟩ := RM.bind_ok.mp h; cases h
    · exact ⟨by lia, _, h⟩
  · cases h

end ConLecheX86.Link.Head
