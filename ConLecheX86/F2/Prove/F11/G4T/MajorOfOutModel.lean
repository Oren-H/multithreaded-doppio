import ConLecheX86.F2.Prove.F11.G4T.MajorOfCuts
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.M4b.Proof.Facts.ExprOps
import ConLecheX86.M3b.ProjGuardLink
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.Out
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.IbTargetMajorOf ConLecheX86.Prove.F11.G4T.IbTargetMajorOf.Out

open_if_ns ConLecheX86.F2.Prove.F11

/-! ## The loops in the model's `allM` / `anyM` -/

section Loops

variable {σ : Type}

theorem am_bind_ok {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s1 : σ} {a : α}
    (hx : x s = .ok (a, s1)) : (x >>= f) s = f a s1 := by
  show (x s >>= fun p => f p.1 p.2) = _
  rw [hx]; rfl

theorem am_bind_err {α β : Type} {x : AM σ α} {f : α → AM σ β} {s : σ} {e : Exit}
    (hx : x s = .error e) : (x >>= f) s = .error e := by
  show (x s >>= fun p => f p.1 p.2) = _
  rw [hx]; rfl

theorem allM_append_true {p : Handle → AM σ Bool} : ∀ {l1 : List Handle} (l2 : List Handle) {s0 s1 : σ},
    l1.allM p s0 = .ok (true, s1) → (l1 ++ l2).allM p s0 = l2.allM p s1
  | [], l2, s0, s1, h => by
    have h' : (Except.ok (true, s0) : Except Exit (Bool × σ)) = .ok (true, s1) := h
    cases h'; rfl
  | a :: as, l2, s0, s1, h => by
    rw [List.cons_append]
    simp only [List.allM] at h ⊢
    cases hp : p a s0 with
    | error e => rw [am_bind_err hp] at h; cases h
    | ok v =>
      obtain ⟨b, s'⟩ := v
      rw [am_bind_ok hp] at h ⊢
      cases b with
      | false => cases h
      | true => exact allM_append_true l2 h

theorem anyM_append_false {p : Handle → AM σ Bool} : ∀ {l1 : List Handle} (l2 : List Handle) {s0 s1 : σ},
    l1.anyM p s0 = .ok (false, s1) → (l1 ++ l2).anyM p s0 = l2.anyM p s1
  | [], l2, s0, s1, h => by
    have h' : (Except.ok (false, s0) : Except Exit (Bool × σ)) = .ok (false, s1) := h
    cases h'; rfl
  | a :: as, l2, s0, s1, h => by
    rw [List.cons_append]
    simp only [List.anyM] at h ⊢
    cases hp : p a s0 with
    | error e => rw [am_bind_err hp] at h; cases h
    | ok v =>
      obtain ⟨b, s'⟩ := v
      rw [am_bind_ok hp] at h ⊢
      cases b with
      | true => cases h
      | false => exact anyM_append_false l2 h

theorem allM_take_succ {p : Handle → AM σ Bool} {l : List Handle} {i : Nat} (hi : i < l.length) {s0 s1 s2 : σ}
    (h1 : (l.take i).allM p s0 = .ok (true, s1)) (h2 : p l[i] s1 = .ok (true, s2)) :
    (l.take (i + 1)).allM p s0 = .ok (true, s2) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, allM_append_true _ h1]
  simp only [List.allM]
  rw [am_bind_ok h2]
  rfl

theorem anyM_take_succ_false {p : Handle → AM σ Bool} {l : List Handle} {i : Nat} (hi : i < l.length)
    {s0 s1 s2 : σ} (h1 : (l.take i).anyM p s0 = .ok (false, s1)) (h2 : p l[i] s1 = .ok (false, s2)) :
    (l.take (i + 1)).anyM p s0 = .ok (false, s2) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, anyM_append_false _ h1]
  simp only [List.anyM]
  rw [am_bind_ok h2]
  rfl

theorem anyM_of_take_true {p : Handle → AM σ Bool} {l : List Handle} {i : Nat} (hi : i < l.length)
    {s0 s1 s2 : σ} (h1 : (l.take i).anyM p s0 = .ok (false, s1)) (h2 : p l[i] s1 = .ok (true, s2)) :
    l.anyM p s0 = .ok (true, s2) := by
  rw [← List.take_append_drop i l, anyM_append_false _ h1, List.drop_eq_getElem_cons hi]
  simp only [List.anyM]
  rw [am_bind_ok h2]
  rfl

end Loops

/-! ## The closed test -/

section Closed

variable {σ : Type} [IndCtx σ]

/-- `outsideM`'s `allM` predicate. -/
def closedF (nP : Nat) (x : Handle) : AM σ Bool := do
  if (← bvarB coreWalkFuel x) != 0 then pure false
  else pure (decide ((← fvarB coreWalkFuel x) ≤ nP))

theorem mo_view_ok {s : σ} {h : Handle} {w : NodeE} (hv : (IndCtx.store s).viewE? h = some w) :
    (view h : AM σ NodeE) s = .ok (w, s) :=
  ConLecheX86.Prove.F11.WalkPureAux.view_run hv

theorem mo_bbGo_tot {s : σ} (hwf : (IndCtx.store s).WF) : ∀ (fuel : Nat) (h : Handle)
    (m : Std.HashMap Handle Nat), ((IndCtx.store s).viewE? h).isSome = true → h < 3 * fuel →
    ∃ p, (bvarBoundGoSh m fuel h : AM σ (Nat × Std.HashMap Handle Nat)) s = .ok (p, s)
  | 0, h, m, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, h, m, hvs, hlt => by
    obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hvs
    have hk := ConLecheX86.Prove.F11.WalkPureAux.kids hwf hv
    have fl := fun {c : Nat} (hc : c + 3 ≤ h) => ConLecheX86.Prove.F11.WalkPureAux.fuel_lt hc hlt
    rw [bvarBoundGoSh.eq_2]
    cases hmh : m[h]? with
    | some r => exact ⟨_, rfl⟩
    | none =>
      dsimp only
      rw [am_bind_ok (mo_view_ok hv)]
      cases w with
      | bvar j => exact ⟨_, rfl⟩
      | fvar _ _ => exact ⟨_, rfl⟩
      | sort _ => exact ⟨_, rfl⟩
      | const _ _ => exact ⟨_, rfl⟩
      | natLit _ => exact ⟨_, rfl⟩
      | strLit _ => exact ⟨_, rfl⟩
      | app f a =>
        obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
        obtain ⟨⟨n1, m1⟩, r1⟩ := mo_bbGo_tot hwf fuel f m hf (fl hf3)
        obtain ⟨⟨n2, m2⟩, r2⟩ := mo_bbGo_tot hwf fuel a m1 ha (fl ha3)
        dsimp only
        rw [am_bind_ok r1]
        dsimp only
        rw [am_bind_ok r2]
        exact ⟨_, rfl⟩
      | lam f a =>
        obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
        obtain ⟨⟨n1, m1⟩, r1⟩ := mo_bbGo_tot hwf fuel f m hf (fl hf3)
        obtain ⟨⟨n2, m2⟩, r2⟩ := mo_bbGo_tot hwf fuel a m1 ha (fl ha3)
        dsimp only
        rw [am_bind_ok r1]
        dsimp only
        rw [am_bind_ok r2]
        exact ⟨_, rfl⟩
      | forallE f a =>
        obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
        obtain ⟨⟨n1, m1⟩, r1⟩ := mo_bbGo_tot hwf fuel f m hf (fl hf3)
        obtain ⟨⟨n2, m2⟩, r2⟩ := mo_bbGo_tot hwf fuel a m1 ha (fl ha3)
        dsimp only
        rw [am_bind_ok r1]
        dsimp only
        rw [am_bind_ok r2]
        exact ⟨_, rfl⟩
      | letE t v b =>
        obtain ⟨⟨ht, ht3⟩, ⟨hv', hv3⟩, ⟨hb, hb3⟩⟩ := hk
        obtain ⟨⟨n1, m1⟩, r1⟩ := mo_bbGo_tot hwf fuel t m ht (fl ht3)
        obtain ⟨⟨n2, m2⟩, r2⟩ := mo_bbGo_tot hwf fuel v m1 hv' (fl hv3)
        obtain ⟨⟨n3, m3⟩, r3⟩ := mo_bbGo_tot hwf fuel b m2 hb (fl hb3)
        dsimp only
        rw [am_bind_ok r1]
        dsimp only
        rw [am_bind_ok r2]
        dsimp only
        rw [am_bind_ok r3]
        exact ⟨_, rfl⟩
      | proj sn i x =>
        obtain ⟨hx, hx3⟩ := hk
        obtain ⟨p1, r1⟩ := mo_bbGo_tot hwf fuel x m hx (fl hx3)
        dsimp only
        rw [am_bind_ok r1]
        exact ⟨_, rfl⟩

theorem mo_bvarB_tot {s : σ} (hwf : (IndCtx.store s).WF) {fuel : Nat} {h : Handle}
    (hvs : ((IndCtx.store s).viewE? h).isSome = true) (hlt : h < 3 * fuel) :
    ∃ n, (bvarB fuel h : AM σ Nat) s = .ok (n, s) := by
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hvs
  unfold bvarB
  rw [am_bind_ok (ConLecheX86.Link.Ind.Facts.ExprOpsAux.getStore_apply s)]
  dsimp only
  rw [hv]
  dsimp only
  by_cases hsat : ((IndCtx.store s).lbr h == satLbr) = true
  · rw [ite_eq_left hsat]
    obtain ⟨p, hp⟩ := mo_bbGo_tot hwf fuel h ∅ hvs hlt
    rw [am_bind_ok hp]
    exact ⟨_, rfl⟩
  · rw [ite_eq_right hsat]
    exact ⟨_, rfl⟩

end Closed

/-! ### No loose bvar in the window `[d, d + w)`, every index below `w`: the bound is `d` -/

theorem bvarBound_le_of_notIn {st : Store} (hwf : st.WF2) {w : Nat} (hw : 2 ^ 16 ≤ w) :
    ∀ (E : ConLeche.Expr) {h : Handle} {d : Nat}, st.decodeE h = some E →
      ConLeche.Expr.hasLooseBVarInP w E d = false → E.bvarBound ≤ d := by
  intro E
  induction E with
  | bvar j =>
    intro h d hd hn
    have hv := ConLecheX86.Link.decodeE_bvar_inv hd
    have hj : j < 2 ^ 16 := by
      obtain ⟨ent, hent, he⟩ := node?_eq_some (ConLecheX86.Link.node?_of_viewE hv)
      have := hwf.fits h ent hent
      rw [he] at this
      simpa [Node.fits] using this
    rw [ConLecheX86.Link.pg_inP_bvar] at hn
    simp only [ConLeche.Expr.bvarBound]
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hn
    omega
  | fvar idx T _ => intro h d _ _; simp [ConLeche.Expr.bvarBound]
  | sort u => intro h d _ _; simp [ConLeche.Expr.bvarBound]
  | const n us => intro h d _ _; simp [ConLeche.Expr.bvarBound]
  | lit l => intro h d _ _; simp [ConLeche.Expr.bvarBound]
  | app F A ihF ihA =>
    intro h d hd hn
    obtain ⟨f, a, -, -, -, hf, ha⟩ := ConLecheX86.Link.decodeE_app_inv hd
    rw [ConLecheX86.Link.pg_inP_app, Bool.or_eq_false_iff] at hn
    have h1 := ihF hf hn.1
    have h2 := ihA ha hn.2
    simp only [ConLeche.Expr.bvarBound, Nat.max_le]
    exact ⟨h1, h2⟩
  | lam T B ihT ihB =>
    intro h d hd hn
    obtain ⟨t, b, -, -, -, ht, hb⟩ := ConLecheX86.Link.decodeE_lam_inv hd
    rw [ConLecheX86.Link.pg_inP_lam, Bool.or_eq_false_iff] at hn
    have h1 := ihT ht hn.1
    have h2 := ihB hb hn.2
    simp only [ConLeche.Expr.bvarBound, Nat.max_le]
    exact ⟨h1, by omega⟩
  | forallE T B ihT ihB =>
    intro h d hd hn
    obtain ⟨t, b, -, -, -, ht, hb⟩ := ConLecheX86.Link.decodeE_forallE_inv hd
    rw [ConLecheX86.Link.pg_inP_forallE, Bool.or_eq_false_iff] at hn
    have h1 := ihT ht hn.1
    have h2 := ihB hb hn.2
    simp only [ConLeche.Expr.bvarBound, Nat.max_le]
    exact ⟨h1, by omega⟩
  | letE T V B ihT ihV ihB =>
    intro h d hd hn
    obtain ⟨t, v, b, -, -, -, -, ht, hv, hb⟩ := ConLecheX86.Link.decodeE_letE_inv hd
    rw [ConLecheX86.Link.pg_inP_letE, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hn
    have h1 := ihT ht hn.1.1
    have h2 := ihV hv hn.1.2
    have h3 := ihB hb hn.2
    simp only [ConLeche.Expr.bvarBound, Nat.max_le]
    exact ⟨⟨h1, h2⟩, by omega⟩
  | proj n i S ih =>
    intro h d hd hn
    obtain ⟨-, e, -, -, -, -, he⟩ := ConLecheX86.Link.decodeE_proj_inv hd
    rw [ConLecheX86.Link.pg_inP_proj] at hn
    simp only [ConLeche.Expr.bvarBound]
    exact ih he hn

variable (T : TierI)

/-- **The closed step**: `has_loose_bvar_in(0, 2^32 - 1, x)` answered `false` and `ib_fvar_range(x)` answered
`r ≤ nP` from the state it left; the model's `closedF nP x` answers `true` from the first state, to the second's. -/
theorem closed_step {σ0 σ1 σ2 : RState} {x : Handle} {nP r : Nat} (hwf : σ0.store.WF2) (hl : LiveE σ0.store x)
    (hh : hasLooseBVarInH 0 4294967295 x σ0 = .ok (false, σ1))
    (hf : @fvarB RState T.I coreWalkFuel x σ1 = .ok (r, σ2)) (hr : r ≤ nP) :
    σ1 = σ0 ∧ @closedF RState T.I nP x σ0 = .ok (true, σ2) := by
  have hw0 : ¬ (4294967295 : Nat) = 0 := by decide
  unfold hasLooseBVarInH at hh
  rw [ite_eq_right hw0] at hh
  obtain ⟨hL, hs⟩ := ConLecheX86.Link.pg_readS_ok.mp hh
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hwf.toWF hv)
  rw [ConLecheX86.Link.pg_looseBVarInS_spec hwf.toWF hE] at hL
  have hn : ConLeche.Expr.hasLooseBVarInP 4294967295 E 0 = false := Option.some.inj hL
  have hb0 : E.bvarBound = 0 := Nat.le_zero.mp (bvarBound_le_of_notIn hwf (by decide) E hE hn)
  have hwf' : (@IndCtx.store RState T.I σ0).WF := by rw [T.store_eq]; exact hwf.toWF
  have hvs : ((@IndCtx.store RState T.I σ0).viewE? x).isSome = true := by rw [T.store_eq]; exact hl
  obtain ⟨n, hb⟩ := @mo_bvarB_tot RState T.I σ0 hwf' coreWalkFuel x hvs
    (ConLecheX86.Prove.F11.WalkPureAux.lt_fuel (ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf hl))
  obtain ⟨-, hnv⟩ := @ConLecheX86.Link.Ind.Facts.ExprOpsAux.bvarB_run RState T.I _ _ _ _ _ hwf' hb
  have hn0 : n = 0 := by rw [hnv E (by rw [T.store_eq]; exact hE), hb0]
  subst hn0
  rw [hs] at hf
  refine ⟨hs, ?_⟩
  unfold closedF
  rw [am_bind_ok hb]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [am_bind_ok hf]
  simp only [decide_eq_true hr]
  rfl

/-- **The model's outside arm from its steps.** -/
theorem outsideM_ok {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {pfvs args : List Handle}
    {I us q : Handle} {σ0 σ1 σ2 σ3 σ4 σ5 : RState} {nPc : Nat} {ctors : List (CValH × Nat)} {nIdx : Nat}
    {sI : Handle}
    (hwf : σ0.store.WF) (hq : σ0.store.decodeN q = some ConLeche.quotName) (hIq : I ≠ q)
    (hnc : @nestContainer RState T.I fe I σ0 = .ok (some (nPc, ctors), σ1))
    (hlen : nPc ≤ args.length)
    (hall : (args.take nPc).allM (@closedF RState T.I p.nP) σ1 = .ok (true, σ2))
    (hany : (args.take nPc).anyM (@nestOcc RState T.I p.memberNames 0 0) σ2 = .ok (true, σ3))
    (hoi : @targetOutsideInstF2 RState T.I mode fe I us (args.take nPc) σ3 = .ok ((nIdx, sI), σ4))
    (hle : @lvlEq? RState T.I sI p.resSort σ4 = .ok (some true, σ5)) :
    @outsideM RState T.I mode fe p pfvs args I us σ0 =
      .ok ({ ind := I, lvls := us, ds := args.take nPc, nPc := nPc, nIdx := nIdx, ctors := ctors, member := none,
             nfs := [], pfvs := pfvs }, σ5) := by
  have hIq' : (I == q) = false := beq_false_of_ne hIq
  have hl : ((args.take nPc).length != nPc) = false := by
    rw [List.length_take, Nat.min_eq_left hlen]; exact bne_self_eq_false nPc
  unfold outsideM
  rw [am_bind_ok (pinQuot_hit T hwf hq)]
  simp only [hIq', Bool.false_eq_true, ↓reduceIte]
  rw [show @targetCtorsOf RState T.I fe I = @nestContainer RState T.I fe I from rfl]
  rw [am_bind_ok hnc]
  simp only [hl, Bool.false_eq_true, ↓reduceIte]
  refine (am_bind_ok hall).trans ?_
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [am_bind_ok hany]
  simp only [↓reduceIte]
  rw [am_bind_ok hoi, am_bind_ok hle]
  rfl

/-! ## Store facts the calls ask -/

theorem opt2_isSome {α β γ : Type} {f : α → β → γ} {a : Option α} {b : Option β}
    (h : (opt2 f a b).isSome) : a.isSome ∧ b.isSome := by
  cases a <;> cases b <;> simp_all [opt2]

theorem viewN_of_decodeN_isSome {st : Store} {h : Handle} (hd : (st.decodeN h).isSome) :
    ∃ v, st.viewN? h = some v := by
  cases hn : st.viewN? h with
  | some v => exact ⟨v, rfl⟩
  | none => rw [Store.decodeN.eq_def, hn] at hd; simp at hd

theorem viewLs_of_decodeLs_isSome {st : Store} {h : Handle} (hd : (st.decodeLs h).isSome) :
    ∃ vs, st.viewLs? h = some vs := by
  cases hn : st.viewLs? h with
  | some vs => exact ⟨vs, rfl⟩
  | none => unfold Store.decodeLs at hd; rw [hn] at hd; simp at hd

theorem liveE_of_decodeE {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) : LiveE st h := by
  obtain ⟨v, hv⟩ := live_of_decodeE hd
  unfold LiveE Store.viewE?
  rw [hv]; rfl

theorem spine_live_go {st : Store} (hwf : st.WF2) : ∀ (e : Handle) (acc args : List Handle),
    (∀ a ∈ acc, LiveE st a ∧ a < 2 ^ 32) → LiveE st e → Red.appArgsAccS st e acc = some args →
    ∀ a ∈ args, LiveE st a ∧ a < 2 ^ 32
  | e, acc, args, hacc, he, hA => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp he
    by_cases happ : ∃ f a, v = .app f a
    · obtain ⟨f, a, rfl⟩ := happ
      have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf.toWF hv
      rw [ConLecheX86.Link.decodeE_of_view hwf.toWF hv] at hs
      obtain ⟨hf, ha⟩ := opt2_isSome hs
      have hfe : f < e := by
        rw [Red.appArgsAccS, hv] at hA
        by_cases hfe : f < e
        · exact hfe
        · simp only [hfe, ite_false, reduceCtorEq] at hA
      rw [ConLecheX86.Prove.F5.Spine.appArgsAccS_app hv hfe] at hA
      have hal := liveE_of_decodeE ha
      refine spine_live_go hwf f (a :: acc) args ?_ (liveE_of_decodeE hf) hA
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hal, ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf hal⟩
      · exact hacc x hx
    · rw [ConLecheX86.Prove.F5.Spine.appArgsAccS_other hv (fun f a h => happ ⟨f, a, h⟩)] at hA
      cases hA
      exact hacc
  termination_by e => e

/-- A constant node's name is a name node, its level list a level-list node, both below `2^32`. -/
theorem const_facts {st : Store} (hwf : st.WF2) {h I us : Handle} (hv : st.viewE? h = some (.const I us)) :
    IsNameN st I ∧ FSpec.NameNode st I ∧ FSpec.LsNode st us ∧ I < 2 ^ 32 ∧ us < 2 ^ 32 := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf.toWF hv
  rw [ConLecheX86.Link.decodeE_of_view hwf.toWF hv] at hs
  obtain ⟨hn, hls⟩ := opt2_isSome hs
  obtain ⟨nv, hnv⟩ := viewN_of_decodeN_isSome hn
  obtain ⟨vs, hvs⟩ := viewLs_of_decodeLs_isSome hls
  have hn' := ConLecheX86.Link.node?_of_viewN hnv
  have hl' := ConLecheX86.Link.node?_of_viewLs hvs
  exact ⟨⟨nv, hn'⟩, ⟨nv, hn'⟩, ⟨vs, hvs⟩, (handle_bounds hwf.toWF hn').2, (handle_bounds hwf.toWF hl').2⟩

/-- The spine arguments of a live node are live nodes below `2^32`. -/
theorem spine_live {st : Store} (hwf : st.WF2) {e : Handle} {args : List Handle} (he : LiveE st e)
    (hA : Red.appArgsAccS st e [] = some args) : ∀ a ∈ args, LiveE st a ∧ a < 2 ^ 32 :=
  spine_live_go hwf e [] args (fun _ h => absurd h List.not_mem_nil) he hA

/-- A level node is below `2^32` and decodes. -/
theorem level_facts {st : Store} (hwf : st.WF2) {l : Handle} (hv : (st.viewL? l).isSome) :
    l < 2 ^ 32 ∧ (st.decodeL l).isSome := by
  obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp hv
  exact ⟨(handle_bounds hwf.toWF (ConLecheX86.Link.node?_of_viewL hv')).2,
    ConLecheX86.Link.decodeL_isSome_of_view hwf.toWF hv'⟩

end ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.Out
