module

public import ConLecheX86.F2.Models.Head.Mask
public import ConLecheX86.F2.Models.Head.Cheap
public import ConLecheX86.M3k.MaskTrace
public import ConLecheX86.M4a.HeadEnv
import ConLecheX86.F2.Models.Head.LinkIota
import ConLeche.Verify.InferLeaves

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLecheX86.Link ConLecheX86.Model Lean.Order

/-! ## What the environment gives -/

theorem noOp_of {K : Name} (h : natOpName K = false) (hs : K ≠ natSuccName) : NoOp K := by
  refine ⟨hs, fun e => ?_, fun e => ?_⟩
  · rw [natOpName_of_bin (.inr e)] at h; cases h
  · rw [natOpName_of_bin (.inl e)] at h; cases h

/-- `Nat.succ` is a constructor of `Nat`. -/
theorem succ_family {env : Env} (henv : EnvWF env) {cv : ConstantVal} {nP nF : Nat} {T : Name} (h : env.find? natSuccName = some (.ctorInfo cv nP nF T)) : T = natName := by
  have hm := List.mem_of_find?_eq_some h
  have hn : (ConstantInfo.ctorInfo cv nP nF T).name = natSuccName := by have := List.find?_some h; exact beq_iff_eq.mp this
  have h1 := henv.shapes _ hm
  have h2 := henv.ctors _ hm cv nP nF T rfl
  have hne1 : natSuccName ≠ natName := by decide
  have hne2 : natSuccName ≠ natZeroName := by decide
  unfold litShapeOk at h1
  rw [hn, ite_eq_right hne1, ite_eq_right hne2, ite_eq_left rfl] at h1
  simp only [natSuccOk, ConstantInfo.toConstantVal, Bool.and_eq_true] at h1
  obtain ⟨us, hT⟩ := h2
  have h3 := h1.2
  split at h3
  · rename_i c1 c2 hty
    rw [hty] at hT
    simp only [Bool.and_eq_true, beq_iff_eq] at h3
    rw [h3.2] at hT
    simp only [Expr.piResult, Expr.getAppFn, Expr.const.injEq] at hT
    exact hT.1.symm
  · cases h3

theorem ctorsOK {env : Env} (henv : EnvWF env) (hH : HeadEnv env) : CtorsOK env := fun K cv nP nF T hf => by
  by_cases hs : K = natSuccName
  · subst hs; exact .inr ⟨rfl, succ_family henv hf⟩
  · refine .inl (noOp_of ?_ hs)
    cases hn : natOpName K with
    | false => rfl
    | true => obtain ⟨_, _, _, e⟩ := hH.ops _ _ hf hn; cases e

theorem tabOp {env : Env} (hH : HeadEnv env) : TabOp env := fun sn i e he => by
  obtain ⟨T, h1, -, rfl⟩ := Env.findProj?_some he
  obtain ⟨cv, nP, nF, I, hf⟩ := hH.tab.find h1
  have hm := (Env.findTable?_mem h1).1
  refine ⟨⟨cv, nP, nF, I, hf⟩, noOp_of ?_ (hH.tabs T hm).1⟩
  show natOpName T.ctor = false
  cases hn : natOpName T.ctor with
  | false => rfl
  | true => obtain ⟨_, _, _, e⟩ := hH.ops _ _ hf hn; cases e

theorem noOp_defn {env : Env} (hH : HeadEnv env) {K : Name} {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint} (hf : env.find? K = some (.defnInfo cv v hint))
    (hN : NoOpN K) : NoOp K :=
  ⟨fun e => (by subst e; obtain ⟨_, _, _, _, h⟩ := hH.nat.2.2 _ hf; cases h), hN.1, hN.2⟩

/-! ## The terms of the trace -/

mutual
/-- The term that a value stands for. -/
def den (d : Nat) : XV → Expr
  | .hole j => hole d j
  | .clo T V => T.instantiateList (dens d V)
def dens (d : Nat) : List XV → List Expr
  | [] => []
  | v :: V => den d v :: dens d V
end

theorem dens_eq (d : Nat) : ∀ V : List XV, dens d V = V.map (den d)
  | [] => rfl
  | v :: V => by rw [dens, List.map_cons, dens_eq d V]

theorem dens_length (d : Nat) (V : List XV) : (dens d V).length = V.length := by rw [dens_eq, List.length_map]

theorem dens_get {d i : Nat} {V : List XV} {v : XV} (h : V[i]? = some v) : (dens d V)[i]? = some (den d v) := by rw [dens_eq, List.getElem?_map, h]; rfl

/-- The term at the head `T` under `V` with the arguments `S`. -/
def tm (d : Nat) (T : Expr) (V S : List XV) : Expr := (⟨T, dens d V, dens d S⟩ : TState).term

theorem tm_eq (d : Nat) (T : Expr) (V S : List XV) : tm d T V S = Expr.mkAppN (T.instantiateList (dens d V)) (dens d S) := rfl

/-- A value whose terms reach into their environments alone and have no free variable from `d` on. -/
inductive XVOk (d : Nat) : XV → Prop
  | hole (j : Nat) : XVOk d (.hole j)
  | clo {T : Expr} {V : List XV} : T.WScoped d → T.looseBVarsBounded V.length = true → (∀ v ∈ V, XVOk d v) → XVOk d (.clo T V)

variable {d : Nat}

/-- Closed values put into a term that reaches no further leave a closed one. -/
theorem inst_bounded : ∀ {V : List Expr}, (∀ v ∈ V, v.looseBVarsBounded 0 = true) → ∀ {T : Expr} {k : Nat}, T.looseBVarsBounded (k + V.length) = true →
    (T.instantiateList V k).looseBVarsBounded k = true
  | [], _, T, k, h => by rw [Expr.instantiateList_nil]; exact h
  | v :: V, hV, T, k, h => by
    rw [Expr.instantiateList_cons]
    refine Expr.looseBVarsBounded_instantiate1_gen (hV v (by simp)) (inst_bounded (fun w hw => hV w (by simp [hw])) ?_)
    rw [show k + 1 + V.length = k + (v :: V).length by simp only [List.length_cons]; omega]
    exact h

theorem den_closed : ∀ {v : XV}, XVOk d v → (den d v).looseBVarsBounded 0 = true := by
  intro v h
  induction h with
  | hole j => rfl
  | @clo T V hT hb hV ih =>
    show (T.instantiateList (dens d V)).looseBVarsBounded 0 = true
    refine inst_bounded (fun x hx => ?_) (by rw [dens_length, Nat.zero_add]; exact hb)
    rw [dens_eq] at hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact ih v hv

theorem vals_dens {V : List XV} (hV : ∀ v ∈ V, XVOk d v) : Vals (dens d V) := fun x hx => by
  rw [dens_eq] at hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  exact den_closed (hV v hv)

/-- A term sees of its environment what it reaches. -/
theorem inst_dens_take {T : Expr} {n : Nat} {V : List XV} (hb : T.looseBVarsBounded n = true) :
    T.instantiateList (dens d V) = T.instantiateList (dens d (V.take n)) := by
  rw [← inst_take (V := dens d V) hb, dens_eq, dens_eq, List.map_take]

/-- A value without an open argument stands for a term of depth `d`. -/
theorem den_shut {v : XV} (h : v.Shut) : XVOk d v → (den d v).WScoped d := by
  induction h with
  | @clo T V n hb hn hV ih =>
    intro hk
    cases hk with
    | clo hT _ hk =>
      show (T.instantiateList (dens d V)).WScoped d
      rw [inst_dens_take hb]
      refine Expr.WScoped.instantiateList (fun x hx => ?_) 0 hT
      rw [dens_eq] at hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
      exact ih v hv (hk v (List.mem_of_mem_take hv))

theorem wscoped_mkAppN : ∀ {xs : List Expr} {H : Expr}, (Expr.mkAppN H xs).WScoped d ↔ H.WScoped d ∧ ∀ x ∈ xs, x.WScoped d
  | [], H => by simp [Expr.mkAppN]
  | x :: xs, H => by
    rw [show Expr.mkAppN H (x :: xs) = Expr.mkAppN (.app H x) xs from rfl, wscoped_mkAppN]
    simp only [Expr.WScoped, List.mem_cons, forall_eq_or_imp, and_assoc]

/-! ## The proof record at the head -/

section Rec

variable {env : Env}

theorem headOf_rec {T H : Expr} {V : List XV} (h : HeadOf T V H) (hV : ∀ v ∈ V, XVOk d v) :
    proofPW env.find? env.findTable? (T.instantiateList (dens d V)) = proofPW env.find? env.findTable? H := by
  induction h with
  | @here H V hH =>
    cases H with
    | const K us => simp [Expr.instantiateList]
    | fvar i t => simp [Expr.instantiateList]
    | proj sn i e => rw [Expr.instantiateList]; rfl
    | _ => exact hH.elim
  | @app F B H V _ ih => rw [Expr.instantiateList]; exact ih hV
  | @var i T H V W hi _ ih =>
    have hm := hV _ (List.mem_of_getElem? hi)
    rw [inst_bvar (dens_get hi) (den_closed hm)]
    cases hm with
    | clo _ _ hW => exact ih hW

end Rec

/-! ## Reductions with the arguments open -/

section Red

variable {eager : Bool} {env : Env} {mode : CheckMode} {c : Bool}

/-- Steps in front of a reduction. -/
theorem HUp.red_of {s s' : TState} {t : Expr} (h : HUp mode eager env d c s s') (hV : Vals s.V) (hV' : Vals s'.V) (hr : Red mode eager env d c s'.term t) :
    Red mode eager env d c s.term t := fun f hf => by
  rw [term_fill hf hV]
  exact (h f hf _).mp (by rw [← term_fill hf hV']; exact hr f hf)

/-- A head without an open argument is brought to its own answer first. -/
theorem Red.head {F R t : Expr} {as : List Expr} (hF : F.WScoped d) (hR : R.WScoped d) (h : whnfCore mode eager env d F c = .ok R)
    (hr : Red mode eager env d c (Expr.mkAppN R as) t) : Red mode eager env d c (Expr.mkAppN F as) t := fun f hf => by
  have := hr f hf
  rw [fill_mkAppN, fill_scoped hR] at this
  rw [fill_mkAppN, fill_scoped hF]
  exact ((Up.of_ok h).mkAppN _ _).mp this

/-- The function part of what has an answer has one. -/
theorem fun_answer {F v : Expr} : ∀ {as : List Expr}, whnfCore mode eager env d (Expr.mkAppN F as) c = .ok v → ∃ W, whnfCore mode eager env d F c = .ok W := by
  intro as
  induction as generalizing F with
  | nil => intro h; exact ⟨_, h⟩
  | cons a as ih =>
    intro h
    obtain ⟨u, hu⟩ := ih (F := .app F a) h
    rw [whnfCore_unfold, body_app] at hu
    obtain ⟨W, hW, -⟩ := bind_ok hu
    exact ⟨W, hW⟩

/-- **What the full mode answers is a projection only where `whnf` has found no field in its structure.** -/
theorem answer_proj {e F : Expr} {sn : Name} {i : Nat} (h : whnfCore mode eager env d e false = .ok (.proj sn i F)) :
    ∃ s, whnf mode eager env d F = .ok s ∧ reduceProjCore mode env sn i s = none := by
  have H := knot_induct_le mode env
    (fun eager wc => ∀ d e c v, wc d e c = .ok v → c = false → ∀ sn i F, v = Expr.proj sn i F →
      ∃ s, whnf mode eager env d F = .ok s ∧ reduceProjCore mode env sn i s = none)
    (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)
    (fun eager => CheckM.admissible_runs3 (fun d _ c (v : Expr) => c = false → ∀ sn i F, v = Expr.proj sn i F →
      ∃ s, whnf mode eager env d F = .ok s ∧ reduceProjCore mode env sn i s = none))
    (fun _ => admissible_const_true) (fun _ => admissible_const_true) (fun _ => admissible_const_true) (fun _ => admissible_const_true)
    (fun wc io dq inf wh hwc _ _ _ _ hle eager d e c v h hc sn i F hv => by
      subst hc
      cases e with
      | bvar i => exact nomatch h
      | app f x =>
        simp only [body_app] at h
        obtain ⟨u, hu, h⟩ := bind_ok h
        rcases appArm_inv h with ⟨ty, b, rfl, hk⟩ | ⟨_, ⟨e', -, hk⟩ | ⟨_, rfl⟩⟩
        · exact hwc eager d _ false v hk rfl sn i F hv
        · exact hwc eager d _ false v hk rfl sn i F hv
        · cases hv
      | proj sn' i' pe =>
        simp only [whnfCoreBody_proj, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨s, hs, h⟩ := bind_ok h
        cases hr : reduceProjCore mode env sn' i' s with
        | some m => rw [hr] at h; exact hwc eager d m false v h rfl sn i F hv
        | none =>
          rw [hr] at h; cases h; cases hv
          exact ⟨s, CheckM.ok_of_le ((hle eager).2.1 d F) hs, hr⟩
      | letE t x b => exact hwc eager d _ false v h rfl sn i F hv
      | _ => cases h; cases hv)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) eager
  exact H.1 d e false _ h rfl sn i F rfl

/-- **A projection that the full mode leaves as it is, the cheap mode leaves too.** -/
theorem stuck_cheap (hT : TabOp env) {sn : Name} {i : Nat} {F : Expr} (h : whnfCore mode eager env d (.proj sn i F) false = .ok (.proj sn i F)) :
    whnfCore mode eager env d (.proj sn i F) true = .ok (.proj sn i F) := by
  obtain ⟨s, hs, hr⟩ := answer_proj h
  obtain ⟨u, hu, hmv⟩ : ∃ u, whnfCore mode eager env d F false = .ok u ∧
      (reduceNat (pureFns mode eager env) env d u = .ok none → unfoldDefinition env u = none → s = u) := by
    rw [whnf_unfold] at hs
    unfold whnfBody at hs
    generalize whnfLoopFuel = N at hs
    cases N with
    | zero => exact nomatch hs
    | succ n =>
      unfold whnfLoop whnfStep at hs
      obtain ⟨u, hu, h⟩ := bind_ok hs
      refine ⟨u, hu, fun hn hd => ?_⟩
      obtain ⟨o, ho, h⟩ := bind_ok h
      rw [hn] at ho; cases ho
      dsimp only at h
      rw [hd] at h
      cases h; rfl
  obtain ⟨w, h1, h2, -⟩ := cheap_full hT hu
  cases hw : reduceProjCore mode env sn i w with
  | none => exact whnfCore_proj_none (by simpa using h1) hw
  | some m =>
    obtain ⟨g1, g2, g3⟩ := field_still (eager := eager) (d := d) hT hw
    rw [g1] at h2; cases h2
    have := hmv g2 g3
    subst this
    rw [hr] at hw; cases hw

end Red

/-! ## What stands still -/

section Still

variable {eager : Bool} {env : Env} {mode : CheckMode}

/-- A head that both modes leave as it is, whatever arguments are put in: no lambda, no constant. -/
theorem still_both (hT : TabOp env) {H : Expr} (as : List Expr) (hs : H.WScoped d) (hl : ∀ t b, H ≠ .lam t b) (hc : ∀ K us, H.getAppFn ≠ .const K us)
    (hw : whnfCore mode eager env d H false = .ok H) (hp : (∀ sn i F, H ≠ .proj sn i F) → whnfCore mode eager env d H true = .ok H) :
    ∀ c, Red mode eager env d c (Expr.mkAppN H as) (Expr.mkAppN H as) := fun c => by
  refine still_head as hs hl hc ?_
  cases c with
  | false => exact hw
  | true =>
    by_cases h : ∃ sn i F, H = .proj sn i F
    · obtain ⟨sn, i, F, rfl⟩ := h; exact stuck_cheap hT hw
    · exact hp fun sn i F e => h ⟨sn, i, F, e⟩

theorem keptW_ok {e v : Expr} {env : Env} (h : KeptW env e v) (hs : e.WScoped d) : whnfCore .verified false env d e = .ok v :=
  h.2 d (Expr.WScoped.to_wscopedB hs)

/-- **What `Stands` says**: in both modes the term is its own answer. -/
theorem stands_still {env : Env} (hT : TabOp env) {T : Expr} {V S : List XV} (h : Stands env T S) (hs : T.WScoped d) :
    ∀ c, Red .verified false env d c (tm d T V S) (tm d T V S) := by
  intro c
  rw [tm_eq]
  cases h with
  | @const K us ci _ hf hr =>
    rw [show (Expr.const K us).instantiateList (dens d V) = .const K us by simp [Expr.instantiateList]]
    exact still_const _ fun cv mI rP isK rules h => hr cv mI rP isK rules (by rw [hf] at h; exact Option.some.inj h)
  | @fvar i t =>
    rw [show (Expr.fvar i t).instantiateList (dens d V) = .fvar i t by simp [Expr.instantiateList]]
    exact still_both hT _ hs (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (whnfCore_fvar i t) (fun _ => whnfCore_fvar i t) c
  | @proj sn i F _ hb hk =>
    rw [Expr.instantiateList_eq_self (show (Expr.proj sn i F).looseBVarsBounded 0 = true from hb)]
    exact still_both hT _ hs (fun _ _ h => nomatch h) (proj_head sn i F) (keptW_ok hk hs) (fun h => absurd rfl (h sn i F)) c
  | @lam t b =>
    intro f _
    rw [show dens d [] = [] from rfl, show Expr.mkAppN ((Expr.lam t b).instantiateList (dens d V)) [] = .lam (t.instantiateList (dens d V)) (b.instantiateList (dens d V) 1) by
      simp [Expr.instantiateList, Expr.mkAppN]]
    exact whnfCore_lam _ _ _
  | @forallE t b =>
    intro f _
    rw [show (Expr.forallE t b).instantiateList (dens d V) = .forallE (t.instantiateList (dens d V)) (b.instantiateList (dens d V) 1) by simp [Expr.instantiateList],
      fill_mkAppN]
    exact whnfCore_stuck_head (whnfCore_forallE _ _) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _
  | @sort u =>
    intro f _
    rw [show (Expr.sort u).instantiateList (dens d V) = .sort u by simp [Expr.instantiateList], fill_mkAppN]
    exact whnfCore_stuck_head (whnfCore_sort _) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _
  | @lit l =>
    intro f _
    rw [show (Expr.lit l).instantiateList (dens d V) = .lit l by simp [Expr.instantiateList], fill_mkAppN]
    exact whnfCore_stuck_head (whnfCore_lit _) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) _

end Still

/-! ## What a trace says of its term -/

section Reads

variable {env : Env} {A : Nat → Prop}

variable (d env A) in
/-- At the beginning of a new comparison: the full mode brings the term to a question place. -/
def NN (e : Expr) : Prop := ∃ t, Red .verified false env d false e t ∧ MQ .verified false env d A t

variable (d env A) in
/-- In the loop: the cheap mode brings the term to one that goes on there, with at most `k` unfoldings. -/
def LL (k : Nat) (e : Expr) : Prop := ∃ t j, j ≤ k ∧ Red .verified false env d true e t ∧ ML .verified false env d A j t

variable (d env A) in
/-- What a trace at the place `p` says of its term. -/
def Reads : MPl → Nat → Expr → Prop
  | .loop, k, e => LL d env A k e
  | .new, _, e => NN d env A e
  | .field, k, e => NN d env A e ∧ LL d env A k e

/-- Steps in front, in both modes. -/
theorem Reads.back {p : MPl} {k : Nat} {e e' : Expr} (h : Reads d env A p k e') (hr : ∀ c t, Red .verified false env d c e' t → Red .verified false env d c e t) :
    Reads d env A p k e := by
  have hN : NN d env A e' → NN d env A e := fun ⟨t, h1, h2⟩ => ⟨t, hr _ _ h1, h2⟩
  have hL : LL d env A k e' → LL d env A k e := fun ⟨t, j, hj, h1, h2⟩ => ⟨t, j, hj, hr _ _ h1, h2⟩
  cases p with
  | loop => exact hL h
  | new => exact hN h
  | field => exact ⟨hN h.1, hL h.2⟩

theorem lt_loopFuel {j : Nat} (h : j ≤ 1024) : j < defeqLoopFuel := by unfold defeqLoopFuel; omega

/-- The term stands where the walk stops, and its arguments are asked. -/
theorem Reads.here {p : MPl} {j k : Nat} {e : Expr} (hr : ∀ c, Red .verified false env d c e e) (hl : ML .verified false env d A j e) (hj : j ≤ k) (hk : k ≤ 1024)
    (hq : p ≠ .loop → IsApp e ∧ ∃ pw, proofPW env.find? env.findTable? e = some pw) : Reads d env A p k e := by
  have hL : LL d env A k e := ⟨e, j, hj, hr true, hl⟩
  have hN : p ≠ .loop → NN d env A e := fun h => by
    obtain ⟨h1, pw, h2⟩ := hq h
    exact ⟨e, hr false, .new h1 h2 (hr true) (lt_loopFuel (Nat.le_trans hj hk)) hl⟩
  cases p with
  | loop => exact hL
  | new => exact hN (fun h => nomatch h)
  | field => exact ⟨hN (fun h => nomatch h), hL⟩

/-- Both sides are one term. -/
theorem Reads.shut {p : MPl} {k : Nat} {e : Expr} (hr : ∀ c, Red .verified false env d c e e) (hs : e.WScoped d) : Reads d env A p k e := by
  have hL : LL d env A k e := ⟨e, 0, Nat.zero_le _, hr true, .closed hs⟩
  have hN : NN d env A e := ⟨e, hr false, .closed hs⟩
  cases p with
  | loop => exact hL
  | new => exact hN
  | field => exact ⟨hN, hL⟩

/-- **A projection whose field is taken, met in the loop.** The cheap mode has taken the field too and goes on with it, or it leaves a projection, and a new comparison begins with
what the full mode makes of the field. -/
theorem field_loop (henv : EnvWF env) (hT : TabOp env) {sn : Name} {i k : Nat} {F R : Expr} {as : List Expr} (hF : (Expr.proj sn i F).WScoped d)
    (hk : whnfCore .verified false env d (.proj sn i F) false = .ok R) (hN : NN d env A (Expr.mkAppN R as)) (hL : LL d env A k (Expr.mkAppN R as)) :
    LL d env A k (Expr.mkAppN (.proj sn i F) as) := by
  obtain ⟨w, h1, h2, h3⟩ := cheap_full hT hk
  have hwR : R.WScoped d := whnfCore_WScoped henv hk hF
  have hww : w.WScoped d := whnfCore_WScoped henv h1 hF
  by_cases hR : w = R
  · subst hR
    obtain ⟨t, j, hj, g1, g2⟩ := hL
    exact ⟨t, j, hj, g1.head hF hww h1, g2⟩
  obtain ⟨sn', i', S, xs, rfl, hS⟩ := h3.resolve_left hR
  obtain ⟨hSs, hxs⟩ := wscoped_mkAppN.mp hww
  have hst : Red .verified false env d true (Expr.mkAppN (.proj sn i F) as) (Expr.mkAppN (.proj sn' i' S) (xs ++ as)) := by
    refine Red.head hF hww h1 ?_
    rw [← mkAppN_append]
    exact still_head _ hSs (fun _ _ h => nomatch h) (proj_head sn' i' S) hS
  obtain ⟨W, hW⟩ := fun_answer h2
  have hne : W ≠ .proj sn' i' S := fun e => by
    subst e
    rw [whnfCore_stuck_head hW (fun _ _ h => nomatch h) (proj_head sn' i' S) xs] at h2
    cases h2; exact hR rfl
  by_cases ha : xs ++ as = []
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp ha
    exact ⟨_, 0, Nat.zero_le _, hst, .closed hSs⟩
  obtain ⟨t, g1, g2⟩ := hN
  refine ⟨_, 0, Nat.zero_le _, hst, .field ha (by simpa only [Expr.WScoped] using hSs) hW hne ?_ g2⟩
  rw [mkAppN_append]
  exact g1.head hww hwR h2

/-- **The unfolded projection function**: the projection of the structure, with the arguments behind it. -/
theorem up_projFn {mode : CheckMode} {eager c : Bool} {sn : Name} {i : Nat} {ts ps xs : List Expr} {f : Expr} (hts : ts.length = ps.length + 1) :
    Up mode eager env c d (Expr.mkAppN (.proj sn i f) xs) (Expr.mkAppN (lams ts (.proj sn i (.bvar 0))) (ps ++ f :: xs)) := by
  have hu := (CRun.lams (mode := mode) (eager := eager) (env := env) (c := c) (d := d) ts (.proj sn i (.bvar 0)) (ps ++ [f]) [] xs (by simp [hts])).up
  have e1 : TState.term ⟨lams ts (.proj sn i (.bvar 0)), [], (ps ++ [f]) ++ xs⟩ = Expr.mkAppN (lams ts (.proj sn i (.bvar 0))) (ps ++ f :: xs) := by
    simp [TState.term, Expr.instantiateList_nil]
  have e2 : TState.term ⟨.proj sn i (.bvar 0), (ps ++ [f]).reverse ++ [], xs⟩ = Expr.mkAppN (.proj sn i f) xs := by
    simp [TState.term, inst_proj, Expr.instantiateList, Expr.instantiateList_nil]
  rw [e1, e2] at hu
  exact hu

theorem lamsE_levels (ks : List Name) (us : List Level) (b : Expr) : ∀ ts : List Expr,
    (lamsE ts b).instantiateLevelParams ks us = lams (ts.map (·.instantiateLevelParams ks us)) (b.instantiateLevelParams ks us)
  | [] => rfl
  | t :: ts => by
    show (Expr.lam t (lamsE ts b)).instantiateLevelParams ks us = _
    rw [Expr.instantiateLevelParams, lamsE_levels ks us b ts]; rfl

/-! ### The invariant of the environments -/

theorem XVOk.app {F B : Expr} {V : List XV} (h : XVOk d (.clo (.app F B) V)) : XVOk d (.clo F V) ∧ XVOk d (.clo B V) := by
  cases h with
  | clo h1 h2 h3 =>
    simp only [Expr.WScoped] at h1
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h2
    exact ⟨.clo h1.1 h2.1 h3, .clo h1.2 h2.2 h3⟩

theorem XVOk.scoped {T : Expr} {V : List XV} (h : XVOk d (.clo T V)) : T.WScoped d := by cases h with | clo h1 _ _ => exact h1

theorem XVOk.vals {T : Expr} {V : List XV} (h : XVOk d (.clo T V)) : ∀ v ∈ V, XVOk d v := by cases h with | clo _ _ h3 => exact h3

theorem XVOk.alone {T : Expr} (h : T.WScoped d) (hb : T.looseBVarsBounded 0 = true) : XVOk d (.clo T []) := .clo h hb (by simp)

theorem ok_cons {v : XV} {S : List XV} (hv : XVOk d v) (hS : ∀ v ∈ S, XVOk d v) : ∀ w ∈ v :: S, XVOk d w := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact hv
  · exact hS w hw

theorem den_alone {T : Expr} {V : List XV} (hb : T.looseBVarsBounded 0 = true) : den d (.clo T V) = T := Expr.instantiateList_eq_self hb

theorem tm_shut {T : Expr} {V S : List XV} (hb : T.looseBVarsBounded 0 = true) : tm d T V S = Expr.mkAppN T (dens d S) := by
  rw [tm_eq, Expr.instantiateList_eq_self hb]

theorem dens_ne {S : List XV} (h : S ≠ []) : dens d S ≠ [] := fun e => h (List.length_eq_zero_iff.mp (by rw [← dens_length d S, e]; rfl))

/-- The record that the walk has asked for. -/
theorem meets_rec {H : Expr} {p : MPl} (h : Meets env H p) (hp : p ≠ .loop) : ∃ pw, proofPW env.find? env.findTable? H = some pw := by
  cases p with
  | loop => exact absurd rfl hp
  | _ => obtain ⟨pw, h1, -⟩ := h; exact ⟨pw, h1⟩

/-- A head with asked arguments, at any place. -/
theorem Reads.head {p : MPl} {j k : Nat} {H : Expr} {S : List XV} (hr : ∀ c, Red .verified false env d c (Expr.mkAppN H (dens d S)) (Expr.mkAppN H (dens d S)))
    (hl : ML .verified false env d A j (Expr.mkAppN H (dens d S))) (hj : j ≤ k) (hk : k ≤ 1024) (hS : S ≠ []) (hm : Meets env H p) :
    Reads d env A p k (Expr.mkAppN H (dens d S)) :=
  .here hr hl hj hk fun hp => ⟨isApp_mkAppN (dens_ne hS), by obtain ⟨pw, h⟩ := meets_rec hm hp; exact ⟨pw, (proofPW_mkAppN _).trans h⟩⟩

/-- **A definition that both sides unfold.** -/
theorem Reads.unfold (henv : EnvWF env) (hH : HeadEnv env) {p : MPl} {k : Nat} {K : Name} {us : List Level} {cv : ConstantVal} {v e : Expr} {S : List XV}
    (hf : env.find? K = some (.defnInfo cv v .abbrev)) (hl : us.length = cv.levelParams.length) (hN : NoOpN K) (hm : Meets env (.const K us) p) (hS : S ≠ [])
    (hk : k + 1 ≤ 1024) (h : LL d env A k e)
    (hr : ∀ t, Red .verified false env d true e t → Red .verified false env d true (Expr.mkAppN (v.instantiateLevelParams cv.levelParams us) (dens d S)) t) :
    Reads d env A p (k + 1) (Expr.mkAppN (.const K us) (dens d S)) := by
  obtain ⟨t, j, hj, h1, h2⟩ := h
  refine .head (fun c => still_const _ fun _ _ _ _ _ h => by rw [hf] at h; cases h) (.unfold hf hl (fun _ h => nomatch h) (noOp_defn hH hf hN) ?_ (hr t h1) h2)
    (Nat.succ_le_succ hj) hk hS hm
  exact Expr.WScoped.of_not_hasFvar (unfoldDefinition_value_wf henv hf us).1

mutual
/-- **What a trace says of its term.** -/
theorem MT.reads (henv : EnvWF env) (hH : HeadEnv env) : ∀ {p : MPl} {k : Nat} {T : Expr} {V S : List XV}, MT env A p k T V S → k ≤ 1024 →
    XVOk d (.clo T V) → (∀ v ∈ S, XVOk d v) → Reads d env A p k (tm d T V S)
  | _, _, _, _, _, .app (F := F) (B := B) (V := V) (S := S) h, hk, hT, hS => by
    have ih := MT.reads henv hH h hk hT.app.1 (ok_cons hT.app.2 hS)
    rw [show tm d (.app F B) V S = tm d F V (.clo B V :: S) by simp [tm_eq, Expr.instantiateList, dens, den, Expr.mkAppN]]
    exact ih
  | _, _, _, _, _, .appShut (F := F) (B := B) (V := V) (S := S) hb h, hk, hT, hS => by
    have ih := MT.reads henv hH h hk hT.app.1 (ok_cons (.alone hT.app.2.scoped hb) hS)
    rw [show tm d (.app F B) V S = tm d F V (.clo B [] :: S) by
      simp [tm_eq, Expr.instantiateList, dens, den, Expr.mkAppN, Expr.instantiateList_eq_self hb]]
    exact ih
  | _, _, _, _, _, .appVar (F := F) (i := i) (v := v) (V := V) (S := S) hi h, hk, hT, hS => by
    have hv := hT.app.1.vals v (List.mem_of_getElem? hi)
    have ih := MT.reads henv hH h hk hT.app.1 (ok_cons hv hS)
    rw [show tm d (.app F (.bvar i)) V S = tm d F V (v :: S) by
      rw [tm_eq, tm_eq, Expr.instantiateList, inst_bvar (dens_get hi) (den_closed hv)]; rfl]
    exact ih
  | _, _, _, _, _, .bvar (i := i) (T := T) (V := V) (W := W) (S := S) hi h, hk, hT, hS => by
    have hv := hT.vals _ (List.mem_of_getElem? hi)
    have ih := MT.reads henv hH h hk hv hS
    rw [show tm d (.bvar i) V S = tm d T W S by rw [tm_eq, inst_bvar (dens_get hi) (den_closed hv)]; rfl]
    exact ih
  | _, _, _, _, _, .lam (t := t) (b := b) (v := v) (V := V) (S := S) h, hk, hT, hS => by
    have hv := hS v (by simp)
    have hb : XVOk d (.clo b (v :: V)) := by
      cases hT with
      | clo h1 h2 h3 =>
        simp only [Expr.WScoped] at h1
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h2
        exact .clo h1.2 h2.2 (ok_cons hv h3)
    have ih := MT.reads henv hH h hk hb (fun w hw => hS w (by simp [hw]))
    exact ih.back fun c t => HUp.red_of (s := ⟨.lam _ b, dens d V, den d v :: dens d S⟩) (s' := ⟨b, den d v :: dens d V, dens d S⟩) HUp.lam (vals_dens hT.vals)
      (vals_dens hb.vals)
  | _, _, _, _, _, .take (T := T) (n := n) (V := V) (S := S) hb hn h, hk, hT, hS => by
    have ih := MT.reads henv hH h hk (.clo hT.scoped (by rw [List.length_take, Nat.min_eq_left hn]; exact hb) fun v hv => hT.vals v (List.mem_of_mem_take hv)) hS
    rw [show tm d T V S = tm d T (V.take n) S by rw [tm_eq, tm_eq, inst_dens_take hb]]
    exact ih
  | _, _, _, _, _, .shut (T := T) (V := V) (S := S) h1 h2 h3, _, hT, hS => by
    refine .shut (stands_still (tabOp hH) h3 hT.scoped) (wscoped_mkAppN.mpr ⟨den_shut h1 hT, fun x (hx : x ∈ dens d S) => ?_⟩)
    rw [dens_eq] at hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact den_shut (h2 v hv) (hS v hv)
  | _, _, _, _, _, .projVar (i := i) (j := j) (sn := sn) (F := F) (V := V) (W := W) (S := S) hi hb h, hk, hT, hS => by
    have hv := hT.vals _ (List.mem_of_getElem? hi)
    have ih := MT.reads henv hH h hk (.alone (by simp only [Expr.WScoped]; exact hv.scoped) hb) hS
    rw [show tm d (.proj sn i (.bvar j)) V S = tm d (.proj sn i F) [] S by
      rw [tm_eq, Expr.instantiateList, inst_bvar (dens_get hi) (den_closed hv), den_alone hb, tm_shut (show (Expr.proj sn i F).looseBVarsBounded 0 = true from hb)]]
    exact ih
  | p, _, _, _, _, .field (i := i) (sn := sn) (F := F) (R := R) (V := V) (S := S) hb hw _ hR h, hk, hT, hS => by
    have hF := hT.scoped
    have hk' := keptW_ok hw hF
    have hwR : R.WScoped d := whnfCore_WScoped henv hk' hF
    have ih := MT.reads henv hH h hk (.alone hwR hR) hS
    rw [tm_shut hR] at ih
    rw [tm_shut (show (Expr.proj sn i F).looseBVarsBounded 0 = true from hb)]
    have hN : NN d env A (Expr.mkAppN R (dens d S)) → NN d env A (Expr.mkAppN (.proj sn i F) (dens d S)) := fun ⟨t, g1, g2⟩ => ⟨t, g1.head hF hwR hk', g2⟩
    cases p with
    | loop => exact field_loop henv (tabOp hH) hF hk' ih.1 ih.2
    | new => exact hN ih
    | field => exact ⟨hN ih.1, field_loop henv (tabOp hH) hF hk' ih.1 ih.2⟩
  | _, _, _, _, _, .proof (H := H) (V := V) (S := S) _ hb hst hne ⟨pw, hp, hpp⟩, _, hT, _ => by
    have hr := stands_still (V := V) (tabOp hH) hst hT.scoped false
    rw [tm_shut hb] at hr ⊢
    exact ⟨_, hr, .proof (isApp_mkAppN (dens_ne hne)) ((proofPW_mkAppN _).trans hp) hpp⟩
  | _, _, _, _, _, .stuck (i := i) (sn := sn) (F := F) hb hw hm hne h, hk, hT, hS => by
    have hq := MTs.reads henv hH h hS
    have hw' := keptW_ok hw hT.scoped
    rw [tm_shut (show (Expr.proj sn i F).looseBVarsBounded 0 = true from hb)]
    exact .head (still_both (tabOp hH) _ hT.scoped (fun _ _ h => nomatch h) (proj_head sn i F) hw' (fun h => absurd rfl (h sn i F)))
      (.stuck hT.scoped (proj_head sn i F) (fun _ _ h => nomatch h) (proj_ne_app sn i F) hw' hq) (Nat.zero_le _) hk hne hm
  | _, _, _, _, _, .fvar (i := i) (t := t) hm hne h, hk, hT, hS => by
    have hq := MTs.reads henv hH h hS
    rw [tm_shut rfl]
    exact .head (still_both (tabOp hH) _ hT.scoped (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (whnfCore_fvar i t) (fun _ => whnfCore_fvar i t))
      (.stuck hT.scoped (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (whnfCore_fvar i t) hq) (Nat.zero_le _) hk hne hm
  | _, _, _, _, _, .inert (K := K) (us := us) hf hnd hnr hN hm hne h, hk, _, hS => by
    have hq := MTs.reads henv hH h hS
    have hnd' : ∀ cv v h, env.find? K ≠ some (.defnInfo cv v h) := fun cv v h e => hnd cv v h (by rw [hf] at e; exact Option.some.inj e)
    rw [tm_shut rfl]
    refine .head (fun c => still_const _ fun cv mI rP isK rules e => hnr cv mI rP isK rules (by rw [hf] at e; exact Option.some.inj e)) (j := 0) ?_ (Nat.zero_le _) hk hne hm
    by_cases hK : K = natSuccName
    · subst hK; exact .succ hnd' hq
    · exact .inert hnd' ⟨hK, hN.1, hN.2⟩ hq
  | _, _, _, _, _, .regular (K := K) (us := us) hf hl hN hm hne h, hk, _, hS => by
    have hq := MTs.reads henv hH h hS
    rw [tm_shut rfl]
    exact .head (fun c => still_const _ fun _ _ _ _ _ e => by rw [hf] at e; cases e) (.regular hf hl (noOp_defn hH hf hN) hq) (Nat.zero_le _) hk hne hm
  | _, _, _, _, _, .value (K := K) (us := us) (cv := cv) (v := v) hf hl hN hm hne hb h, hk, _, hS => by
    have hs : (v.instantiateLevelParams cv.levelParams us).WScoped d := Expr.WScoped.of_not_hasFvar (unfoldDefinition_value_wf henv hf us).1
    have ih := MT.reads henv hH h (by omega) (.alone hs hb) hS
    rw [tm_shut hb] at ih
    rw [tm_shut rfl]
    exact .unfold henv hH hf hl hN hm hne hk ih fun _ h => h
  | _, _, _, _, _, .projFn (i := i) (sn := sn) (us := us) (cv := cv) (ts := ts) (F := F) (W := W) (S₁ := S₁) (S₂ := S₂) hf hl hN hm hts hb hne h, hk, _, hS => by
    have hF : XVOk d (.clo F W) := hS _ (by simp)
    have hFs : (Expr.proj sn i F).WScoped d := by simp only [Expr.WScoped]; exact hF.scoped
    have ih := MT.reads henv hH h (by omega) (.alone hFs hb) (fun v hv => hS v (by simp [hv]))
    rw [tm_shut (show (Expr.proj sn i F).looseBVarsBounded 0 = true from hb)] at ih
    rw [tm_shut rfl]
    refine .unfold henv hH hf hl hN hm (by simp) hk ih fun t hr f hf' => ?_
    have hs := Expr.WScoped.of_not_hasFvar (d := d) (unfoldDefinition_value_wf henv hf us).1
    have hr' := hr f hf'
    rw [fill_mkAppN, fill_scoped hFs] at hr'
    rw [fill_mkAppN, fill_scoped hs, lamsE_levels, show dens d (S₁ ++ .clo F W :: S₂) = dens d S₁ ++ F :: dens d S₂ by
      simp only [dens_eq, List.map_append, List.map_cons, den_alone hb], List.map_append, List.map_cons, fill_scoped hF.scoped]
    exact (up_projFn (by simp [hts, dens_length]) _).mp hr'
/-- **What a trace says of the arguments.** -/
theorem MTs.reads (henv : EnvWF env) (hH : HeadEnv env) : ∀ {S : List XV}, MTs env A S → (∀ v ∈ S, XVOk d v) → MQs .verified false env d A (dens d S)
  | _, .nil, _ => .nil
  | _, .hole hj h, hS => .cons (.asked hj) (MTs.reads henv hH h fun v hv => hS v (by simp [hv]))
  | _, .shut hv h, hS => .cons (.closed (den_shut hv (hS _ (by simp)))) (MTs.reads henv hH h fun v hv => hS v (by simp [hv]))
  | _, .proof (F := F) (B := B) (V := V) hh ⟨pw, hp, hpp⟩ h, hS => by
    have hv := hS _ (List.mem_cons_self ..)
    refine .cons ?_ (MTs.reads henv hH h fun v hv => hS v (by simp [hv]))
    rw [den, Expr.instantiateList]
    exact .proof ⟨_, _, rfl⟩ ((headOf_rec hh hv.vals).trans hp) hpp
  | _, .place (F := F) (B := B) (V := V) hh ⟨pw, hp, _⟩ hk hm h, hS => by
    have hv := hS _ (List.mem_cons_self ..)
    refine .cons ?_ (MTs.reads henv hH h fun v hv => hS v (by simp [hv]))
    obtain ⟨t, j, hj, h1, h2⟩ := MT.reads henv hH hm hk hv (by simp)
    refine .new (pw := pw) ?_ ?_ h1 (lt_loopFuel (Nat.le_trans hj hk)) h2
    · rw [den, Expr.instantiateList]; exact ⟨_, _, rfl⟩
    · rw [den, Expr.instantiateList]; exact (headOf_rec hh hv.vals).trans hp
end

end Reads

/-! ## The kept row -/

theorem maskRow_red {env : Env} (henv : EnvWF env) (hH : HeadEnv env) {W : Expr} {m : Nat} {r : List Nat} (h : MaskRow env W m r) (hw : W.WScoped d) :
    ∃ t, Red .verified false env d false (Expr.mkAppN W (holes d m)) t ∧ MQ .verified false env d (· ∈ r) t := by
  obtain ⟨hb, -, -, k, hk, h⟩ := h
  have := MT.reads (d := d) henv hH h hk (.alone hw hb) (fun v hv => by obtain ⟨j, -, rfl⟩ := List.mem_map.mp hv; exact .hole j)
  rw [tm_shut hb, dens_eq, List.map_map] at this
  exact this

end ConLecheX86.Link.Head
