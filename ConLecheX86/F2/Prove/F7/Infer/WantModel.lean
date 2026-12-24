import ConLecheX86.F2.Prove.F7.Infer.BindModel
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Model2.U5
import ConLecheX86.F2.Models.LamWanted
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Models.DomMatch
import ConLecheX86.Hand.Prove.F7.Infer.MissHit

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche.Cached (peelFuel)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.Bind
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

/-- **The build at a match**: where `domMatchCall` answers `true` against `t` under a range that is not empty, the build
answers `t` and changes nothing. -/
theorem instListRevHF2_call {σ σ' : RState} (hwf : σ.store.WF2) {e t r : Handle} {vs : List Handle} (hvs : vs ≠ [])
    (hm : domMatchCall σ.store e vs.toArray t = true) (h : instListRevHF2 e vs.toArray 0 σ = .ok (r, σ')) :
    r = t ∧ σ' = σ := by
  unfold instListRevHF2 Red.instRevF2 at h
  obtain ⟨st', hg, rfl⟩ := ConLecheX86.Link.SharedL.runW_ok.mp h
  unfold instRevWF2 at hg
  have hsz : vs.toArray.size ≠ 0 := by simpa using hvs
  have hm' : domMatchRange σ.store e vs.toArray 0 vs.toArray.size 0 t = true := by
    unfold domMatchCall at hm
    rw [if_neg hsz] at hm
    unfold domMatchRange
    simp only [Nat.min_self, Nat.sub_zero, if_neg hsz]
    rw [if_pos (by decide)]
    split
    · rename_i hc
      rw [domMatchGo, if_pos hc] at hm
      exact hm
    · exact hm
  obtain ⟨rfl, rfl⟩ := App.instRevRangeW_hit hwf hm' hg
  exact ⟨rfl, rfl⟩

/-! ## No wanted type: the arm as before -/

/-- An answer with the flag `false`. -/
def flagF (m : RM Handle) : RM (Handle × Bool) := m >>= fun v => pure (v, false)

theorem flagF_ok {m : RM Handle} {σ σ' : RState} {v : Handle × Bool} (h : flagF m σ = .ok (v, σ')) :
    m σ = .ok (v.1, σ') ∧ v.2 = false := by
  obtain ⟨a, σ₁, h1, h2⟩ := App.rm_bind_inv h
  obtain ⟨rfl, rfl⟩ := App.rm_pure_inv h2
  exact ⟨h1, rfl⟩

theorem flagF_of {m : RM Handle} {σ σ' : RState} {v : Handle} (h : m σ = .ok (v, σ')) :
    flagF m σ = .ok ((v, false), σ') := by
  unfold flagF; rw [bok h]; rfl

theorem flagF_bind {α : Type} (m : RM α) (f : α → RM Handle) : flagF (m >>= f) = m >>= fun a => flagF (f a) := by
  unfold flagF; rw [bind_assoc]

theorem flagF_fail (e : CheckError) : flagF (failE e) = failE e := rfl

/-- The flag beside what stands open. -/
theorem flagF_under (G : List Handle) (m : RM Handle) (σ : RState) : flagF (under G m) σ = under G (flagF m) σ := by
  unfold flagF under; simp only [bind_assoc, pure_bind]

theorem flagF_withOpen (d : Nat) (T : Handle) (body : Handle → RM Handle) (f : Bool) :
    flagF (withOpenF2 d T body f) = withOpenF2 d T (fun v => flagF (body v)) f := by
  funext σ
  show flagF (do if σ.store.ctx.length ≤ d ∨ σ.strict = false then (do let v ← openHF2 d T f; let r ← body v; setCtx σ.store.ctx; pure r) else throw .exhausted) σ =
    (do if σ.store.ctx.length ≤ d ∨ σ.strict = false then (do let v ← openHF2 d T f; let r ← flagF (body v); setCtx σ.store.ctx; pure r) else throw .exhausted : RM _) σ
  split
  · unfold flagF; simp only [bind_assoc, pure_bind]
  · rfl

theorem closeW_flag (d n : Nat) (fvs : Array Handle) (stk : List Handle) (bt : Handle) :
    lamCloseWHF2 d n fvs stk bt = flagF (do
      let cur ← closeHF2 d fvs.toList bt
      inferLamsOutSHF2 d fvs stk (n - 1) cur) := by
  rw [flagF_bind]; rfl

theorem leafW_zero (k : KnotH) (d : Nat) (t : Handle) (n : Nat) (fvs : Array Handle) (stk : List Handle) :
    inferLamsLeafWHF2 k d 0 t n fvs stk = flagF (inferLamsLeafSHF2 k d t n fvs stk) := by
  rw [lamsLeaf_unfold, flagF_bind]
  unfold inferLamsLeafWHF2
  congr 1; funext ob
  rw [flagF_bind]
  congr 1; funext bt
  unfold lamLeafTailWHF2
  rw [if_pos rfl, closeW_flag]

theorem lamsW_zero (k : KnotH) (d : Nat) : ∀ (f : Nat) (t : Handle) (n : Nat) (fvs : Array Handle)
    (stk : List Handle), inferLamsWHF2 k d 0 f t n fvs stk = flagF (inferLamsSHF2 k d f t n fvs stk)
  | 0, t, n, fvs, stk => leafW_zero k d t n fvs stk
  | f + 1, t, n, fvs, stk => by
    rw [lams_unfold, flagF_bind]
    show (viewE t >>= _) = _
    congr 1; funext v
    cases v <;> try exact leafW_zero k d t n fvs stk
    case lam ty body =>
      simp only
      rw [flagF_bind]
      congr 1; funext tyo
      rw [flagF_bind]
      congr 1; funext tty
      rw [flagF_bind]
      congr 1; funext wtty
      rw [flagF_bind]
      congr 1; funext w
      cases w
      all_goals try (exact (flagF_fail _).symm)
      case sort u =>
        simp only
        rw [flagF_withOpen]
        congr 1; funext fv
        exact lamsW_zero k d f body (n + 1) (fvs.push fv) (ty :: stk)

/-! ## Runs of the arm, step by step -/

section Runs

variable {k : KnotH} {d : Nat} {P : Handle}

/-- **At a lambda without a wanted type the arm is `inferBodySHF2`'s**, the flag `false`. -/
theorem lamW_zero {pk : Handle → RM (Option Handle)} {fe : EnvV} {e ty b : Handle} {σ : RState} (hv : σ.store.viewE? e = some (.lam ty b)) :
    inferLamWHF2 pk k d 0 e σ = flagF (inferBodySHF2 pk k fe d e) σ := by
  unfold inferLamWHF2 flagF
  rw [bok (viewE_run hv)]
  show _ = ((inferBodySHF2 pk k fe d e) >>= fun v => pure (v, false)) σ
  unfold inferBodySHF2
  rw [bind_assoc, bok (viewE_run hv)]
  simp only [bind_assoc]
  refine congrFun ?_ σ
  congr 1; funext tty
  congr 1; funext wtty
  congr 1; funext w
  cases w
  all_goals try rfl
  case sort u =>
    show withOpenF2 d ty (fun fv => nestLenH pk false peelFuel b 1 >>= fun m => inferLamsWHF2 k d 0 m b 1 #[fv] [ty]) =
      flagF (withOpenF2 d ty fun fv => nestLenH pk false peelFuel b 1 >>= fun m => inferLamsSHF2 k d m b 1 #[fv] [ty])
    rw [flagF_withOpen]
    congr 1; funext fv
    rw [flagF_bind]
    congr 1; funext m
    exact lamsW_zero k d m b 1 #[fv] [ty]

/-- The arm's opening. -/
theorem openW_run {pk : Handle → RM (Option Handle)} {e ty b tty w u fv : Handle} {σ σ1 σ2 σ3 : RState}
    (hv : σ.store.viewE? e = some (.lam ty b)) (h1 : k.infer d ty σ = .ok (tty, σ1))
    (h2 : k.whnf d tty σ1 = .ok (w, σ2)) (h3 : σ2.store.viewE? w = some (.sort u))
    (hs : σ2.strict = false) (hw : σ2.store.WF2) (hT : (σ2.store.viewE? ty).isSome)
    (h4 : openC opF2 d ty true σ2 = .ok (fv, σ3)) :
    inferLamWHF2 pk k d P e σ =
      under σ2.store.ctx (nestLenH pk false peelFuel b 1 >>= fun m => inferLamsWHF2 k d P m b 1 [fv].toArray [ty]) (putCtx σ3 (ctxAt d fv σ2.store.ctx)) := by
  unfold inferLamWHF2
  simp only [bok (viewE_run hv), bok h1, bok h2, bok (viewE_run h3)]
  exact withOpenF2_eq hs hw hT h4

/-- One binder of the telescope. -/
theorem lamsW_step {f n : Nat} {t ty b tyo tty w u fv : Handle} {fvs stk : List Handle}
    {σ σ1 σ2 σ3 σ4 : RState} (hv : σ.store.viewE? t = some (.lam ty b))
    (h1 : instListRevHF2 ty fvs.toArray 0 σ = .ok (tyo, σ1)) (h2 : k.infer (d + n) tyo σ1 = .ok (tty, σ2))
    (h3 : k.whnf (d + n) tty σ2 = .ok (w, σ3)) (h4 : σ3.store.viewE? w = some (.sort u))
    (hs : σ3.strict = false) (hw : σ3.store.WF2) (hT : (σ3.store.viewE? tyo).isSome)
    (h5 : openC opF2 (d + n) tyo false σ3 = .ok (fv, σ4)) :
    inferLamsWHF2 k d P (f + 1) t n fvs.toArray stk σ =
      under σ3.store.ctx (inferLamsWHF2 k d P f b (n + 1) (fvs ++ [fv]).toArray (ty :: stk)) (putCtx σ4 (ctxAt (d + n) fv σ3.store.ctx)) := by
  show (viewE t >>= _) σ = _
  simp only [bok (viewE_run hv), bok h1, bok h2, bok h3, bok (viewE_run h4), List.push_toArray]
  exact withOpenF2_eq hs hw hT h5

/-- Where the telescope stops. -/
theorem lamsW_leaf {n : Nat} {t : Handle} {fvs : Array Handle} {stk : List Handle} {σ : RState} :
    inferLamsWHF2 k d P 0 t n fvs stk σ = inferLamsLeafWHF2 k d P t n fvs stk σ := rfl

/-- The leaf up to the body's type. -/
theorem leafW_run {n : Nat} {t ob bt : Handle} {fvs : Array Handle} {stk : List Handle} {σ σ1 σ2 : RState}
    (h1 : instListRevHF2 t fvs 0 σ = .ok (ob, σ1)) (h2 : k.infer (d + n) ob σ1 = .ok (bt, σ2)) :
    inferLamsLeafWHF2 k d P t n fvs stk σ = lamLeafTailWHF2 k d P n fvs stk bt σ2 := by
  unfold inferLamsLeafWHF2
  simp only [bok h1, bok h2]

/-- The closing, up to the fold. -/
theorem closeW_run {n : Nat} {bt cur : Handle} {fvs : Array Handle} {stk : List Handle} {σ σ1 : RState}
    (h : closeHF2 d fvs.toList bt 0 σ = .ok (cur, σ1)) :
    lamCloseWHF2 d n fvs stk bt σ = flagF (inferLamsOutSHF2 d fvs stk (n - 1) cur) σ1 := by
  rw [closeW_flag, flagF_bind, bok h]

theorem tailW_none {n : Nat} {bt : Handle} {fvs : Array Handle} {stk : List Handle} {σ : RState} (h : P = 0) :
    lamLeafTailWHF2 k d P n fvs stk bt σ = lamCloseWHF2 d n fvs stk bt σ := by
  unfold lamLeafTailWHF2; rw [if_pos h]

theorem noLoose_run (a b : Handle) (σ : RState) :
    noLooseH a b σ = .ok ((σ.store.lbr a == 0 && σ.store.lbr b == 0), σ) := rfl

theorem tailW_open {n : Nat} {bt : Handle} {fvs : Array Handle} {stk : List Handle} {σ : RState} (h : P ≠ 0)
    (ho : σ.store.lbr P ≠ 0 ∨ σ.store.lbr bt ≠ 0) :
    lamLeafTailWHF2 k d P n fvs stk bt σ = lamCloseWHF2 d n fvs stk bt σ := by
  unfold lamLeafTailWHF2
  have hb : (σ.store.lbr P == 0 && σ.store.lbr bt == 0) = false := by
    rcases ho with ho | ho <;> simp [ho]
  rw [if_neg h, bok (noLoose_run P bt σ), hb]
  rfl

/-- The arm after the walk's first `j` steps, at the node `p`. -/
def walkRest (k : KnotH) (d : Nat) (P : Handle) (n : Nat) (fvs : Array Handle) (stk : List Handle) (bt : Handle)
    (p : Handle) (doms : List Handle) : RM (Handle × Bool) := do
  match ← lamWalkH p doms with
  | none => lamCloseWHF2 d n fvs stk bt
  | some p => lamWantHF2 k d P n fvs stk bt p

theorem tailW_walk {n : Nat} {bt : Handle} {fvs : Array Handle} {stk : List Handle} {σ : RState} (h : P ≠ 0)
    (h1 : σ.store.lbr P = 0) (h2 : σ.store.lbr bt = 0) :
    lamLeafTailWHF2 k d P n fvs stk bt σ = walkRest k d P n fvs stk bt P stk.reverse σ := by
  unfold lamLeafTailWHF2 walkRest
  have hb : (σ.store.lbr P == 0 && σ.store.lbr bt == 0) = true := by simp [h1, h2]
  rw [if_neg h, bok (noLoose_run P bt σ), hb]
  rfl

theorem walk_done {n : Nat} {bt p : Handle} {fvs : Array Handle} {stk : List Handle} {σ : RState} :
    walkRest k d P n fvs stk bt p [] σ = lamWantHF2 k d P n fvs stk bt p σ := rfl

theorem walk_step {n : Nat} {bt p t b : Handle} {fvs : Array Handle} {stk rest : List Handle} {σ : RState}
    (hv : σ.store.viewE? p = some (.forallE t b)) :
    walkRest k d P n fvs stk bt p (t :: rest) σ = walkRest k d P n fvs stk bt b rest σ := by
  unfold walkRest
  show ((viewE p >>= _) >>= _) σ = _
  rw [bind_assoc, bok (viewE_run hv)]
  simp only [↓reduceIte]

theorem walk_dom {n : Nat} {bt p t b ty : Handle} {fvs : Array Handle} {stk rest : List Handle} {σ : RState}
    (hv : σ.store.viewE? p = some (.forallE t b)) (hne : t ≠ ty) :
    walkRest k d P n fvs stk bt p (ty :: rest) σ = lamCloseWHF2 d n fvs stk bt σ := by
  unfold walkRest
  show ((viewE p >>= _) >>= _) σ = _
  rw [bind_assoc, bok (viewE_run hv)]
  simp only [if_neg hne]
  rfl

theorem walk_node {n : Nat} {bt p ty : Handle} {v : NodeE} {fvs : Array Handle} {stk rest : List Handle} {σ : RState}
    (hv : σ.store.viewE? p = some v) (hne : tagOf (.e v) ≠ 7) :
    walkRest k d P n fvs stk bt p (ty :: rest) σ = lamCloseWHF2 d n fvs stk bt σ := by
  unfold walkRest
  show ((viewE p >>= _) >>= _) σ = _
  rw [bind_assoc, bok (viewE_run hv)]
  cases v
  case forallE => exact absurd rfl hne
  all_goals rfl

theorem want_match {n : Nat} {bt p : Handle} {fvs : Array Handle} {stk : List Handle} {σ : RState}
    (hm : domMatchCall σ.store p fvs bt = true) :
    lamWantHF2 k d P n fvs stk bt p σ = .ok ((P, false), σ) := by
  unfold lamWantHF2
  rw [bok (show domMatchCallH p fvs bt σ = .ok (true, σ) by rw [← hm]; rfl)]
  rfl

/-- **After the build of the arrow's body** (the match answered `false`, or the function said 'not known'): the built
body is the body's type by handle, so the lambda's type is `P`. -/
theorem want_same {n : Nat} {bt p : Handle} {vs : List Handle} {stk : List Handle} {σ σ1 : RState}
    (hwf : σ.store.WF2) (hvs : vs ≠ []) (h1 : instListRevHF2 p vs.toArray 0 σ = .ok (bt, σ1)) :
    lamWantHF2 k d P n vs.toArray stk bt p σ = .ok ((P, false), σ1) := by
  cases hm : domMatchCall σ.store p vs.toArray bt with
  | true =>
    obtain ⟨-, rfl⟩ := instListRevHF2_call hwf hvs hm h1
    exact want_match hm
  | false =>
    unfold lamWantHF2
    rw [bok (show domMatchCallH p vs.toArray bt σ = .ok (false, σ) by rw [← hm]; rfl)]
    simp only [Bool.false_eq_true, ↓reduceIte, bok h1]
    rfl

/-- After the build, where the built body is another handle: the match did not answer `true`. -/
theorem want_built {n : Nat} {bt p p' : Handle} {vs : List Handle} {stk : List Handle} {σ σ1 : RState}
    (hwf : σ.store.WF2) (hvs : vs ≠ []) (h1 : instListRevHF2 p vs.toArray 0 σ = .ok (p', σ1)) (hne : bt ≠ p') :
    lamWantHF2 k d P n vs.toArray stk bt p σ =
      (k.defeq (d + n) bt p' >>= fun c => if c = true then pure (P, true) else lamCloseWHF2 d n vs.toArray stk bt) σ1 := by
  cases hm : domMatchCall σ.store p vs.toArray bt with
  | true => exact absurd (instListRevHF2_call hwf hvs hm h1).1.symm hne
  | false =>
    unfold lamWantHF2
    rw [bok (show domMatchCallH p vs.toArray bt σ = .ok (false, σ) by rw [← hm]; rfl)]
    simp only [Bool.false_eq_true, ↓reduceIte, bok h1, if_neg hne]

end Runs

end

end ConLecheX86.F2.Prove.F7.Infer.Body.Bind
