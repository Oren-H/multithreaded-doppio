import ConLecheX86.F2.Prove.F7.Infer.BindModel
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Model2.U5
import ConLecheX86.F2.Models.LetNest
import ConLecheX86.Prove.F7.Infer.LetIO
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche.Cached (peelFuel)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.LetNest
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body
open ConLecheX86.F2.Prove.F7.Infer.Body.Bind (bok viewE_run peelFuel_val)

/-! ## The chain -/

/-- `c` lets from `t`, following the body, reach `t'`. -/
def LWalk (st : Store) : Handle → Nat → Handle → Prop
  | t, 0, t' => t = t'
  | t, c + 1, t' => ∃ ty v b, st.viewE? t = some (.letE ty v b) ∧ LWalk st b c t'

/-- Where the model stops opening lets (count `nm`): a live node, and the fuel is out or the node is no let. -/
def LStop (st : Store) (nm : Nat) (t : Handle) : Prop :=
  LiveE st t ∧ (nm = peelFuel + 1 ∨ ∀ ty v b, st.viewE? t ≠ some (.letE ty v b))

/-- `c` more lets from `t`, then the stop. -/
def LPeelEnd (st : Store) (nm : Nat) (t : Handle) (c : Nat) : Prop := ∃ t', LWalk st t c t' ∧ LStop st nm t'

theorem LWalk.snoc {st : Store} {ty v b : Handle} :
    ∀ {c : Nat} {t t' : Handle}, LWalk st t c t' → st.viewE? t' = some (.letE ty v b) → LWalk st t (c + 1) b
  | 0, t, t', hw, hv => by
    have e : t = t' := hw
    subst e
    exact ⟨ty, v, b, hv, rfl⟩
  | c + 1, t, t', hw, hv => by
    obtain ⟨ty', v', b', hv', hw'⟩ := hw
    exact ⟨ty', v', b', hv', LWalk.snoc hw' hv⟩

theorem LWalk.ext {st st' : Store} (hx : st.Ext st') :
    ∀ {c : Nat} {t t' : Handle}, LWalk st t c t' → LWalk st' t c t'
  | 0, _, _, hw => hw
  | c + 1, _, _, hw => by
    obtain ⟨ty, v, b, hv, hw'⟩ := hw
    exact ⟨ty, v, b, hx.viewE? hv, LWalk.ext hx hw'⟩

theorem LStop.ext {st st' : Store} (hx : st.Ext st') {nm : Nat} {t : Handle} (h : LStop st nm t) : LStop st' nm t := by
  obtain ⟨hl, hs⟩ := h
  refine ⟨hl.ext hx, hs.imp id ?_⟩
  intro hs ty v b hv
  obtain ⟨w, hv0⟩ := Option.isSome_iff_exists.1 hl
  have := hx.viewE? hv0
  rw [this] at hv
  exact hs ty v b (by rw [hv0, hv])

theorem LPeelEnd.ext {st st' : Store} (hx : st.Ext st') {nm : Nat} {t : Handle} {c : Nat} (h : LPeelEnd st nm t c) :
    LPeelEnd st' nm t c := by
  obtain ⟨t', hw, hs⟩ := h
  exact ⟨t', hw.ext hx, hs.ext hx⟩

theorem LPeelEnd.succ {st : Store} {nm : Nat} {t : Handle} {c : Nat} (h : LPeelEnd st nm t (c + 1)) :
    ∃ ty v b, st.viewE? t = some (.letE ty v b) ∧ LPeelEnd st nm b c := by
  obtain ⟨t', ⟨ty, v, b, hv, hw⟩, hs⟩ := h
  exact ⟨ty, v, b, hv, t', hw, hs⟩

theorem LPeelEnd.zero {st : Store} {nm : Nat} {t : Handle} (h : LPeelEnd st nm t 0) : LStop st nm t := by
  obtain ⟨t', hw, hs⟩ := h
  have e : t = t' := hw
  subst e
  exact hs

/-! ## Runs -/

section Runs
variable {k : KnotH} {d : Nat}

/-- **The outermost let's checks**: what is left is the nest below, or the one body. -/
theorem let_run {ty v b tty w u tv : Handle} {vb : NodeE} {σ0 σ1 σ2 σ3 σ4 : RState}
    (h1 : k.infer d ty σ0 = .ok (tty, σ1)) (h2 : k.whnf d tty σ1 = .ok (w, σ2)) (h2v : σ2.store.viewE? w = some (.sort u))
    (h3 : k.infer d v σ2 = .ok (tv, σ3)) (h4 : k.defeq d tv ty σ3 = .ok (true, σ4)) (hvb : σ4.store.viewE? b = some vb) :
    inferLetHF2 k d ty v b σ0 =
      (if tagOf (.e vb) = 8 then inferLetsHF2 k d peelFuel b [v].toArray else inst1HF2 b v >>= fun ob => k.infer d ob) σ4 := by
  delta inferLetHF2
  rw [bok h1, bok (ConLecheX86.Prove.F7.Infer.Body.LetIO.ensureSort_run h2 h2v), bok h3, bok h4]
  simp only [↓reduceIte]
  rw [bok (viewE_run hvb)]
  generalize peelFuel = pf
  cases vb
  case letE => simp only [tagOf, ↓reduceIte]
  all_goals simp [tagOf]

/-- One let of the nest. -/
theorem lets_step {f : Nat} {t ty v b tyo tty w u vo tv : Handle} {vs : List Handle} {σ σ1 σ2 σ3 σ4 σ5 σ6 : RState}
    (hv : σ.store.viewE? t = some (.letE ty v b)) (h1 : instListRevHF2 ty vs.toArray 0 σ = .ok (tyo, σ1))
    (h2 : k.infer d tyo σ1 = .ok (tty, σ2)) (h3 : k.whnf d tty σ2 = .ok (w, σ3)) (h3v : σ3.store.viewE? w = some (.sort u))
    (h4 : instListRevHF2 v vs.toArray 0 σ3 = .ok (vo, σ4)) (h5 : k.infer d vo σ4 = .ok (tv, σ5))
    (h6 : k.defeq d tv tyo σ5 = .ok (true, σ6)) :
    inferLetsHF2 k d (f + 1) t vs.toArray σ = inferLetsHF2 k d f b (vs ++ [vo]).toArray σ6 := by
  show (viewE t >>= _) σ = _
  simp only [bok (viewE_run hv), bok h1, bok h2, bok (ConLecheX86.Prove.F7.Infer.Body.LetIO.ensureSort_run h3 h3v), bok h4, bok h5,
    bok h6, List.push_toArray, ↓reduceIte]

/-- Where the nest stops. -/
theorem lets_leaf {n : Nat} {t : Handle} {vs : Array Handle} {σ : RState} (hs : LStop σ.store n t) (hn1 : 1 ≤ n)
    (hnF : n ≤ peelFuel + 1) : inferLetsHF2 k d (peelFuel - (n - 1)) t vs σ = inferLetsLeafHF2 k d t vs σ := by
  obtain ⟨hl, hs⟩ := hs
  rcases hs with hs | hs
  · subst hs
    rw [show peelFuel - (peelFuel + 1 - 1) = 0 by omega]
    rfl
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
    cases h : peelFuel - (n - 1) with
    | zero => rfl
    | succ f =>
      show (viewE t >>= _) σ = _
      rw [bok (viewE_run hv)]
      cases v with
      | letE ty v b => exact absurd hv (hs ty v b)
      | _ => rfl

/-- The nest's end. -/
theorem leaf_run {t ob r : Handle} {vs : Array Handle} {σ σ1 σ2 : RState} (h1 : instListRevHF2 t vs 0 σ = .ok (ob, σ1))
    (h2 : k.infer d ob σ1 = .ok (r, σ2)) : inferLetsLeafHF2 k d t vs σ = .ok (r, σ2) := by
  show (instListRevHF2 t vs 0 >>= _) σ = _
  rw [bok h1]
  exact h2

end Runs

end ConLecheX86.F2.Prove.F7.Infer.Body.LetNest
