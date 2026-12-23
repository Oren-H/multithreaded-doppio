import ConLecheX86.M4b.StructParts
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Tbl.Spb
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Tbl

variable (I : IndCtx RState)

/-! ## Small runs -/

omit I in
theorem ok_inj {α : Type} {a b : α} {s t : RState} (h : (Except.ok (a, s) : Except Exit (α × RState)) = .ok (b, t)) :
    a = b ∧ s = t := by
  cases h; exact ⟨rfl, rfl⟩

omit I in
theorem pure_run {α : Type} {a b : α} {s t : RState} (h : (pure a : AM RState α) s = .ok (b, t)) :
    a = b ∧ s = t :=
  ok_inj h

/-- The strip callee's model (`stripPisBodyIC`): its run is a run of `stripPis`. -/
theorem strip_inv {n : Nat} {e : Handle} {v : Option Handle} {σ σ' : RState}
    (h : (do let r ← @stripPis RState I n e; pure (r.map (·.2)) : AM RState (Option Handle)) σ = .ok (v, σ')) :
    ∃ r, @stripPis RState I n e σ = .ok (r, σ') ∧ v = r.map (·.2) := by
  rcases hs : @stripPis RState I n e σ with x | ⟨r, s⟩
  · rw [RM.bind_err hs] at h; cases h
  · rw [RM.bind_ok hs] at h
    obtain ⟨h1, h2⟩ := pure_run h
    exact ⟨r, by rw [h2], h1.symm⟩

theorem tagOf_pi {s : RState} {h t b : Handle} (hv : (@IndCtx.store RState I s).viewE? h = some (.forallE t b)) :
    @tagOf RState I h s = .ok (.forallE, s) := by
  simp only [tagOf, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    Except.bind, Except.pure]
  rw [hv]; rfl

theorem tagOf_notpi {s : RState} {h : Handle} {v : NodeE} (hv : (@IndCtx.store RState I s).viewE? h = some v)
    (hnp : ∀ t b, v ≠ .forallE t b) : ∃ tg, @tagOf RState I h s = .ok (tg, s) ∧ (tg == ETag.forallE) = false := by
  simp only [tagOf, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    Except.bind, Except.pure]
  rw [hv]
  cases v with
  | forallE t b => exact absurd rfl (hnp t b)
  | _ => exact ⟨_, rfl, rfl⟩

theorem view_ok {s : RState} {h : Handle} {v : NodeE} (hv : (@IndCtx.store RState I s).viewE? h = some v) :
    @view RState I h s = .ok (v, s) := by
  simp only [view, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    Except.bind, Except.pure]
  rw [hv]; rfl

theorem ps_go_step {o nP n k : Nat} {b : Handle} {l : List Handle} {σ σ1 σ' : RState}
    (hb : @internEF2 RState I (.bvar (o + nP - 1 - k)) σ = .ok (b, σ1))
    (hr : @structPsAt.goF2 RState I o nP n (k + 1) σ1 = .ok (l, σ')) :
    @structPsAt.goF2 RState I o nP (n + 1) k σ = .ok (b :: l, σ') := by
  show (do
      let b ← @internEF2 RState I (.bvar (o + nP - 1 - k))
      let rest ← @structPsAt.goF2 RState I o nP n (k + 1)
      pure (b :: rest) : AM RState (List Handle)) σ = _
  rw [RM.bind_ok hb, RM.bind_ok hr]; rfl

/-- One field of a Pi telescope: the domain substituted, the projection pushed, the rest of the walk. -/
theorem go_step_pi {T : Handle} {vs : List Handle} {k i : Nat} {h fdom body b b0 a : Handle}
    {r : Option (List Handle)} {σ σ1 σ2 σ3 σ' : RState}
    (hv : (@IndCtx.store RState I σ).viewE? h = some (.forallE fdom body))
    (hil : @instantiateLiftFastF2 RState I coreWalkFuel fdom vs.toArray 0 σ = .ok (b, σ1))
    (hb0 : @internEF2 RState I (.bvar 0) σ1 = .ok (b0, σ2))
    (hpj : @internEF2 RState I (.proj T i b0) σ2 = .ok (a, σ3))
    (hgo : @structProjBodiesGoF2 RState I T (vs ++ [a]).toArray k (i + 1) body σ3 = .ok (r, σ')) :
    @structProjBodiesGoF2 RState I T vs.toArray (k + 1) i h σ = .ok (r.map (b :: ·), σ') := by
  have hpa : @structProjArgPF2 RState I T i σ1 = .ok (a, σ3) := by
    show (do let b ← @internEF2 RState I (.bvar 0); @internEF2 RState I (.proj T i b) : AM RState Handle) σ1 = _
    rw [RM.bind_ok hb0, hpj]
  rw [structProjBodiesGoF2, RM.bind_ok (tagOf_pi I hv)]
  show (do
      match ← @view RState I h with
      | .forallE fdom body => do
        let b ← instantiateLiftFastF2 coreWalkFuel fdom vs.toArray 0
        let a ← structProjArgPF2 T i
        match ← structProjBodiesGoF2 T (vs.toArray.push a) k (i + 1) body with
        | some r => pure (some (b :: r))
        | none => pure none
      | _ => pure none : AM RState (Option (List Handle))) σ = _
  rw [RM.bind_ok (view_ok I hv)]
  dsimp only
  rw [RM.bind_ok hil, RM.bind_ok hpa, List.push_toArray, RM.bind_ok hgo]
  cases r <;> rfl

/-- Not a Pi: none, the state as it was. -/
theorem go_step_notpi {T : Handle} {vs : Array Handle} {k i : Nat} {h : Handle} {v : NodeE} {σ : RState}
    (hv : (@IndCtx.store RState I σ).viewE? h = some v) (hnp : ∀ t b, v ≠ .forallE t b) :
    @structProjBodiesGoF2 RState I T vs (k + 1) i h σ = .ok (none, σ) := by
  obtain ⟨tg, htg, hne⟩ := tagOf_notpi I hv hnp
  rw [structProjBodiesGoF2, RM.bind_ok htg]
  simp only [hne]
  rfl

theorem go_zero {T : Handle} {vs : Array Handle} {i : Nat} {h : Handle} {σ : RState} :
    @structProjBodiesGoF2 RState I T vs 0 i h σ = .ok (some [], σ) := rfl

/-! ## The invariants -/

def DoneF (T : Handle) (nP nF : Nat) (cty : Handle) (σA : RState) (i : Nat) (σi : RState) (vs bs : List Handle)
    (h : Handle) : Prop :=
  ∀ r σ', @structProjBodiesGoF2 RState I T vs.toArray (nF - i) i h σi = .ok (r, σ') →
    @structProjBodiesF2 RState I T nP nF cty σA = .ok (r.map (fun l => (bs ++ l).toArray), σ')

def DonePs (T : Handle) (nP nF : Nat) (cty : Handle) (σA : RState) (h0 : Handle) (k : Nat) (σk : RState)
    (ps : List Handle) : Prop :=
  ∀ l σ', @structPsAt.goF2 RState I 1 nP (nP - k) k σk = .ok (l, σ') →
    DoneF I T nP nF cty σA 0 σ' (ps ++ l) [] h0

/-- The strip found nothing: none. -/
theorem strip_none {T : Handle} {nP nF : Nat} {cty : Handle} {σA σ1 : RState}
    (hs : @stripPis RState I nP cty σA = .ok (none, σ1)) :
    @structProjBodiesF2 RState I T nP nF cty σA = .ok (none, σ1) := by
  unfold structProjBodiesF2
  rw [RM.bind_ok hs]
  rfl

theorem DonePs.start {T : Handle} {nP nF : Nat} {cty : Handle} {σA σ1 : RState} {p : List Handle × Handle}
    (hs : @stripPis RState I nP cty σA = .ok (some p, σ1)) :
    DonePs I T nP nF cty σA p.2 0 σ1 [] := by
  intro l σ' hgo r σ'' hf
  rw [Nat.sub_zero] at hgo
  rw [List.nil_append] at hf
  rw [Nat.sub_zero] at hf
  unfold structProjBodiesF2
  rw [RM.bind_ok hs]
  show (do
      let ps ← @structProjPsF2 RState I nP
      match ← @structProjBodiesGoF2 RState I T ps.toArray nF 0 p.2 with
      | some l => pure (some l.toArray)
      | none => pure none : AM RState (Option (Array Handle))) σ1 = _
  have hps : @structProjPsF2 RState I nP σ1 = .ok (l, σ') := hgo
  rw [RM.bind_ok hps, RM.bind_ok hf]
  cases r <;> rfl

/-- One parameter: `bvar (nP - k)` made and appended. -/
theorem DonePs.step {T : Handle} {nP nF : Nat} {cty : Handle} {σA : RState} {h0 : Handle} {k : Nat} {σk σ1 : RState}
    {ps : List Handle} {b : Handle} (hk : k < nP) (hd : DonePs I T nP nF cty σA h0 k σk ps)
    (hb : @internEF2 RState I (.bvar (nP - k)) σk = .ok (b, σ1)) :
    DonePs I T nP nF cty σA h0 (k + 1) σ1 (ps ++ [b]) := by
  intro l σ' hgo
  have hb' : @internEF2 RState I (.bvar (1 + nP - 1 - k)) σk = .ok (b, σ1) := by
    rw [show 1 + nP - 1 - k = nP - k by omega]; exact hb
  have h1 := ps_go_step I hb' hgo
  rw [show nP - (k + 1) + 1 = nP - k by omega] at h1
  have := hd _ _ h1
  rwa [List.append_assoc, List.singleton_append]

theorem DonePs.last {T : Handle} {nP nF : Nat} {cty : Handle} {σA : RState} {h0 : Handle} {σk : RState}
    {ps : List Handle} (hd : DonePs I T nP nF cty σA h0 nP σk ps) : DoneF I T nP nF cty σA 0 σk ps [] h0 := by
  have := hd [] σk (by rw [Nat.sub_self]; rfl)
  rwa [List.append_nil] at this

/-- One field: its body made, its projection pushed. -/
theorem DoneF.step {T : Handle} {nP nF : Nat} {cty : Handle} {σA : RState} {i : Nat} {σ σ1 σ2 σ3 : RState}
    {vs bs : List Handle} {h fdom body b b0 a : Handle} (hi : i < nF) (hd : DoneF I T nP nF cty σA i σ vs bs h)
    (hv : (@IndCtx.store RState I σ).viewE? h = some (.forallE fdom body))
    (hil : @instantiateLiftFastF2 RState I coreWalkFuel fdom vs.toArray 0 σ = .ok (b, σ1))
    (hb0 : @internEF2 RState I (.bvar 0) σ1 = .ok (b0, σ2))
    (hpj : @internEF2 RState I (.proj T i b0) σ2 = .ok (a, σ3)) :
    DoneF I T nP nF cty σA (i + 1) σ3 (vs ++ [a]) (bs ++ [b]) body := by
  intro r σ' hgo
  have h1 := go_step_pi I hv hil hb0 hpj hgo
  rw [show nF - (i + 1) + 1 = nF - i by omega] at h1
  rw [hd _ _ h1]
  cases r with
  | none => rfl
  | some l => simp

/-- A field that is no Pi: none. -/
theorem DoneF.notpi {T : Handle} {nP nF : Nat} {cty : Handle} {σA : RState} {i : Nat} {σ : RState}
    {vs bs : List Handle} {h : Handle} {v : NodeE} (hi : i < nF) (hd : DoneF I T nP nF cty σA i σ vs bs h)
    (hv : (@IndCtx.store RState I σ).viewE? h = some v) (hnp : ∀ t b, v ≠ .forallE t b) :
    @structProjBodiesF2 RState I T nP nF cty σA = .ok (none, σ) := by
  have h1 := go_step_notpi I (T := T) (vs := vs.toArray) (k := nF - i - 1) (i := i) hv hnp
  rw [show nF - i - 1 + 1 = nF - i by omega] at h1
  exact hd _ _ h1

/-- All fields walked: the bodies. -/
theorem DoneF.last {T : Handle} {nP nF : Nat} {cty : Handle} {σA : RState} {σ : RState}
    {vs bs : List Handle} {h : Handle} (hd : DoneF I T nP nF cty σA nF σ vs bs h) :
    @structProjBodiesF2 RState I T nP nF cty σA = .ok (some bs.toArray, σ) := by
  have := hd (some []) σ (by rw [Nat.sub_self]; exact go_zero I)
  simpa using this

end ConLecheX86.F2.Prove.F11.Tbl.Spb
