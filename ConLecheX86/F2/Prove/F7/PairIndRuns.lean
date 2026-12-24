import ConLecheX86.Hand.Prove.F7.DefeqLazyCuts
import ConLecheX86.F2.Prove.F7.StructUnitCert

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.F7

namespace ConLecheX86.F2.Prove.F7.DefeqLazy

def IndApp (fe : EnvV) (σ : RState) (a : Handle) : Prop :=
  ∃ f x h n us cv caps, σ.store.viewE? a = some (.app f x) ∧ Red.appFnS σ.store a = some h ∧ σ.store.viewE? h = some (.const n us) ∧
    fe.base.findH σ.store n = some (.indInfo cv caps)

def PairInd (fe : EnvV) (σ : RState) (a b : Handle) : Prop := IndApp fe σ a ∧ IndApp fe σ b

theorem headView_run {σ : RState} {a h : Handle} {v : NodeE} (hf : Red.appFnS σ.store a = some h) (hv : σ.store.viewE? h = some v) :
    headViewH a σ = .ok (v, σ) := by
  have h1 : Red.appFn a σ = .ok (h, σ) := ConLecheX86.Link.Red.appFn_ok.mpr ⟨hf, rfl⟩
  have h2 : viewE h σ = .ok (v, σ) := ConLecheX86.Link.viewE_ok.mpr ⟨hv, rfl⟩
  show (Red.appFn a >>= fun x => viewE x) σ = _
  rw [RM.bind_ok h1, h2]

theorem indApp_run {fe : EnvV} {σ : RState} {a h : Handle} {va vh : NodeE} (ha : σ.store.viewE? a = some va) (hf : Red.appFnS σ.store a = some h)
    (hv : σ.store.viewE? h = some vh) : ∃ t, indAppH fe a σ = .ok (t, σ) ∧ (t = true ↔ IndApp fe σ a) := by
  have h1 : viewE a σ = .ok (va, σ) := ConLecheX86.Link.viewE_ok.mpr ⟨ha, rfl⟩
  have no : (∀ f x n us cv caps, va = .app f x → vh = .const n us → fe.base.findH σ.store n = some (.indInfo cv caps) → False) → ¬ IndApp fe σ a := by
    rintro H ⟨f, x, h', n, us, cv, caps, g1, g2, g3, g4⟩
    rw [ha] at g1; rw [hf] at g2
    cases g1; cases g2
    rw [hv] at g3; cases g3
    exact H _ _ _ _ _ _ rfl rfl g4
  unfold indAppH
  rw [RM.bind_ok h1]
  cases va with
  | app f x =>
    dsimp only
    rw [RM.bind_ok (headView_run hf hv)]
    cases vh with
    | const n us =>
      dsimp only
      have nr : (∀ cv caps, fe.base.findH σ.store n ≠ some (.indInfo cv caps)) → (false = true ↔ IndApp fe σ a) := fun hr =>
        ⟨fun e => absurd e (by decide), fun g => absurd g (no fun _ _ _ _ cv caps _ e e' => by cases e; exact hr cv caps e')⟩
      show ∃ t, (match fe.base.findH σ.store n with
          | some (.indInfo _ _) => (pure true : RM Bool)
          | _ => pure false) σ = .ok (t, σ) ∧ _
      cases hr : fe.base.findH σ.store n with
      | none => exact ⟨false, rfl, nr fun _ _ e => by rw [hr] at e; cases e⟩
      | some c =>
        cases c with
        | indInfo cv caps => exact ⟨true, rfl, fun _ => ⟨f, x, h, n, us, cv, caps, ha, hf, hv, hr⟩, fun _ => rfl⟩
        | _ => exact ⟨false, rfl, nr fun _ _ e => by rw [hr] at e; cases e⟩
    | _ => exact ⟨false, rfl, fun e => absurd e (by decide), fun g => absurd g (no fun _ _ _ _ _ _ _ e _ => nomatch e)⟩
  | _ => exact ⟨false, rfl, fun e => absurd e (by decide), fun g => absurd g (no fun _ _ _ _ _ _ e _ _ => nomatch e)⟩

theorem head_live {st : Store} (hwf : st.WF) {a : Handle} (hl : (st.viewE? a).isSome = true) :
    ∃ va h vh, st.viewE? a = some va ∧ Red.appFnS st a = some h ∧ st.viewE? h = some vh := by
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨h, vh, h1, h2⟩ := ConLecheX86.F2.Prove.F7.StructUnitCert.appFnS_live hwf a hl
  exact ⟨va, h, vh, hva, h1, h2⟩

theorem pairInd_yes {fe : EnvV} {σ : RState} {a b : Handle} (h : PairInd fe σ a b) : pairIndH fe a b σ = .ok (true, σ) := by
  obtain ⟨ha, hb⟩ := h
  have one : ∀ {c : Handle}, IndApp fe σ c → indAppH fe c σ = .ok (true, σ) := fun {c} hc => by
    obtain ⟨f, x, h, n, us, cv, caps, g1, g2, g3, g4⟩ := hc
    obtain ⟨t, h1, h2⟩ := indApp_run (fe := fe) g1 g2 g3
    rw [h1, h2.mpr ⟨f, x, h, n, us, cv, caps, g1, g2, g3, g4⟩]
  unfold pairIndH
  rw [RM.bind_ok (one ha)]
  exact one hb

theorem pairInd_no {fe : EnvV} {σ : RState} {a b : Handle} (hwf : σ.store.WF) (hla : (σ.store.viewE? a).isSome = true) (hlb : (σ.store.viewE? b).isSome = true)
    (h : ¬ PairInd fe σ a b) : pairIndH fe a b σ = .ok (false, σ) := by
  obtain ⟨va, ga, wa, a1, a2, a3⟩ := head_live hwf hla
  obtain ⟨vb, gb, wb, b1, b2, b3⟩ := head_live hwf hlb
  obtain ⟨t, h1, h2⟩ := indApp_run (fe := fe) a1 a2 a3
  obtain ⟨u, h3, h4⟩ := indApp_run (fe := fe) b1 b2 b3
  unfold pairIndH
  rw [RM.bind_ok h1]
  cases t with
  | false => rfl
  | true =>
    cases u with
    | false => exact h3
    | true => exact absurd ⟨h2.mp rfl, h4.mp rfl⟩ h

end ConLecheX86.F2.Prove.F7.DefeqLazy
