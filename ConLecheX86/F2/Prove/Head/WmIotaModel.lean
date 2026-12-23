import ConLecheX86.F2.Prove.F7.IotaRecBase
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Red
open ConLecheX86.F2.Prove.F7.IotaRec
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.WmIota

/-- What `wm_iota` answers. -/
inductive WmI where
  | no
  | ask
  | fire (b major : Handle) (nf : Nat)

/-- No certificate is needed, read off the environment's table alone. -/
def noCertNear (fe : EnvV) (isK : Bool) (induct : Handle) (n : Nat) : RM Bool := do
  if isK then pure true
  else if (fe.base.findH (← get).store induct).isSome then iotaNoCertH fe isK induct n
  else pure false

/-- **`wm_iota`'s model**: `iotaRecHF2` without the arguments. -/
noncomputable def wmIotaHF2 (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (c us : Handle) (cv : CValH) (mI : Nat) (isK : Bool)
    (rules : List RecRuleH) (m : Handle) : RM WmI := do
  if (Red.peelPisS (← get).store (mI + 1) cv.type).isSome = true then do
    match ← prepareMajorHF2 fe eager k d c isK rules m with
    | .ctor major cj _ cvj cnP _ induct =>
      match rules.find? (fun r' => r'.ctor == cj) with
      | some rl => do
        let margs ← appArgsArr major
        if margs.size = cnP + rl.nfields then do
          if ← noCertNear fe isK induct (recFireLevelCountH rl cvj.lps) then do
            let body ← ruleBodyAtH fe (ruleBodyComputeF2 fe) (c, cj, us)
            pure (.fire body major rl.nfields)
          else pure .ask
        else pure .no
      | none => pure .no
    | .stuck _ => pure .no
  else pure .no

section Runs

variable {fe : EnvV} {eager : Bool} {k : KnotH} {d : Nat} {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH} {m : Handle}
  {σ σ₁ σ₂ : RState}

/-! ## The runs, one for each way out -/

theorem wi_peel (hpeel : (Red.peelPisS σ.store (mI + 1) cv.type).isSome = false) :
    wmIotaHF2 fe eager k d c us cv mI isK rules m σ = .ok (.no, σ) := by
  unfold wmIotaHF2
  rw [RM.bind_ok get_run]
  simp only [hpeel, Bool.false_eq_true, ite_false]
  rfl

theorem wi_stuck {e : Handle} (hpeel : (Red.peelPisS σ.store (mI + 1) cv.type).isSome = true)
    (hpm : prepareMajorHF2 fe eager k d c isK rules m σ = .ok (.stuck e, σ₁)) :
    wmIotaHF2 fe eager k d c us cv mI isK rules m σ = .ok (.no, σ₁) := by
  unfold wmIotaHF2
  rw [RM.bind_ok get_run]
  simp only [hpeel, ite_true]
  rw [RM.bind_ok hpm]
  rfl

theorem wi_norule {major cj usj : Handle} {cvj : CValH} {cnP nF : Nat} {induct : Handle}
    (hpeel : (Red.peelPisS σ.store (mI + 1) cv.type).isSome = true)
    (hpm : prepareMajorHF2 fe eager k d c isK rules m σ = .ok (.ctor major cj usj cvj cnP nF induct, σ₁))
    (hf : rules.find? (fun r' => r'.ctor == cj) = none) :
    wmIotaHF2 fe eager k d c us cv mI isK rules m σ = .ok (.no, σ₁) := by
  unfold wmIotaHF2
  rw [RM.bind_ok get_run]
  simp only [hpeel, ite_true]
  rw [RM.bind_ok hpm]
  simp only [hf]
  rfl

theorem wi_km {major cj usj : Handle} {cvj : CValH} {cnP nF : Nat} {induct : Handle} {rl : RecRuleH} {L : List Handle}
    (hpeel : (Red.peelPisS σ.store (mI + 1) cv.type).isSome = true)
    (hpm : prepareMajorHF2 fe eager k d c isK rules m σ = .ok (.ctor major cj usj cvj cnP nF induct, σ₁))
    (hf : rules.find? (fun r' => r'.ctor == cj) = some rl)
    (ha : Red.appArgsAccS σ₁.store major [] = some L) (hsz : L.length ≠ cnP + rl.nfields) :
    wmIotaHF2 fe eager k d c us cv mI isK rules m σ = .ok (.no, σ₁) := by
  unfold wmIotaHF2
  rw [RM.bind_ok get_run]
  simp only [hpeel, ite_true]
  rw [RM.bind_ok hpm]
  simp only [hf]
  rw [RM.bind_ok (appArgsArr_run ha)]
  simp only [List.size_toArray, hsz, ite_false]
  rfl

theorem wi_ask {major cj usj : Handle} {cvj : CValH} {cnP nF : Nat} {induct : Handle} {rl : RecRuleH} {L : List Handle}
    (hpeel : (Red.peelPisS σ.store (mI + 1) cv.type).isSome = true)
    (hpm : prepareMajorHF2 fe eager k d c isK rules m σ = .ok (.ctor major cj usj cvj cnP nF induct, σ₁))
    (hf : rules.find? (fun r' => r'.ctor == cj) = some rl)
    (ha : Red.appArgsAccS σ₁.store major [] = some L) (hsz : L.length = cnP + rl.nfields)
    (hn : noCertNear fe isK induct (recFireLevelCountH rl cvj.lps) σ₁ = .ok (false, σ₁)) :
    wmIotaHF2 fe eager k d c us cv mI isK rules m σ = .ok (.ask, σ₁) := by
  unfold wmIotaHF2
  rw [RM.bind_ok get_run]
  simp only [hpeel, ite_true]
  rw [RM.bind_ok hpm]
  simp only [hf]
  rw [RM.bind_ok (appArgsArr_run ha)]
  simp only [List.size_toArray, hsz, ite_true]
  rw [RM.bind_ok hn]
  rfl

theorem wi_fire {major cj usj b : Handle} {cvj : CValH} {cnP nF : Nat} {induct : Handle} {rl : RecRuleH} {L : List Handle}
    (hpeel : (Red.peelPisS σ.store (mI + 1) cv.type).isSome = true)
    (hpm : prepareMajorHF2 fe eager k d c isK rules m σ = .ok (.ctor major cj usj cvj cnP nF induct, σ₁))
    (hf : rules.find? (fun r' => r'.ctor == cj) = some rl)
    (ha : Red.appArgsAccS σ₁.store major [] = some L) (hsz : L.length = cnP + rl.nfields)
    (hn : noCertNear fe isK induct (recFireLevelCountH rl cvj.lps) σ₁ = .ok (true, σ₁))
    (hb : ruleBodyAtH fe (ruleBodyComputeF2 fe) (c, cj, us) σ₁ = .ok (b, σ₂)) :
    wmIotaHF2 fe eager k d c us cv mI isK rules m σ = .ok (.fire b major rl.nfields, σ₂) := by
  unfold wmIotaHF2
  rw [RM.bind_ok get_run]
  simp only [hpeel, ite_true]
  rw [RM.bind_ok hpm]
  simp only [hf]
  rw [RM.bind_ok (appArgsArr_run ha)]
  simp only [List.size_toArray, hsz, ite_true]
  rw [RM.bind_ok hn]
  simp only [ite_true]
  rw [RM.bind_ok hb]
  rfl

/-! ## What the three answers say about `iota_rec` -/

theorem RM_bind_inv {α β : Type} {x : RM α} {f : α → RM β} {r : β} {σ σ' : RState} (h : (x >>= f) σ = .ok (r, σ')) :
    ∃ a τ, x σ = .ok (a, τ) ∧ f a τ = .ok (r, σ') := by
  cases hx : x σ with
  | error e =>
    have h' : (match x σ with | .error e => Except.error e | .ok p => f p.1 p.2) = .ok (r, σ') := by
      rw [← h]; simp only [bind, StateT.bind, Except.bind]; cases x σ <;> rfl
    rw [hx] at h'; exact nomatch h'
  | ok p => exact ⟨p.1, p.2, rfl, by rw [← h, RM.bind_ok (v := p.1) (σ₁ := p.2) hx]⟩

theorem noCertNear_true {n : Nat} {induct : Handle} (h : noCertNear fe isK induct n σ = .ok (true, σ₁)) :
    iotaNoCertH fe isK induct n σ = .ok (true, σ₁) := by
  cases isK with
  | true => exact h
  | false =>
    unfold noCertNear at h
    simp only [Bool.false_eq_true, ite_false] at h
    rw [RM.bind_ok get_run] at h
    split at h
    · exact h
    · cases h

theorem appArgsArr_inv {e : Handle} {A : Array Handle} (h : appArgsArr e σ = .ok (A, σ₁)) :
    σ₁ = σ ∧ Red.appArgsAccS σ.store e [] = some A.toList := by
  cases ha : Red.appArgsAccS σ.store e [] with
  | some L => rw [appArgsArr_run ha] at h; cases h; exact ⟨rfl, rfl⟩
  | none =>
    exfalso
    have h' : (Red.appArgs e >>= fun a => pure a.toArray) σ = .ok (A, σ₁) := h
    obtain ⟨a, τ, h1, -⟩ := RM_bind_inv h'
    unfold Red.appArgs Red.readS at h1
    rw [RM.bind_ok get_run] at h1
    dsimp only at h1
    rw [ha] at h1
    exact nomatch h1

variable {args : Array Handle}

/-- The front part of a run of `wm_iota`: the type's products are there, the major was made ready. -/
theorem wi_front {r : WmI} (h : wmIotaHF2 fe eager k d c us cv mI isK rules m σ = .ok (r, σ₂)) :
    ((Red.peelPisS σ.store (mI + 1) cv.type).isSome = false ∧ r = .no ∧ σ₂ = σ) ∨
      ((Red.peelPisS σ.store (mI + 1) cv.type).isSome = true ∧ ∃ v σ₁, prepareMajorHF2 fe eager k d c isK rules m σ = .ok (v, σ₁) ∧
        ((∃ e, v = .stuck e ∧ r = .no ∧ σ₂ = σ₁) ∨ ∃ major cj usj cvj cnP nF induct, v = .ctor major cj usj cvj cnP nF induct ∧
          ((rules.find? (fun r' => r'.ctor == cj) = none ∧ r = .no ∧ σ₂ = σ₁) ∨
            ∃ rl L, rules.find? (fun r' => r'.ctor == cj) = some rl ∧ Red.appArgsAccS σ₁.store major [] = some L ∧
              ((L.length ≠ cnP + rl.nfields ∧ r = .no ∧ σ₂ = σ₁) ∨ (L.length = cnP + rl.nfields ∧
                ((r = .ask) ∨ ∃ τ b, noCertNear fe isK induct (recFireLevelCountH rl cvj.lps) σ₁ = .ok (true, τ) ∧
                  ruleBodyAtH fe (ruleBodyComputeF2 fe) (c, cj, us) τ = .ok (b, σ₂) ∧ r = .fire b major rl.nfields)))))) := by
  cases hp : (Red.peelPisS σ.store (mI + 1) cv.type).isSome with
  | false => rw [wi_peel hp] at h; cases h; exact Or.inl ⟨rfl, rfl, rfl⟩
  | true =>
    refine Or.inr ⟨rfl, ?_⟩
    unfold wmIotaHF2 at h
    rw [RM.bind_ok get_run] at h
    simp only [hp, ite_true] at h
    obtain ⟨v, σ₁, hv, h⟩ := RM_bind_inv h
    refine ⟨v, σ₁, hv, ?_⟩
    cases v with
    | stuck e => cases h; exact Or.inl ⟨e, rfl, rfl, rfl⟩
    | ctor major cj usj cvj cnP nF induct =>
      refine Or.inr ⟨major, cj, usj, cvj, cnP, nF, induct, rfl, ?_⟩
      dsimp only at h
      cases hf : rules.find? (fun r' => r'.ctor == cj) with
      | none => rw [hf] at h; cases h; exact Or.inl ⟨rfl, rfl, rfl⟩
      | some rl =>
        rw [hf] at h
        dsimp only at h
        obtain ⟨A, τ, hA, h2⟩ := RM_bind_inv h
        obtain ⟨rfl, hL⟩ := appArgsArr_inv hA
        refine Or.inr ⟨rl, A.toList, rfl, hL, ?_⟩
        rw [Array.length_toList]
        by_cases hsz : A.size = cnP + rl.nfields
        · refine Or.inr ⟨hsz, ?_⟩
          rw [ite_eq_left hsz] at h2
          obtain ⟨b, τ', hn, h3⟩ := RM_bind_inv h2
          cases b with
          | false => cases h3; exact Or.inl rfl
          | true =>
            obtain ⟨b, τ2, hb, h4⟩ := RM_bind_inv h3
            cases h4
            exact Or.inr ⟨τ', b, hn, hb, rfl⟩
        · rw [ite_eq_right hsz] at h2
          cases h2
          exact Or.inl ⟨hsz, rfl, rfl⟩

end Runs

end ConLecheX86.F2.Prove.F7.WmIota
