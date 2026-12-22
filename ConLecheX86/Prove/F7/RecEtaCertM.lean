import ConLecheX86.M3c.Defeq
import ConLecheX86.M3b.Runs
import ConLecheX86.M1.LinkBase

open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link

namespace ConLecheX86.Prove.F7.RecEtaCert

variable {e : Bool} {k : KnotH} {fe : EnvV}

/-! ## The reads -/

theorem appFn_ok {x h : Handle} {σ : RState} (h1 : Red.appFnS σ.store x = some h) :
    Red.appFn x σ = .ok (h, σ) := by
  unfold Red.appFn Red.readS
  rm_simp [h1]

theorem numArgs_ok {x n : Nat} {σ : RState} (h1 : Red.numArgsS σ.store x 0 = some n) :
    Red.numArgs x σ = .ok (n, σ) := by
  unfold Red.numArgs Red.readS
  rm_simp [h1]

theorem head_ok {x h : Handle} {v : NodeE} {σ : RState} (h1 : Red.appFnS σ.store x = some h)
    (h2 : σ.store.viewE? h = some v) : headViewH x σ = .ok (v, σ) := by
  unfold headViewH
  rw [RM.bind_ok]
  refine ⟨h, σ, appFn_ok h1, ?_⟩
  exact viewE_ok.mpr ⟨h2, rfl⟩

/-- `ioNeutral` of a head node. -/
def ioN : NodeE → Bool
  | .lam .. => false
  | .letE .. => false
  | .bvar _ => false
  | _ => true

theorem io_ok {a ha : Handle} {va : NodeE} {σ : RState} (h1 : Red.appFnS σ.store a = some ha)
    (h2 : σ.store.viewE? ha = some va) : ioNeutralH a σ = .ok (ioN va, σ) := by
  unfold ioNeutralH
  rw [RM.bind_ok]
  refine ⟨va, σ, head_ok h1 h2, ?_⟩
  cases va <;> rm_simp [ioN]

/-! ## `recMajorEtaH` -/

theorem maj_nil (σ : RState) : recMajorEtaH fe [] σ = .ok (false, σ) := by
  unfold recMajorEtaH; rm_simp [id]

theorem maj_two (rl rl' : RecRuleH) (rs : List RecRuleH) (σ : RState) :
    recMajorEtaH fe (rl :: rl' :: rs) σ = .ok (false, σ) := by
  unfold recMajorEtaH; rm_simp [id]

theorem maj_len {rules : List RecRuleH} (h : rules.length ≠ 1) (σ : RState) :
    recMajorEtaH fe rules σ = .ok (false, σ) := by
  match rules, h with
  | [], _ => exact maj_nil σ
  | [_], h => exact absurd rfl h
  | rl :: rl' :: rs, _ => exact maj_two rl rl' rs σ

theorem maj_nofind {rl : RecRuleH} {σ : RState} (hf : fe.findV σ.store rl.ctor = none) :
    recMajorEtaH fe [rl] σ = .ok (false, σ) := by
  unfold recMajorEtaH; rm_simp [findC, hf]

theorem maj_notctor {rl : RecRuleH} {ci : CInfoH} {σ : RState} (hf : fe.findV σ.store rl.ctor = some ci)
    (hc : ∀ v np nf T, ci ≠ .ctorInfo v np nf T) : recMajorEtaH fe [rl] σ = .ok (false, σ) := by
  unfold recMajorEtaH
  cases ci with
  | ctorInfo v np nf T => exact absurd rfl (hc v np nf T)
  | _ => rm_simp [findC, hf]

theorem maj_noind {rl : RecRuleH} {v : CValH} {np nf T : Nat} {σ : RState}
    (hf : fe.findV σ.store rl.ctor = some (.ctorInfo v np nf T)) (hT : fe.findV σ.store T = none) :
    recMajorEtaH fe [rl] σ = .ok (false, σ) := by
  unfold recMajorEtaH; rm_simp [findC, hf, hT]

theorem maj_notind {rl : RecRuleH} {v : CValH} {np nf T : Nat} {cj : CInfoH} {σ : RState}
    (hf : fe.findV σ.store rl.ctor = some (.ctorInfo v np nf T)) (hT : fe.findV σ.store T = some cj)
    (hi : ∀ w caps, cj ≠ .indInfo w caps) : recMajorEtaH fe [rl] σ = .ok (false, σ) := by
  unfold recMajorEtaH
  cases cj with
  | indInfo w caps => exact absurd rfl (hi w caps)
  | _ => rm_simp [findC, hf, hT]

theorem maj_ind {rl : RecRuleH} {v : CValH} {np nf T : Nat} {w : CValH} {caps : IndCapsH} {σ : RState}
    (hf : fe.findV σ.store rl.ctor = some (.ctorInfo v np nf T)) (hT : fe.findV σ.store T = some (.indInfo w caps)) :
    recMajorEtaH fe [rl] σ = .ok (caps.eta, σ) := by
  unfold recMajorEtaH; rm_simp [findC, hf, hT]

/-! ## `recEtaPartialH` -/

theorem p_notconst {b hb : Handle} {vb : NodeE} {σ : RState} (h1 : Red.appFnS σ.store b = some hb)
    (h2 : σ.store.viewE? hb = some vb) (hc : ∀ c us, vb ≠ .const c us) :
    recEtaPartialH fe b σ = .ok (none, σ) := by
  unfold recEtaPartialH
  rw [RM.bind_ok]
  refine ⟨vb, σ, head_ok h1 h2, ?_⟩
  cases vb with
  | const c us => exact absurd rfl (hc c us)
  | _ => rm_simp [id]

theorem p_nofind {b hb c us : Handle} {σ : RState} (h1 : Red.appFnS σ.store b = some hb)
    (h2 : σ.store.viewE? hb = some (.const c us)) (hf : fe.findV σ.store c = none) :
    recEtaPartialH fe b σ = .ok (none, σ) := by
  unfold recEtaPartialH
  rw [RM.bind_ok]
  refine ⟨_, σ, head_ok h1 h2, ?_⟩
  rm_simp [findC, hf]

theorem p_notrec {b hb c us : Handle} {ci : CInfoH} {σ : RState} (h1 : Red.appFnS σ.store b = some hb)
    (h2 : σ.store.viewE? hb = some (.const c us)) (hf : fe.findV σ.store c = some ci)
    (hr : ∀ v mI rP isK rules, ci ≠ .recInfo v mI rP isK rules) :
    recEtaPartialH fe b σ = .ok (none, σ) := by
  unfold recEtaPartialH
  rw [RM.bind_ok]
  refine ⟨_, σ, head_ok h1 h2, ?_⟩
  cases ci with
  | recInfo v mI rP isK rules => exact absurd rfl (hr v mI rP isK rules)
  | _ => rm_simp [findC, hf]

theorem p_rec {b hb c us : Handle} {v : CValH} {mI rP nb : Nat} {isK bm : Bool} {rules : List RecRuleH}
    {σ : RState} (h1 : Red.appFnS σ.store b = some hb) (h2 : σ.store.viewE? hb = some (.const c us))
    (hf : fe.findV σ.store c = some (.recInfo v mI rP isK rules)) (hn : Red.numArgsS σ.store b 0 = some nb)
    (hm : recMajorEtaH fe rules σ = .ok (bm, σ)) :
    recEtaPartialH fe b σ =
      .ok ((if nb ≤ mI ∧ (isK = true ∨ bm = true) then some (mI + 1 - nb) else none), σ) := by
  unfold recEtaPartialH
  rw [RM.bind_ok]
  refine ⟨_, σ, head_ok h1 h2, ?_⟩
  have hna := numArgs_ok (σ := σ) hn
  rm_simp [findC, hf, hna, hm]
  split <;> rfl

/-! ## `recEtaCertH` -/

/-! ## Store facts -/

/-- A node the name decodes from is a NAME node. -/
theorem name_of_decodeN {st : Store} {h : Handle} {N : ConLeche.Name} (hd : st.decodeN h = some N) :
    ∃ v, st.node? h = some (.n v) := by
  rw [Store.decodeN] at hd
  cases hv : st.viewN? h with
  | none => rw [hv] at hd; simp at hd
  | some v =>
    refine ⟨v, ?_⟩
    unfold Store.viewN? at hv
    split at hv
    · rename_i w hn; cases hv; exact hn
    · cases hv

/-- The name of a live `const` node is a NAME node (`WF.decodes`). -/
theorem const_name {st : Store} (hwf : st.WF) {h c us : Handle} (hv : st.viewE? h = some (.const c us)) :
    ∃ v, st.node? c = some (.n v) := by
  have hs := decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  rw [decodeE_of_view hwf hv] at hE
  obtain ⟨N, -, hN, -, -⟩ := opt2_eq_some.1 hE
  exact name_of_decodeN hN

/-! ## Added for the proof of `rec_eta_cert` -/

/-- `recMajorEtaH` reads only: some answer, the state unchanged. -/
theorem maj_ok (fe : EnvV) (rules : List RecRuleH) (σ : RState) :
    ∃ bm, recMajorEtaH fe rules σ = .ok (bm, σ) := by
  match rules with
  | [] => exact ⟨false, maj_nil σ⟩
  | rl :: rl' :: rs => exact ⟨false, maj_two rl rl' rs σ⟩
  | [rl] =>
    cases hf : fe.findV σ.store rl.ctor with
    | none => exact ⟨false, maj_nofind hf⟩
    | some ci =>
      cases ci with
      | ctorInfo v np nf T =>
        cases hT : fe.findV σ.store T with
        | none => exact ⟨false, maj_noind hf hT⟩
        | some cj =>
          cases cj with
          | indInfo w caps => exact ⟨caps.eta, maj_ind hf hT⟩
          | _ => exact ⟨false, maj_notind hf hT (by intro _ _ h; cases h)⟩
      | _ => exact ⟨false, maj_notctor hf (by intro _ _ _ _ h; cases h)⟩

theorem p_rec_none {b hb c us : Handle} {v : CValH} {mI rP nb : Nat} {isK bm : Bool} {rules : List RecRuleH}
    {σ : RState} (h1 : Red.appFnS σ.store b = some hb) (h2 : σ.store.viewE? hb = some (.const c us))
    (hf : fe.findV σ.store c = some (.recInfo v mI rP isK rules)) (hn : Red.numArgsS σ.store b 0 = some nb)
    (hm : recMajorEtaH fe rules σ = .ok (bm, σ)) (hc : ¬ (nb ≤ mI ∧ (isK = true ∨ bm = true))) :
    recEtaPartialH fe b σ = .ok (none, σ) := by
  rw [p_rec h1 h2 hf hn hm]
  split
  · exact absurd ‹_› hc
  · rfl

theorem p_rec_some {b hb c us : Handle} {v : CValH} {mI rP nb : Nat} {isK bm : Bool} {rules : List RecRuleH}
    {σ : RState} (h1 : Red.appFnS σ.store b = some hb) (h2 : σ.store.viewE? hb = some (.const c us))
    (hf : fe.findV σ.store c = some (.recInfo v mI rP isK rules)) (hn : Red.numArgsS σ.store b 0 = some nb)
    (hm : recMajorEtaH fe rules σ = .ok (bm, σ)) (hc : nb ≤ mI ∧ (isK = true ∨ bm = true)) :
    recEtaPartialH fe b σ = .ok (some (mI + 1 - nb), σ) := by
  rw [p_rec h1 h2 hf hn hm]
  split
  · rfl
  · exact absurd hc ‹_›

end ConLecheX86.Prove.F7.RecEtaCert
