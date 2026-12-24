-- Follows con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE) in part.
module

public import ConLecheX86.M3a.IotaPartsLink

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

variable {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH}

/-! ## The stronger forms, with the view's facts -/

section Proofs

open Red IP

/-- **`majorToCtorH` refines `majorToCtor`, with the view's facts**: the stronger form of `majorToCtorH_sim`, its answer related to the pure one by
`MVSim` (a constructor view carries the decoded constructor's record). -/
theorem majorToCtorH_simV (henv : EnvWF env) (hk : KnotSpec P env fe eager k) {d : Nat}
    {recName : Handle} {recN : Name} {isK : Bool} {rules : List RecRuleH} {rulesE : List RecRule}
    {major : Handle} {majorE : Expr} {s₀ : RState} (hs : KOKL P env fe s₀)
    (hrules : rules.mapM s₀.store.decRule = some rulesE)
    (hm : s₀.store.decodeE major = some majorE) (hw : Expr.WScoped d majorE) :
    RunsA P env fe s₀ (majorToCtorH fe eager k d recName isK rules major)
      (fun st v => ∃ vE, MVSim env d st v vE ∧
        majorToCtor .verified (pureFns .verified eager env) env d recN isK rulesE majorE = .ok vE) := by
  rw [majorToCtorH_eq]
  refine runs_bind (ctorViewH_runs hs hm hw) fun v s₁ hs₁ hx₁ hv => ?_
  obtain ⟨hv, -⟩ := hv
  by_cases hc : v.isCtor = true
  · rw [ite_eq_left hc]
    exact runs_pure hs₁ ⟨majorE, hv, Cached.mtc_isCtor (by rw [← MVSim.isCtor hv]; exact hc)⟩
  · rw [ite_eq_right hc]
    have hst : isCtorApp env majorE = false := by
      rw [← MVSim.isCtor hv]; simpa only [Bool.not_eq_true] using hc
    have hstuck : ∀ st, s₀.store.Ext st → MVSim env d st (.stuck major) majorE :=
      fun st hx => ⟨decodeE_ext hx hm, hw, hst⟩
    rcases rules with _ | ⟨rl, _ | ⟨rl2, rest⟩⟩
    · simp only [List.mapM_nil, pure, Option.some.injEq] at hrules
      subst hrules
      exact runs_pure hs₁ ⟨majorE, hstuck _ hx₁, Cached.mtc_notSingle hst (fun _ h => by cases h)⟩
    · simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq] at hrules
      obtain ⟨rlE, hrl, _, rfl, rfl⟩ := hrules
      have hrl₁ := decRule_ext hx₁ hrl
      refine runs_read findC_read fun o ho => ?_
      subst ho
      obtain ⟨hrelC, hisoC⟩ := find_rel hs₁.toKOK (decRule_inv hrl₁).1
      split
      · rename_i cvj cnP cnF T heq
        obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hisoC _ heq)
        obtain ⟨cvjE, TN, hcvj, hT, rfl⟩ := decCI_ctorInfo hci
        rw [heq, Option.bind_some, hci] at hrelC
        refine runs_read findC_read fun o2 ho2 => ?_
        subst ho2
        obtain ⟨hrelI, hisoI⟩ := find_rel hs₁.toKOK hT
        split
        · rename_i cvT caps heq2
          obtain ⟨ci2, hci2⟩ := Option.isSome_iff_exists.mp (hisoI _ heq2)
          obtain ⟨cvTE, capsE, hcvT, hcaps, rfl⟩ := decCI_indInfo hci2
          rw [heq2, Option.bind_some, hci2] at hrelI
          refine runs_mono (mtcBodyH_runs hk hs₁ (decodeE_ext hx₁ hm) hw hst hrl₁ hcvj hT hcvT hcaps) fun _ _ _ ⟨vE, h1, h2⟩ => ⟨vE, h1, ?_⟩
          rw [Cached.mtc_body hst rfl hrelC.symm hrelI.symm]
          exact h2
        · rename_i hne
          refine runs_pure hs₁ ⟨majorE, hstuck _ hx₁, Cached.mtc_notInd hst rfl hrelC.symm ?_⟩
          intro cvT caps hf
          rw [← hrelI] at hf
          obtain ⟨v', caps', ho, -, -⟩ := bind_decCI_indInfo hf
          exact hne v' caps' ho
      · rename_i hne
        refine runs_pure hs₁ ⟨majorE, hstuck _ hx₁, Cached.mtc_notCtor hst rfl ?_⟩
        intro cvj cnP cnF T hf
        rw [← hrelC] at hf
        obtain ⟨v', T', ho, -, -⟩ := bind_decCI_ctorInfo hf
        exact hne v' cnP cnF T' ho
    · refine runs_pure hs₁ ⟨majorE, hstuck _ hx₁, Cached.mtc_notSingle hst ?_⟩
      intro rl' h
      subst h
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
        List.cons.injEq] at hrules
      obtain ⟨a, -, l, ⟨b, -, l', -, rfl⟩, -, h2⟩ := hrules
      cases h2

theorem IP.pmJH2_runs (henv : EnvWF env) (hk : KnotSpec P env fe eager k) {s₀ : RState} {d : Nat}
    {recName : Handle} {recN : Name} {rules : List RecRuleH} {rulesE : List RecRule} {v : MajorViewH}
    {vE : Expr} {succ : Bool} (hs : KOKL P env fe s₀)
    (hrules : rules.mapM s₀.store.decRule = some rulesE) (hv : MVSim env d s₀.store v vE)
    (hcond : (v.isCtor && !succ) = (isCtorApp env vE && !vE.isNatSuccApp)) :
    RunsA P env fe s₀ (pmJH2 fe eager k d recName rules v succ)
      (fun st v' => ∃ vE', MVSim env d st v' vE' ∧
        pmJP .verified (pureFns .verified eager env) env d recN false rulesE vE = .ok vE') := by
  have hd := hv.1
  have hw := hv.2.1
  unfold pmJH2 pmJP
  rw [hcond]
  by_cases hc : (isCtorApp env vE && !vE.isNatSuccApp) = true
  · rw [ite_eq_left hc, ite_eq_left hc]
    exact runs_pure hs ⟨vE, hv, rfl⟩
  · rw [ite_eq_right hc, ite_eq_right hc]
    refine runs_bind (majorIsProofH_runs hk hs hrules hd hw) fun b s₁ hs₁ hx₁ hb => ?_
    rw [exc_bind_ok hb]
    cases b
    · refine runs_bind (whnf_runs hk hs₁ (decodeE_ext hx₁ hd) hw) fun m0 s₂ hs₂ hx₂ h0 => ?_
      obtain ⟨m0E, hd0, hw0, hwh⟩ := h0
      rw [exc_bind_ok (show (pureFns .verified eager env).whnf d vE = .ok m0E from hwh)]
      refine runs_bind (litToCtorIfNatH_runs henv hs₂ hd0) fun m1 s₃ hs₃ hx₃ hd1 => ?_
      have hw1 := wscoped_litToCtorIfNat (env := env) hw0
      exact majorToCtorH_simV (recN := recN) henv hk hs₃ (mapM_decRule_ext (hx₁.trans (hx₂.trans hx₃)) hrules) hd1 hw1
    · exact runs_pure hs₁ ⟨vE, MVSim.ext hx₁ hv, rfl⟩

theorem IP.pmJH_runs (henv : EnvWF env) (hk : KnotSpec P env fe eager k) {s₀ : RState} {d : Nat}
    {recName : Handle} {recN : Name} {rules : List RecRuleH} {rulesE : List RecRule} {v : MajorViewH}
    {vE : Expr} (hs : KOKL P env fe s₀)
    (hrules : rules.mapM s₀.store.decRule = some rulesE) (hv : MVSim env d s₀.store v vE) :
    RunsA P env fe s₀ (pmJH fe eager k d recName rules v)
      (fun st v' => ∃ vE', MVSim env d st v' vE' ∧
        pmJP .verified (pureFns .verified eager env) env d recN false rulesE vE = .ok vE') := by
  have hic := MVSim.isCtor hv
  unfold pmJH
  by_cases hc : v.isCtor = true
  · rw [ite_eq_left hc]
    refine runs_bind (isNatSuccAppH_runs hs hv.1) fun succ s₁ hs₁ hx₁ hsc => ?_
    subst hsc
    exact pmJH2_runs henv hk hs₁ (mapM_decRule_ext hx₁ hrules) (MVSim.ext hx₁ hv) (by rw [hc, ← hic, hc])
  · rw [ite_eq_right hc]
    have hc' : v.isCtor = false := by simpa only [Bool.not_eq_true] using hc
    exact pmJH2_runs henv hk hs hrules hv (by rw [hc', ← hic, hc']; rfl)

/-- **`prepareMajorH` refines `prepareMajor`, with the view's facts**: the stronger form of `prepareMajorH_sim`. -/
theorem prepareMajorH_simV (henv : EnvWF env) (hk : KnotSpec P env fe eager k) {d : Nat}
    {recName : Handle} {recN : Name} {isK : Bool} {rules : List RecRuleH} {rulesE : List RecRule}
    {major : Handle} {majorE : Expr} {s₀ : RState} (hs : KOKL P env fe s₀)
    (hrules : rules.mapM s₀.store.decRule = some rulesE)
    (hm : s₀.store.decodeE major = some majorE) (hw : Expr.WScoped d majorE) :
    RunsA P env fe s₀ (prepareMajorH fe eager k d recName isK rules major)
      (fun st v => ∃ vE, MVSim env d st v vE ∧
        prepareMajor .verified (pureFns .verified eager env) env d recN isK rulesE majorE = .ok vE) := by
  cases isK
  · rw [prepareMajorH_nonK, prepareMajor_nonK]
    refine runs_bind (majorToCtorH_simV (recN := recN) henv hk hs hrules hm hw) fun v s₂ hs₂ hx₂ hv => ?_
    obtain ⟨vE, hv, hp⟩ := hv
    rw [exc_bind_ok hp]
    exact pmJH_runs henv hk hs₂ (mapM_decRule_ext hx₂ hrules) hv
  · rw [prepareMajorH_K]
    refine runs_mono (majorToCtorH_simV (recN := recN) henv hk hs hrules hm hw)
      fun st v _ ⟨vE, h1, h2⟩ => ⟨vE, h1, ?_⟩
    rw [prepareMajor_K]
    exact h2

end Proofs

/-! ## The parts of the ι step -/

/-- **`majorToCtorH` refines `majorToCtor`**: the
classified term decodes to the pure answer, well scoped. The rules are the stored recursor's
(decoded pointwise). Proved through `majorToCtorH_simV`. -/
theorem majorToCtorH_sim (henv : EnvWF env) (hk : KnotSpec P env fe eager k) {d : Nat}
    {recName : Handle} {recN : Name} {isK : Bool} {rules : List RecRuleH} {rulesE : List RecRule}
    {major : Handle} {majorE : Expr} {s₀ : RState} (hs : KOKL P env fe s₀)
    (hrn : s₀.store.decodeN recName = some recN) (hrules : rules.mapM s₀.store.decRule = some rulesE)
    (hm : s₀.store.decodeE major = some majorE) (hw : Expr.WScoped d majorE) :
    RunsA P env fe s₀ (majorToCtorH fe eager k d recName isK rules major)
      (fun st v => ∃ vE, st.decodeE v.expr = some vE ∧ Expr.WScoped d vE ∧
        majorToCtor .verified (pureFns .verified eager env) env d recN isK rulesE majorE = .ok vE)
    := by
  have _ := hrn
  exact IP.runs_mono (majorToCtorH_simV (recN := recN) henv hk hs hrules hm hw)
    fun _ _ _ ⟨vE, h1, h2⟩ => ⟨vE, h1.1, h1.2.1, h2⟩

/-- **`prepareMajorH` refines `prepareMajor`**.
Proved through `prepareMajorH_simV`. -/
theorem prepareMajorH_sim (henv : EnvWF env) (hk : KnotSpec P env fe eager k) {d : Nat}
    {recName : Handle} {recN : Name} {isK : Bool} {rules : List RecRuleH} {rulesE : List RecRule}
    {major : Handle} {majorE : Expr} {s₀ : RState} (hs : KOKL P env fe s₀)
    (hrn : s₀.store.decodeN recName = some recN) (hrules : rules.mapM s₀.store.decRule = some rulesE)
    (hm : s₀.store.decodeE major = some majorE) (hw : Expr.WScoped d majorE) :
    RunsA P env fe s₀ (prepareMajorH fe eager k d recName isK rules major)
      (fun st v => ∃ vE, st.decodeE v.expr = some vE ∧ Expr.WScoped d vE ∧
        prepareMajor .verified (pureFns .verified eager env) env d recN isK rulesE majorE = .ok vE)
    := by
  have _ := hrn
  exact IP.runs_mono (prepareMajorH_simV (recN := recN) henv hk hs hrules hm hw)
    fun _ _ _ ⟨vE, h1, h2⟩ => ⟨vE, h1.1, h1.2.1, h2⟩

end ConLecheX86.Link
