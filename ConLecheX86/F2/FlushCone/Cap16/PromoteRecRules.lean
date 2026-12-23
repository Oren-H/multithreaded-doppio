import ConLecheX86.FlushCone.Cap16.PromoteRecRules
import ConLecheX86.F2.FlushCone.Cap16.PromoteRecCases
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom CRecOK crecSize kindOf KindAt u32At tableOfK listWords
  ListAt c5Of RuleAt FireAt)
open ConLecheX86.Cap16 (denoteAgree)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.F2.Prove.Cap16.RecInv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.RecInv
open ConLecheX86.F2.Flush.Promote

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open_if_ns ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.EnvFrame ConLecheX86.F2.Prove.Cap16.TopValue ConLecheX86.F2.Prove.Cap16.EnvGate ConLecheX86.F2.Prove.Cap16.GoLeafArms
open_if_ns ConLecheX86.F2.Prove.Cap16
open ConLecheX86.Prove.Cap16.TopValue
open_if_ns ConLecheX86.Prove.Cap16.RecRho ConLecheX86.F2.Prove.Cap16.RecRho ConLecheX86.Prove.Cap16.RecMem

variable [X86WP.XHost]

theorem rules_live {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} (hb : EnvAtBoundary2 x) (hinv : AtArm x gh)
    {k0 : Nat} {v : CValH} {mI rP : Nat} {isK : Bool} {rs : List RecRuleH}
    (hc : x.fe.base.consts[k0]? = some (.recInfo v mI rP isK rs)) (ho : x.e.off[k0]? = some gh.i)
    (h : 2 * pOf gh.e.ews gh.i + 4 * nOf gh.e.ews gh.i ≤ 2 * gh.e.ews.length) :
    ∀ u ∈ ruleHs (rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)), x.sb ≤ u →
      (x.st.node? u).isSome := by
  have ep : pOf gh.e.ews gh.i = fld (gh.e.ews.getD (gh.i + 4) 0) 32 32 := rfl
  have en : nOf gh.e.ews gh.i = fld (gh.e.ews.getD (gh.i + 4) 0) 0 32 := rfl
  obtain ⟨hcrec, htl, hfa, hfl, hT⟩ := arm_rec hinv hc ho
  have hk : KindAt gh.e.ews gh.e.et gh.i (.recInfo (v.mapH gh.rho) mI rP isK rs) := hcrec.2.2.2.2
  obtain ⟨k0', k1, k2, k3, k4, k5⟩ := hk
  obtain ⟨-, hn0⟩ := rules_eq gh.e.ews _ _ h
  intro u hu hge
  obtain ⟨i, hi, hu'⟩ := mem_ruleHs.mp hu
  have hi' : i < rs.length := by rw [hn0] at hi; omega
  obtain ⟨e0, e2⟩ := rule_hs_old hcrec h i hi' _ (List.getElem?_eq_getElem hi)
  have hmem : u ∈ (CInfoH.recInfo v mI rP isK rs).hs := by
    simp only [CInfoH.hs, List.mem_append]
    right
    refine mem_recHs.mpr ⟨i, hi', ?_⟩
    rcases hu' with e | e
    · left; rw [e, e0]
    · right; left; rw [e, e2]
  exact (hb.live k0 _ hc u hmem hge).2

set_option maxHeartbeats 4000000 in
theorem rec_inv_rules {V : Tables2} (hP : ∀ {st : Store} {img : StoreImg2} {vi : V.Img}, V.ok st img vi →
      PayloadOK2 st img.us)
    {x : PromoArgs2 V} {gh : Ghost V} (hb : EnvAtBoundary2 x) (hinv : AtArm x gh)
    {k0 : Nat} {v : CValH} {mI rP : Nat} {isK : Bool} {rs : List RecRuleH}
    (hc : x.fe.base.consts[k0]? = some (.recInfo v mI rP isK rs)) (ho : x.e.off[k0]? = some gh.i)
    (hpos : 0 < rs.length) (hnwk : ¬ FireWalked gh.e.ews gh.i)
    {rs' : List Rule} (hn : rs'.length = nOf gh.e.ews gh.i)
    (hnf : rs'.map Rule.nfields =
      (rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).map Rule.nfields)
    (hfo : rs'.map Rule.fire = (rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).map Rule.fire)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img}
    (hl : PromotedList x.sb x.st gh.st st'
      (ruleHs (rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i))) (ruleHs rs'))
    (hok' : StoreImgOK2 st' img')
    (hvok' : V.ok st' img' vi') (hgr' : Grow2 gh.img img') (hlr' : LitResOK st' x.lr)
    (hsc' : ScratchOK x.st img'.us (scrW x)) (hsa' : SrcAgree x.st st' x.sb)
    (hdecl' : st'.decl = gh.st.decl)
    (hnw' : ∀ (hh : Handle) (v : NodeN), st'.node? hh = some (.n v) → gh.st.node? hh = none →
      ConLecheX86.F2.Prove.Env.nw img'.us hh = 0)
    (hcz' : F2.Flush.Promote.CacheZero2 st' img'.us gh.st.top)
    (hpz' : ConLecheX86.Model.Store.PadsOK2 st' img'.us) :
    AtDone x (afterR gh k0 (.recInfo v mI rP isK rs) st' img' vi'
      (ruleHs (rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i))) (ruleHs rs')
      (setHalves gh.e.ews (2 * pOf gh.e.ews gh.i) (rulesRun rs'))) := by
  have ep : pOf gh.e.ews gh.i = fld (gh.e.ews.getD (gh.i + 4) 0) 32 32 := rfl
  have en : nOf gh.e.ews gh.i = fld (gh.e.ews.getD (gh.i + 4) 0) 0 32 := rfl
  obtain ⟨hcrec, htl, hfa, hfl, hT⟩ := arm_rec hinv hc ho
  have h6 : kindOf gh.e.ews gh.i = 6 := hcrec.2.2.2.2.1
  have hk : KindAt gh.e.ews gh.e.et gh.i (.recInfo (v.mapH gh.rho) mI rP isK rs) := hcrec.2.2.2.2
  have k4 : nOf gh.e.ews gh.i = rs.length := hk.2.2.2.2.1
  have k5 := hk.2.2.2.2.2
  have tk : KTails gh.e.ews gh.i (.recInfo (v.mapH gh.rho) mI rP isK rs) := htl.2.2.1
  simp only [KTails] at tk
  obtain ⟨tR, -, -⟩ := tk
  unfold InTile at tR
  have ho6 : gh.i + 6 ≤ pOf gh.e.ews gh.i := by omega
  have hpe : pOf gh.e.ews gh.i + 2 * rs.length ≤ gh.i + crecSize gh.e.ews gh.i := by omega
  have h : 2 * pOf gh.e.ews gh.i + 4 * nOf gh.e.ews gh.i ≤ 2 * gh.e.ews.length := by omega
  have hrl : (rulesRun rs').length = 4 * rs.length := by rw [length_rulesRun, hn, k4]
  have hr : RunIn gh.e.ews gh.i (pOf gh.e.ews gh.i) (rulesRun rs') := ⟨by omega, ho6, by omega⟩
  have hplain := plain_of_not_walked hcrec htl hfa hnwk
  have hlive := rules_live hb hinv hc ho h
  have hg : ruleHs rs' =
      (ruleHs (rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i))).map
        (rhoR gh (ruleHs (rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i))) (ruleHs rs')) :=
    (PromotedList.map_rhoList hinv.scratch.1 hl hinv.imgok.wf2 hlive gh.rho).symm
  have hfa1 : ∀ i, i < nOf gh.e.ews gh.i → u32At gh.e.ews (pOf gh.e.ews gh.i + 2 * i + 1) 1 = 0 := by
    intro i hi
    have hi' : i < rs.length := by omega
    obtain ⟨-, -, -, -, hF⟩ := k5 i hi'
    rw [hplain i hi'] at hF
    rw [← RecMem.fld_hi]
    exact hF
  have hkn := kind_rec_new0 gh.e.ews gh.e.et gh.i (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i) rs' h hn hg hnf hfo
    (by omega) (by rw [← RecMem.fld_hi]) (v' := v.mapH
      (rhoR gh (ruleHs (rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i))) (ruleHs rs'))) hk
    k4.symm hfa1
  have hcv := arm_cv hinv hc ho hl hlive
  have hfo1 : ∀ i, i < rs.length →
      fld ((setHalves gh.e.ews (2 * pOf gh.e.ews gh.i) (rulesRun rs')).getD (pOf gh.e.ews gh.i + 2 * i + 1) 0)
        32 32 = fld (gh.e.ews.getD (pOf gh.e.ews gh.i + 2 * i + 1) 0) 32 32 := by
    intro i hi
    rw [RecMem.fld_hi, RecMem.fld_hi]
    exact fire_word_new0 gh.e.ews _ _ rs' h hn hfo i (by omega)
  have hlen : (v.mapH gh.rho).lps.length = v.lps.length := by simp [CValH.mapH]
  have hTl : InTile gh.e.ews gh.i (fld (gh.e.ews.getD (gh.i + 1) 0) 32 32) (listWords v.lps.length) := by
    have := htl.2.1
    rw [← hlen]
    exact this
  have ta : (tailRuns gh.e.ews gh.i (.recInfo (v.mapH gh.rho) mI rP isK rs)).Pairwise RunsApart := htl.2.2.2
  obtain ⟨hL, -⟩ := List.pairwise_cons.mp ta
  have hLR : (decide ((v.mapH gh.rho).lps.length ≠ 0) = false ∧ decide (rs.length ≠ 0) = false) ∨
      listWords (v.mapH gh.rho).lps.length = 0 ∨ 2 * rs.length = 0 ∨
      fld (gh.e.ews.getD (gh.i + 1) 0) 32 32 = 0 ∨ fld (gh.e.ews.getD (gh.i + 4) 0) 32 32 = 0 ∨
      fld (gh.e.ews.getD (gh.i + 1) 0) 32 32 + listWords (v.mapH gh.rho).lps.length ≤
        fld (gh.e.ews.getD (gh.i + 4) 0) 32 32 ∨
      fld (gh.e.ews.getD (gh.i + 4) 0) 32 32 + 2 * rs.length ≤ fld (gh.e.ews.getD (gh.i + 1) 0) 32 32 :=
    hL _ (List.Mem.head _)
  have hlps : ∀ q, fld (gh.e.ews.getD (gh.i + 1) 0) 32 32 ≤ q →
      q < fld (gh.e.ews.getD (gh.i + 1) 0) 32 32 + listWords v.lps.length →
      q = 0 ∨ q + 1 ≤ pOf gh.e.ews gh.i ∨ 2 * pOf gh.e.ews gh.i + (rulesRun rs').length ≤ 2 * q := by
    intro q q1 q2
    rw [hrl]
    unfold InTile at hTl
    unfold listWords at hTl hLR q2
    rcases hLR with ⟨-, hd⟩ | e | e | e | e | e | e
    · exfalso
      have hd' := of_decide_eq_false hd
      omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  obtain ⟨hcrec0, htl0⟩ := new_row hcrec htl hr rfl hcv hlps hkn hfo1 (fun hw => absurd hw hnwk)
  have hfo2 : ∀ i, i < fld (gh.e.ews.getD (gh.i + 4) 0) 0 32 →
      fld ((setHalves gh.e.ews (2 * pOf gh.e.ews gh.i) (rulesRun rs')).getD (pOf gh.e.ews gh.i + 2 * i + 1) 0)
        32 32 = fld (gh.e.ews.getD (pOf gh.e.ews gh.i + 2 * i + 1) 0) 32 32 :=
    fun i hi => hfo1 i (by omega)
  refine rec_inv_core hP hb hinv hc ho h6 hl hlive ?_ hok' hvok' hgr' hlr' hsc' hsa' hdecl' hnw' hr.len hr.w0
    hr.out hcrec0 htl0 hr.size_eq (hr.kind_eq.trans h6) hr.c5_eq (new_fire_at hr rfl hfo2 hfa)
    (fun _ hw => absurd (hr.walked.mp ((ConLecheX86.Prove.Cap16.EnvGate.fireWalked_laid _ _).1 hw)) hnwk)
    (fun _ hw => absurd (hr.walked.mp hw) hnwk) hcz' hpz'
  intro u hu
  simp only [CInfoH.hs, List.mem_append] at hu
  rcases hu with hu | hu
  · left; exact hu
  · right
    obtain ⟨i, hi, hu'⟩ := mem_recHs.mp hu
    obtain ⟨-, hn0⟩ := rules_eq gh.e.ews _ _ h
    have hi2 : i < (rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).length := by omega
    obtain ⟨e0, e2⟩ := rule_hs_old hcrec h i hi _ (List.getElem?_eq_getElem hi2)
    refine mem_ruleHs.mpr ⟨i, hi2, ?_⟩
    rcases hu' with e | e | e
    · left; rw [e, e0]
    · right; rw [e, e2]
    · rw [hplain i hi] at e
      exact absurd e (by simp [RecRuleFireH.hs])

/-! ## For the region's split -/

/-- **The rules' count word is the row's number of rules.** -/
theorem n_eq_len {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} (hinv : AtArm x gh) {k0 : Nat} {v : CValH}
    {mI rP : Nat} {isK : Bool} {rs : List RecRuleH}
    (hc : x.fe.base.consts[k0]? = some (.recInfo v mI rP isK rs)) (ho : x.e.off[k0]? = some gh.i) :
    nOf gh.e.ews gh.i = rs.length := by
  obtain ⟨hcrec, -, -, -, -⟩ := arm_rec hinv hc ho
  have hk : KindAt gh.e.ews gh.e.et gh.i (.recInfo (v.mapH gh.rho) mI rP isK rs) := hcrec.2.2.2.2
  exact hk.2.2.2.2.1

/-- **Rules at word 0 are no rules** (`InTile`: a run at word 0 is at most one word, a rule takes two). -/
theorem rs_nil_of_p0 {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} (hinv : AtArm x gh) {k0 : Nat} {v : CValH}
    {mI rP : Nat} {isK : Bool} {rs : List RecRuleH}
    (hc : x.fe.base.consts[k0]? = some (.recInfo v mI rP isK rs)) (ho : x.e.off[k0]? = some gh.i)
    (hp0 : pOf gh.e.ews gh.i = 0) : rs = [] := by
  obtain ⟨hcrec, htl, -, -, -⟩ := arm_rec hinv hc ho
  have tk : KTails gh.e.ews gh.i (.recInfo (v.mapH gh.rho) mI rP isK rs) := htl.2.2.1
  simp only [KTails] at tk
  obtain ⟨tR, -, -⟩ := tk
  unfold InTile at tR
  have ep : pOf gh.e.ews gh.i = fld (gh.e.ews.getD (gh.i + 4) 0) 32 32 := rfl
  apply List.eq_nil_of_length_eq_zero
  omega

end ConLecheX86.F2.Prove.Cap16.RecInv
