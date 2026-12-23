import ConLecheX86.FlushCone.Cap16.PartEnvGate
import ConLecheX86.FlushCone.Cap16.PromoteRecRho
import ConLecheX86.FlushCone.Cap16.PromoteLeafHelp
import ConLecheX86.FlushCone.Cap16.PromoteRecPlain

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvRep CRecOK crecSize kindOf KindAt u32At tableOfK listWords
  ListAt c5Of RuleAt FireAt)
open ConLecheX86.Cap16 (denoteAgree)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16.RecInv

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.Prove.Cap16.TopValue ConLecheX86.Prove.Cap16.RecRho ConLecheX86.Prove.Cap16.RecMem

variable [X86WP.XHost]

omit [X86WP.XHost] in
theorem fireWords_mapH (ρ : Handle → Handle) (f : RecRuleFireH) : fireWords (f.mapH ρ) = fireWords f := by
  cases f <;> simp [fireWords, RecRuleFireH.mapH]

/-! ## A run of halves inside the tile, past the header -/

structure RunIn (ws : List (BitVec 64)) (o p : Nat) (run : List (BitVec 32)) : Prop where
  hj : 2 * p + run.length ≤ 2 * ws.length
  ho6 : o + 6 ≤ p
  hend : 2 * p + run.length ≤ 2 * (o + crecSize ws o)

section Write

variable {ws : List (BitVec 64)} {o p : Nat} {run : List (BitVec 32)}

omit [X86WP.XHost]

theorem RunIn.far (h : RunIn ws o p run) (q : Nat) (hq : q + 1 ≤ p ∨ 2 * p + run.length ≤ 2 * q) :
    (setHalves ws (2 * p) run).getD q 0 = ws.getD q 0 :=
  getD_setHalves_out ws (2 * p) run h.hj q (by omega)

theorem RunIn.out (h : RunIn ws o p run) : ∀ q, q < o ∨ o + crecSize ws o ≤ q →
    (setHalves ws (2 * p) run).getD q 0 = ws.getD q 0 := fun q hq =>
  h.far q (by have := h.ho6; have := h.hend; omega)

theorem RunIn.hdr (h : RunIn ws o p run) (d : Nat) (hd : d < 6) :
    (setHalves ws (2 * p) run).getD (o + d) 0 = ws.getD (o + d) 0 :=
  h.far (o + d) (Or.inl (by have := h.ho6; omega))

theorem RunIn.w0 (h : RunIn ws o p run) : WAgree ws (setHalves ws (2 * p) run) 0 1 :=
  fun q _ h2 => h.far q (Or.inl (by have := h.ho6; omega))

theorem RunIn.len (h : RunIn ws o p run) : (setHalves ws (2 * p) run).length = ws.length :=
  length_setHalves ws (2 * p) run h.hj

theorem RunIn.w_o (h : RunIn ws o p run) : (setHalves ws (2 * p) run).getD o 0 = ws.getD o 0 :=
  h.far o (Or.inl (by have := h.ho6; omega))

theorem RunIn.size_eq (h : RunIn ws o p run) : crecSize (setHalves ws (2 * p) run) o = crecSize ws o := by
  unfold crecSize; rw [h.w_o]

theorem RunIn.kind_eq (h : RunIn ws o p run) : kindOf (setHalves ws (2 * p) run) o = kindOf ws o := by
  unfold kindOf; rw [h.w_o]

theorem RunIn.c5_eq (h : RunIn ws o p run) : c5Of (setHalves ws (2 * p) run) o = c5Of ws o := by
  unfold c5Of; rw [h.hdr 5 (by omega)]

theorem RunIn.fb_eq (h : RunIn ws o p run) : fireBase (setHalves ws (2 * p) run) o = fireBase ws o := by
  simp only [fireBase, rulesExtent, h.hdr 4 (by omega)]

theorem RunIn.walked (h : RunIn ws o p run) : FireWalked (setHalves ws (2 * p) run) o ↔ FireWalked ws o := by
  unfold FireWalked; rw [h.hdr 4 (by omega), h.fb_eq, h.size_eq]

theorem new_row {lim : Nat} {v : CValH} {mI rP : Nat} {isK : Bool} {rs : List RecRuleH} {ρ ρ' : Handle → Handle}
    (hc : CRecOK ws lim o (.recInfo (v.mapH ρ) mI rP isK rs))
    (ht : TailsIn ws o (.recInfo (v.mapH ρ) mI rP isK rs))
    (hr : RunIn ws o p run) (hp : fld (ws.getD (o + 4) 0) 32 32 = p)
    (hcv : v.mapH ρ' = v.mapH ρ)
    (hlps : ∀ q, fld (ws.getD (o + 1) 0) 32 32 ≤ q →
      q < fld (ws.getD (o + 1) 0) 32 32 + listWords v.lps.length → q = 0 ∨ q + 1 ≤ p ∨ 2 * p + run.length ≤ 2 * q)
    (hk : KindAt (setHalves ws (2 * p) run) lim o
      (.recInfo (v.mapH ρ') mI rP isK (rs.map (RecRuleH.mapH ρ'))))
    (hfo : ∀ i, i < rs.length → fld ((setHalves ws (2 * p) run).getD (p + 2 * i + 1) 0) 32 32 =
      fld (ws.getD (p + 2 * i + 1) 0) 32 32)
    (hfe : FireWalked ws o → fireExtent (setHalves ws (2 * p) run) o = fireExtent ws o) :
    CRecOK (setHalves ws (2 * p) run) lim o (CInfoH.mapH ρ' (.recInfo v mI rP isK rs)) ∧
      TailsIn (setHalves ws (2 * p) run) o (CInfoH.mapH ρ' (.recInfo v mI rP isK rs)) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hc
  have w1 := hr.hdr 1 (by omega)
  have w2 := hr.hdr 2 (by omega)
  have w4 := hr.hdr 4 (by omega)
  have hs := hr.size_eq
  have hlen : (v.mapH ρ).lps.length = v.lps.length := by simp [CValH.mapH]
  have lpsW : WAgree ws (setHalves ws (2 * p) run) (fld (ws.getD (o + 1) 0) 32 32)
      (fld (ws.getD (o + 1) 0) 32 32 + listWords (v.mapH ρ).lps.length) := by
    intro q q1 q2
    rw [hlen] at q2
    rcases hlps q q1 q2 with e | e | e
    · subst e; exact hr.w0 0 (by omega) (by omega)
    · exact hr.far q (Or.inl e)
    · exact hr.far q (Or.inr e)
  have e0 : CInfoH.mapH ρ' (.recInfo v mI rP isK rs) = .recInfo (v.mapH ρ') mI rP isK (rs.map (RecRuleH.mapH ρ')) :=
    rfl
  rw [e0]
  refine ⟨⟨h0, ?_, ?_, ?_, hk⟩, ?_⟩
  · show fld ((setHalves ws (2 * p) run).getD (o + 1) 0) 0 32 = (v.mapH ρ').name
    rw [w1, hcv]; exact h1
  · show ListAt _ lim (fld ((setHalves ws (2 * p) run).getD (o + 1) 0) 32 32) (v.mapH ρ').lps
    rw [w1, hcv]; exact ListAt.frame h2 lpsW
  · show fld ((setHalves ws (2 * p) run).getD (o + 2) 0) 0 32 = (v.mapH ρ').type
    rw [w2, hcv]; exact h3
  · obtain ⟨t6, tl, tk, ta⟩ := ht
    have iT : ∀ a b, InTile ws o a b → InTile (setHalves ws (2 * p) run) o a b := fun a b h => by
      unfold InTile at h ⊢; rw [hs]; exact h
    refine ⟨by rw [hs]; exact t6, ?_, ?_, ?_⟩
    · show InTile _ o (fld ((setHalves ws (2 * p) run).getD (o + 1) 0) 32 32) (listWords (v.mapH ρ').lps.length)
      rw [w1, hcv]; exact iT _ _ tl
    · simp only [KTails] at tk ⊢
      rw [w4]
      simp only [List.length_map, hr.walked]
      refine ⟨iT _ _ tk.1, fun i hi => ?_, fun hw => ?_, fun hq => by rw [hs]; exact tk.2.2.2 hq⟩
      · have hi' : i < rs.length := by simpa using hi
        have t1 := tk.2.1 i hi'
        rw [hp] at t1 ⊢
        simp only [List.getElem_map, RecRuleH.mapH, fireWords_mapH]
        rw [hfo i hi']
        exact iT _ _ t1
      · rw [hfe hw]; exact iT _ _ (tk.2.2.1 hw)
    · have e : tailRuns (setHalves ws (2 * p) run) o (.recInfo (v.mapH ρ') mI rP isK (rs.map (RecRuleH.mapH ρ'))) =
          tailRuns ws o (.recInfo (v.mapH ρ) mI rP isK rs) := by
        simp only [tailRuns]
        rw [w1, w4, hcv, List.length_map]
        by_cases hw : FireWalked ws o
        · rw [if_pos (hr.walked.mpr hw), if_pos hw, hfe hw]
        · rw [if_neg (fun h => hw (hr.walked.mp h)), if_neg hw]
      unfold TailsApart; rw [e]; exact ta

theorem new_fire_at (hr : RunIn ws o p run) (hp : fld (ws.getD (o + 4) 0) 32 32 = p)
    (hfo : ∀ i, i < fld (ws.getD (o + 4) 0) 0 32 → fld ((setHalves ws (2 * p) run).getD (p + 2 * i + 1) 0) 32 32 =
      fld (ws.getD (p + 2 * i + 1) 0) 32 32)
    (h : FireAtW ws o) : FireAtW (setHalves ws (2 * p) run) o := by
  intro h6 i hi
  rw [hr.kind_eq] at h6
  have hre : rulesExtent (setHalves ws (2 * p) run) o = rulesExtent ws o := by
    simp only [rulesExtent, hr.hdr 4 (by omega)]
  have hfb : (fireExtent (setHalves ws (2 * p) run) o).1 = (fireExtent ws o).1 := hr.fb_eq
  rw [hre] at hi ⊢
  rw [hfb]
  have hi' : i < fld (ws.getD (o + 4) 0) 0 32 := by simp only [rulesExtent] at hi; omega
  have e : (rulesExtent ws o).1 = p := hp
  rw [e, hfo i hi', ← e]
  exact h h6 i hi

end Write

/-! ## The handles of a run of rules -/

omit [X86WP.XHost] in
theorem mem_ruleHs {u : Handle} {L : List Rule} :
    u ∈ ruleHs L ↔ ∃ i, ∃ h : i < L.length, u = L[i].ctor.toNat ∨ u = L[i].rhs.toNat := by
  simp only [ruleHs, List.mem_flatMap, Rule.hs, List.mem_cons, List.mem_nil_iff, or_false]
  constructor
  · rintro ⟨r, hr, hu⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact ⟨i, hi, hu⟩
  · rintro ⟨i, hi, hu⟩
    exact ⟨L[i], List.getElem_mem hi, hu⟩

omit [X86WP.XHost] in
theorem mem_recHs {u : Handle} {rs : List RecRuleH} :
    u ∈ rs.flatMap RecRuleH.hs ↔ ∃ i, ∃ h : i < rs.length, u = rs[i].ctor ∨ u = rs[i].rhs ∨ u ∈ rs[i].fire.hs := by
  simp only [List.mem_flatMap, RecRuleH.hs, List.mem_cons]
  constructor
  · rintro ⟨r, hr, hu⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact ⟨i, hi, hu⟩
  · rintro ⟨i, hi, hu⟩
    exact ⟨rs[i], List.getElem_mem hi, hu⟩

end ConLecheX86.Prove.Cap16.RecInv
