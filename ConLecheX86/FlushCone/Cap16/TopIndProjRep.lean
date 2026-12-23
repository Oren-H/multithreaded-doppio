import ConLecheX86.FlushCone.Cap16.PartEnvGate
import ConLecheX86.FlushCone.Cap16.TopIndArgs
import ConLecheX86.FlushCone.Cap16.PromoteRun

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvRep CRecOK crecSize kindOf KindAt u32At tableOfK listWords
  tableWords tableAt c5Of ListAt)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16.TopInd

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame

variable [X86WP.XHost]

/-! ## A write inside the table's run -/

section Frame

variable {ws : List (BitVec 64)} {lim o p nf : Nat} {vs : List (BitVec 32)}

/-- **A word outside the table's run is unchanged.** -/
theorem tab_out (hj : 2 * p + vs.length ≤ 2 * ws.length) (hv : vs.length ≤ 2 * tableWords nf)
    (q : Nat) (hq : q < p ∨ p + tableWords nf ≤ q) :
    (setHalves ws (2 * p) vs).getD q 0 = ws.getD q 0 :=
  getD_setHalves_out ws (2 * p) vs hj q (by omega)

/-- `RunsApart` against a written table run, as the bounds the words need. -/
theorem apart_bounds {a : TRun} (h : RunsApart a ⟨p, tableWords nf, true⟩) :
    a.n = 0 ∨ tableWords nf = 0 ∨ a.p = 0 ∨ p = 0 ∨ a.p + a.n ≤ p ∨ p + tableWords nf ≤ a.p := by
  simp only [RunsApart] at h
  rcases h with ⟨_, h2⟩ | h | h | h | h | h | h
  · exact absurd h2 (by simp)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

theorem run_agree (hj : 2 * p + vs.length ≤ 2 * ws.length) (hv : vs.length ≤ 2 * tableWords nf)
    (h6 : o + 6 ≤ p) (hz : p ≠ 0) {q n : Nat}
    (hit : InTile ws o q n)
    (hap : n = 0 ∨ tableWords nf = 0 ∨ q = 0 ∨ p = 0 ∨ q + n ≤ p ∨ p + tableWords nf ≤ q) :
    WAgree ws (setHalves ws (2 * p) vs) q (q + n) := by
  intro r hr1 hr2
  have h2 : 0 < tableWords nf := by unfold tableWords; omega
  rcases hap with h | h | h | h | h | h
  · omega
  · omega
  · rcases hit with h' | ⟨_, hn⟩ | ⟨hge, _⟩
    · omega
    · exact tab_out hj hv r (Or.inl (by omega))
    · omega
  · exact absurd h hz
  · exact tab_out hj hv r (Or.inl (by omega))
  · exact tab_out hj hv r (Or.inr (by omega))

theorem crecOK_tab {v' : CValH} {caps' : IndCapsH}
    (hj : 2 * p + vs.length ≤ 2 * ws.length) (hv : vs.length ≤ 2 * tableWords nf)
    (hz : p ≠ 0) (hp : p = c5Of ws o) (hnf : nf = fld (ws.getD p 0) 32 32)
    (hc : CRecOK ws lim o (.indInfo v' caps')) (ht : TailsIn ws o (.indInfo v' caps')) :
    CRecOK (setHalves ws (2 * p) vs) lim o (.indInfo v' caps') := by
  have hzc : c5Of ws o ≠ 0 := by rw [← hp]; exact hz
  have hIT : InTile ws o p (tableWords nf) := by
    have := ht.2.2.1.2.2 hzc
    rw [← hp, ← hnf] at this
    exact this
  have h2 : 0 < tableWords nf := by unfold tableWords; omega
  have h6 : o + 6 ≤ p := by
    rcases hIT with h | ⟨hp0, _⟩ | ⟨h, _⟩
    · omega
    · exact absurd hp0 hz
    · exact h
  have hwd : ∀ d, d < 6 → (setHalves ws (2 * p) vs).getD (o + d) 0 = ws.getD (o + d) 0 :=
    fun d hd => tab_out hj hv (o + d) (Or.inl (by omega))
  have w0 : (setHalves ws (2 * p) vs).getD o 0 = ws.getD o 0 := by
    have := hwd 0 (by omega); simpa using this
  have w1 := hwd 1 (by omega)
  have w2 := hwd 2 (by omega)
  have w3 := hwd 3 (by omega)
  have w4 := hwd 4 (by omega)
  have hpw : (tailRuns ws o (CInfoH.indInfo v' caps')).Pairwise RunsApart := ht.2.2.2
  simp only [tailRuns] at hpw
  obtain ⟨hlpsR, hpw⟩ := List.pairwise_cons.mp hpw
  obtain ⟨hallR, hpw⟩ := List.pairwise_cons.mp hpw
  obtain ⟨hctR, hpw⟩ := List.pairwise_cons.mp hpw
  have htabRun : (⟨c5Of ws o, if c5Of ws o = 0 then 0 else tableWords (fld (ws.getD (c5Of ws o) 0) 32 32),
      true⟩ : TRun) = ⟨p, tableWords nf, true⟩ := by
    rw [if_neg hzc, ← hp, ← hnf]
  have hlps := apart_bounds (hlpsR ⟨p, tableWords nf, true⟩ (by rw [← htabRun]; simp))
  have hall := apart_bounds (hallR ⟨p, tableWords nf, true⟩ (by rw [← htabRun]; simp))
  have hct := apart_bounds (hctR ⟨p, tableWords nf, true⟩ (by rw [← htabRun]; simp))
  obtain ⟨c0, c1, c2, c3, c4⟩ := hc
  refine ⟨c0, by rw [w1]; exact c1, ?_, by rw [w2]; exact c3, ?_⟩
  · rw [w1]; exact ListAt.frame c2 (run_agree hj hv h6 hz ht.2.1 hlps)
  · simp only [KindAt] at c4 ⊢
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := c4
    have kt := ht.2.2.1
    simp only [KTails] at kt
    rw [w0, w3, w4]
    exact ⟨k1, k2, k3, k4, k5, k6, ListAt.frame k7 (run_agree hj hv h6 hz kt.1 hall),
      ListAt.frame k8 (run_agree hj hv h6 hz kt.2.1 hct)⟩

end Frame

/-! ## The view after the table -/

end ConLecheX86.Prove.Cap16.TopInd
