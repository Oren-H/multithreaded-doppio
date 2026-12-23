import ConLecheX86.FlushCone.Cap16.TopCrecHdr
import ConLecheX86.FlushCone.Cap16.TopListRen
import ConLecheX86.FlushCone.Cap16.PartLaidRun

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvRep CRecOK crecSize kindOf KindAt u32At tableOfK listWords
  tableAt c5Of tableWords ListAt FireAt RuleAt)
open ConLecheX86.Cap16 (denoteAgree)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16.TopCrec

variable [X86WP.XHost]

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.Prove.Cap16.TopValue

/-! ## Part A. The store along a run; the words of a run -/

/-- A `u32` of a word list is one of its halves. -/
theorem u32At_halves (ws : List (BitVec 64)) (p m : Nat) :
    u32At ws p m = ((halves ws).getD (2 * p + m) 0).toNat := by
  unfold u32At
  rw [getD_halves ws (p + m / 2)]
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · rw [h, Nat.mul_zero, fld_lo, show 2 * (p + m / 2) = 2 * p + m by omega]
  · rw [h, Nat.mul_one, fld_hi, show 2 * (p + m / 2) + 1 = 2 * p + m by omega]

/-- An empty write changes no word. -/
theorem setHalves_nil_getD (ws : List (BitVec 64)) (j : Nat) (hj : j ≤ 2 * ws.length) (q : Nat) :
    (setHalves ws j []).getD q 0 = ws.getD q 0 := by
  rw [getD_halves (setHalves ws j []) q, getD_halves ws q,
    halves_getD_out ws j [] (by simpa using hj) (2 * q + 1) (by simp only [List.length_nil]; omega),
    halves_getD_out ws j [] (by simpa using hj) (2 * q) (by simp only [List.length_nil]; omega)]

/-! ## Part B. The level list's run is apart from the kind runs -/

theorem inTile_zero {ws : List (BitVec 64)} {o p n : Nat} (h : InTile ws o p n) (hp : p = 0) : n ≤ 1 := by
  rcases h with h | ⟨_, h⟩ | ⟨h, _⟩ <;> omega

theorem apart_of {a b : TRun} (hR : RunsApart a b) (ha : a.w = true) (hn : a.n ≠ 0) (hp : a.p ≠ 0)
    (hb0 : b.p = 0 → b.n ≤ 1) {q : Nat} (hq : InRun b.p b.n q) : q < a.p ∨ a.p + a.n ≤ q := by
  obtain ⟨q1, q2⟩ := hq
  rcases hR with ⟨h1, _⟩ | h | h | h | h | h | h
  · rw [ha] at h1; exact absurd h1 (by decide)
  · exact absurd h hn
  · omega
  · exact absurd h hp
  · have := hb0 h; omega
  · omega
  · omega

theorem apart_lps {p n : Nat} {b : TRun} (hR : RunsApart (listRun p n) b) (hn : n ≠ 0) (hp : p ≠ 0)
    (hb0 : b.p = 0 → b.n ≤ 1) {q : Nat} (hq : InRun b.p b.n q) : q < p ∨ p + listWords n ≤ q :=
  apart_of hR (by simp [listRun, hn]) (by simp only [listRun, listWords]; omega) hp hb0 hq

/-- **A rule's fire record at the by-position word lies inside the by-position run.** -/
theorem rule_fire_sub {ws : List (BitVec 64)} {lim o f : Nat} {fr : RecRuleFireH} (hf : FireAt ws lim f fr)
    (hfB : f = fireBase ws o) {q : Nat} (hq : InRun f (fireWords fr) q) :
    InRun (fireExtent ws o).1 (fireExtent ws o).2 q := by
  obtain ⟨h1, h2⟩ := hq
  refine ⟨by show fireBase ws o ≤ q; omega, ?_⟩
  show q < fireBase ws o + (fireExtent ws o).2
  cases fr with
  | plain => simp only [fireWords] at h2; omega
  | levels lv =>
    obtain ⟨-, -, hk, hl, -⟩ := hf
    have ek : fireKind ws o = 2 := by unfold fireKind; rw [← hfB]; exact hk
    have e1 : fireLv ws o = lv.length := by unfold fireLv; rw [← hfB]; exact hl
    simp only [fireWords] at h2
    rw [fireExtent_two ek, e1]; omega
  | nested lv ps =>
    obtain ⟨-, -, hk, hl, -, hL⟩ := hf
    have ek : fireKind ws o = 1 := by unfold fireKind; rw [← hfB]; exact hk
    have e1 : fireLv ws o = lv.length := by unfold fireLv; rw [← hfB]; exact hl
    have e2 : firePin ws o = f + 1 + (lv.length + 1) / 2 := by unfold firePin; rw [e1, ← hfB]
    have e3 : u32At ws (firePin ws o) 0 = ps.length := by rw [e2]; exact hL.2.1
    simp only [fireWords, listWords] at h2
    rw [fireExtent_one ek, e3, e2]; omega

theorem lps_apart {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (ht : TailsIn ws o c) (hfa : FireAtW ws o) (hne : c.cv.lps.length ≠ 0)
    (hp0 : fld (ws.getD (o + 1) 0) 32 32 ≠ 0) :
    ∀ q, KRuns ws o c q → q < fld (ws.getD (o + 1) 0) 32 32 ∨
      fld (ws.getD (o + 1) 0) 32 32 + listWords c.cv.lps.length ≤ q := by
  intro q hq
  have hta := ht.2.2.2
  have kt := ht.2.2.1
  have hk := hc.2.2.2.2
  cases c with
  | indInfo v caps =>
    simp only [KTails] at kt
    have hne' : v.lps.length ≠ 0 := hne
    have hta' : List.Pairwise RunsApart
        [listRun (fld (ws.getD (o + 1) 0) 32 32) v.lps.length,
          listRun (fld (ws.getD (o + 4) 0) 0 32) caps.all.length,
          listRun (fld (ws.getD (o + 4) 0) 32 32) caps.ctors.length,
          ⟨c5Of ws o, if c5Of ws o = 0 then 0 else tableWords (fld (ws.getD (c5Of ws o) 0) 32 32), true⟩] := hta
    have hA := (List.pairwise_cons.mp hta').1
    simp only [KRuns] at hq
    rcases hq with hq | hq | ⟨h5, hq⟩
    · exact apart_lps (hA (listRun (fld (ws.getD (o + 4) 0) 0 32) caps.all.length) (by simp)) hne' hp0
        (inTile_zero kt.1) hq
    · exact apart_lps (hA (listRun (fld (ws.getD (o + 4) 0) 32 32) caps.ctors.length) (by simp)) hne' hp0
        (inTile_zero kt.2.1) hq
    · have hR := hA ⟨c5Of ws o, if c5Of ws o = 0 then 0 else tableWords (fld (ws.getD (c5Of ws o) 0) 32 32), true⟩
        (by simp)
      rw [if_neg h5] at hR
      exact apart_lps hR hne' hp0 (fun h => absurd h h5) hq
  | recInfo v mI rP isK rules =>
    simp only [KTails] at kt
    simp only [KindAt] at hk
    have hne' : v.lps.length ≠ 0 := hne
    have hta' : List.Pairwise RunsApart
        [listRun (fld (ws.getD (o + 1) 0) 32 32) v.lps.length,
          ⟨fld (ws.getD (o + 4) 0) 32 32, 2 * rules.length, decide (rules.length ≠ 0)⟩,
          if FireWalked ws o then ⟨(fireExtent ws o).1, (fireExtent ws o).2, true⟩
          else ⟨0, 0, false⟩] := hta
    have hA := (List.pairwise_cons.mp hta').1
    have hpos : FireWalked ws o → RunsApart (listRun (fld (ws.getD (o + 1) 0) 32 32)
        v.lps.length) ⟨(fireExtent ws o).1, (fireExtent ws o).2, true⟩ := by
      intro hw
      have h := hA (if FireWalked ws o then ⟨(fireExtent ws o).1, (fireExtent ws o).2, true⟩
        else ⟨0, 0, false⟩) (by simp)
      rw [if_pos hw] at h; exact h
    have hfx : ∀ {q}, fld (ws.getD (o + 4) 0) 32 32 ≠ 0 → InRun (fireExtent ws o).1 (fireExtent ws o).2 q →
        q < fld (ws.getD (o + 1) 0) 32 32 ∨ fld (ws.getD (o + 1) 0) 32 32 + listWords v.lps.length ≤ q := by
      intro q hne4 hq
      by_cases hw : FireWalked ws o
      · exact apart_lps (hpos hw) hne' hp0 (inTile_zero (kt.2.2.1 hw)) hq
      · right
        have hb : o + crecSize ws o ≤ fireBase ws o := by unfold FireWalked at hw; omega
        have he1 : (fireExtent ws o).1 = fireBase ws o := rfl
        have hL : InTile ws o (fld (ws.getD (o + 1) 0) 32 32) (listWords v.lps.length) := ht.2.1
        have hlw : listWords v.lps.length ≠ 0 := by unfold listWords; omega
        obtain ⟨r1, -⟩ := hq
        rcases hL with h | ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd h hlw
        · exact absurd h hp0
        · omega
    simp only [KRuns] at hq
    rcases hq with hq | ⟨i, hi, hq⟩ | ⟨hne4, hq⟩
    · exact apart_lps (hA ⟨fld (ws.getD (o + 4) 0) 32 32, 2 * rules.length, decide (rules.length ≠ 0)⟩
        (by simp)) hne' hp0 (inTile_zero kt.1) hq
    · have h6 : kindOf ws o = 6 := hk.1
      have hlen := hk.2.2.2.2.1
      have hf := hfa h6 i (by simp only [rulesExtent]; omega)
      simp only [rulesExtent] at hf
      rcases hf with hf0 | hfB
      · have h1 := inTile_zero (kt.2.1 i hi) hf0
        rw [hf0] at hq
        obtain ⟨q1, q2⟩ := hq
        left; omega
      · have hne4 : fld (ws.getD (o + 4) 0) 32 32 ≠ 0 := by
          intro h0; have := inTile_zero kt.1 h0; omega
        have hsub := rule_fire_sub ((hk.2.2.2.2.2 i hi).2.2.2.2) hfB hq
        exact hfx hne4 hsub
    · exact hfx hne4 hq
  | axiomInfo v => simp only [KRuns] at hq
  | defnInfo v x hint => simp only [KRuns] at hq
  | thmInfo v => simp only [KRuns] at hq
  | ctorInfo v nP nF T => simp only [KRuns] at hq

/-! ## Part C. Rows -/

theorem kindAt_mapCv (ws : List (BitVec 64)) (lim o : Nat) (ρ : Handle → Handle) (c : CInfoH) :
    KindAt ws lim o (mapCv ρ c) = KindAt ws lim o c := by
  rw [mapCv_withCv, kindAt_withCv]

theorem kTails_mapCv (ws : List (BitVec 64)) (o : Nat) (ρ : Handle → Handle) (c : CInfoH) :
    KTails ws o (mapCv ρ c) = KTails ws o c := by
  rw [mapCv_withCv, kTails_withCv]

theorem tailRuns_mapCv (ws : List (BitVec 64)) (o : Nat) (ρ : Handle → Handle) (c : CInfoH) :
    tailRuns ws o (mapCv ρ c) = tailRuns ws o c := by
  rw [mapCv_withCv]; exact tailRuns_withCv _ _ _ _ (by simp [CValH.mapH])

theorem kindAt_rowT (ws : List (BitVec 64)) (lim o : Nat) (ρ : Handle → Handle) (c : CInfoH) :
    KindAt ws lim o (rowT ρ c) = KindAt ws lim o c := by
  unfold rowT; rw [kindAt_withCv]

theorem kTails_rowT (ws : List (BitVec 64)) (o : Nat) (ρ : Handle → Handle) (c : CInfoH) :
    KTails ws o (rowT ρ c) = KTails ws o c := by
  unfold rowT; rw [kTails_withCv]

theorem kRuns_rowT (ws : List (BitVec 64)) (o : Nat) (ρ : Handle → Handle) (c : CInfoH) :
    KRuns ws o (rowT ρ c) = KRuns ws o c := by
  unfold rowT; rw [kRuns_withCv]

theorem lps_mem_hs (c : CInfoH) {h : Handle} (hh : h ∈ c.cv.lps) : h ∈ c.hs := by
  cases c <;> simp_all [CInfoH.hs, CValH.hs, CInfoH.cv]

theorem name_mem_hs (c : CInfoH) : c.cv.name ∈ c.hs := by
  cases c <;> simp [CInfoH.hs, CValH.hs, CInfoH.cv]

theorem type_mem_hs (c : CInfoH) : c.cv.type ∈ c.hs := by
  cases c <;> simp [CInfoH.hs, CValH.hs, CInfoH.cv]

/-- The table read with one row, read with another: the row gives only the name and the level list. -/
theorem tableAt_with (ws : List (BitVec 64)) (p : Nat) (r r0 : CInfoH) :
    tableAt ws p r = { tableAt ws p r0 with structName := r.cv.name, levelParams := r.cv.lps } := rfl

theorem tableAt_swap {ws ws' : List (BitVec 64)} {p p' : Nat} {r : CInfoH} (r' : CInfoH)
    (h : tableAt ws p r = tableAt ws' p' r) : tableAt ws p r' = tableAt ws' p' r' := by
  rw [tableAt_with ws p r' r, tableAt_with ws' p' r' r, h]

/-! ## Part D. The ghost after the list -/

end ConLecheX86.Prove.Cap16.TopCrec
