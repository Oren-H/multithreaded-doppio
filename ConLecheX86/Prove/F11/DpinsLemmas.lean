import ConLecheX86.Prove.F11.DpinsSpec
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.M3a.RedBase
import ConLecheX86.Prove.Store.GenLemmas
import ConLecheX86.M1.LinkHC
import ConLecheX86.Prove.F7.KFacts

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F1.Decl

namespace ConLecheX86.Prove.F11.Pins

open ConLecheX86.Prove.F11

/-! ## 1. Interning a present name is a hit -/

variable (T : TierI)

/-! ## 2. `reservedRecName` at the H slots -/

/-! ## 3. The positional decode splits -/

theorem ciKind_rec {c : CInfoH} (h : ciKind c = 3) :
    ∃ cv mI rP isK rules, c = .recInfo cv mI rP isK rules := by
  cases c <;> simp [ciKind] at h ⊢

theorem ciKind_ctor {c : CInfoH} (h : ciKind c = 2) : ∃ cv nP nF T, c = .ctorInfo cv nP nF T := by
  cases c <;> simp [ciKind] at h ⊢

theorem ciKind_ind {c : CInfoH} (h : ciKind c = 1) : ∃ cv caps, c = .indInfo cv caps := by
  cases c <;> simp [ciKind] at h ⊢

theorem splitRecs_of : ∀ (l : List CInfoH), (∀ i (hi : i < l.length), ciKind l[i] = 3) →
    ∃ rs, blockSplitRecs l = some rs ∧ rs.length = l.length
  | [], _ => ⟨[], rfl, rfl⟩
  | c :: l, h => by
    obtain ⟨cv, mI, rP, isK, rules, rfl⟩ := ciKind_rec (h 0 (by simp))
    obtain ⟨rs, h1, h2⟩ := splitRecs_of l (fun i hi => by
      have := h (i + 1) (by simp; omega); rwa [List.getElem_cons_succ] at this)
    exact ⟨(cv, mI, rP, isK, rules) :: rs, by simp only [blockSplitRecs, h1], by simp [h2]⟩

theorem splitCtors_of (ws : List (BitVec 64)) (top : Nat) : ∀ (nC : Nat) (l : List CInfoH) (p : Nat),
    nC ≤ l.length → (∀ i (hi : i < l.length), ciKind l[i] = if i < nC then 2 else 3) → MembersAt ws top p l →
    ∃ cs rs, blockSplitCtors l = some (cs, rs) ∧ cs.length = nC ∧ rs.length = l.length - nC ∧
      ∀ j (hj : j < cs.length), (ws.getD (p + 4 * j + 1) 0#64).toNat % 2 ^ 32 = (cs[j]).1.name
  | 0, l, p, _, hk, _ => by
    obtain ⟨rs, h1, h2⟩ := splitRecs_of l (fun i hi => by simpa using hk i hi)
    refine ⟨[], rs, ?_, rfl, by simpa using h2, fun j hj => by simp at hj⟩
    cases l with
    | nil =>
      simp only [blockSplitRecs] at h1
      obtain rfl := Option.some.inj h1; rfl
    | cons c l =>
      obtain ⟨cv, mI, rP, isK, rules, rfl⟩ := ciKind_rec (by simpa using hk 0 (by simp))
      simp only [blockSplitCtors, h1]
  | nC + 1, [], _, hn, _, _ => by simp at hn
  | nC + 1, c :: l, p, hn, hk, hm => by
    obtain ⟨cv, nP, nF, T', rfl⟩ := ciKind_ctor (by simpa using hk 0 (by simp))
    obtain ⟨hm0, hm1⟩ := hm
    simp only [ciWords] at hm1
    obtain ⟨cs, rs, h1, h2, h3, h4⟩ := splitCtors_of ws top nC l (p + 4) (by simp at hn; omega)
      (fun i hi => by
        have := hk (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at this
        rw [this]; by_cases hi' : i < nC <;> simp [hi'] <;> omega) hm1
    refine ⟨(cv, nP, nF) :: cs, rs, by simp only [blockSplitCtors, h1], by simp [h2], by simp [h3], ?_⟩
    intro j hj
    cases j with
    | zero =>
      simp only [MemberAt, CVAt] at hm0
      simpa using hm0.2.1.1
    | succ j =>
      have := h4 j (by simp at hj; omega)
      simp only [List.getElem_cons_succ]
      rw [← this]; congr 3; omega

theorem split_of (ws : List (BitVec 64)) (top : Nat) (nC : Nat) : ∀ (nT : Nat) (l : List CInfoH) (p : Nat),
    nT + nC ≤ l.length →
    (∀ i (hi : i < l.length), ciKind l[i] = if i < nT then 1 else if i < nT + nC then 2 else 3) →
    MembersAt ws top p l →
    ∃ cvTs cs rs, blockSplit l = some (cvTs, cs, rs) ∧ cvTs.length = nT ∧ cs.length = nC ∧
      rs.length = l.length - nT - nC ∧
      ∀ j (hj : j < cs.length), (ws.getD (p + 4 * (nT + j) + 1) 0#64).toNat % 2 ^ 32 = (cs[j]).1.name
  | 0, l, p, hn, hk, hm => by
    obtain ⟨cs, rs, h1, h2, h3, h4⟩ := splitCtors_of ws top nC l p (by omega)
      (fun i hi => by have := hk i hi; simpa using this) hm
    refine ⟨[], cs, rs, ?_, rfl, h2, by omega, fun j hj => by simpa using h4 j hj⟩
    cases l with
    | nil => simp only [blockSplitCtors] at h1; simp only [blockSplit, blockSplitCtors, h1]
    | cons c l =>
      rcases c with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
        first
        | (simp only [blockSplit, h1]; done)
        | (exfalso; have := hk 0 (by simp)
           simp only [List.getElem_cons_zero, ciKind, Nat.lt_irrefl, ite_false, Nat.zero_add] at this
           by_cases hc : 0 < nC <;> simp [hc] at this)
  | nT + 1, [], _, hn, _, _ => by simp at hn
  | nT + 1, c :: l, p, hn, hk, hm => by
    obtain ⟨cv, caps, rfl⟩ := ciKind_ind (by simpa using hk 0 (by simp))
    obtain ⟨-, hm1⟩ := hm
    simp only [ciWords] at hm1
    obtain ⟨cvTs, cs, rs, h1, h2, h3, h4, h5⟩ := split_of ws top nC nT l (p + 4) (by simp at hn; omega)
      (fun i hi => by
        have := hk (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at this
        rw [this]
        by_cases a1 : i < nT
        · simp [a1, show i + 1 < nT + 1 by omega]
        · by_cases a2 : i < nT + nC
          · simp [a1, a2, show ¬ i + 1 < nT + 1 by omega, show i + 1 < nT + 1 + nC by omega]
          · simp [a1, a2, show ¬ i + 1 < nT + 1 by omega, show ¬ i + 1 < nT + 1 + nC by omega]) hm1
    refine ⟨cv :: cvTs, cs, rs, by simp only [blockSplit, h1], by simp [h2], h3, by simp; omega, ?_⟩
    intro j hj
    rw [← h5 j hj]; congr 3; omega

/-- **The positional decode always splits** (text-vs-model step 2): the counts are the header's, and the name of
the `j`-th constructor of the split is the low half of word 1 of BLOCK record `nT + j` (CI_WORDS = 4). -/
theorem blockSplit_of_blockAt {ws : List (BitVec 64)} {top o : Nat} {block : List CInfoH}
    (h : BlockAt ws top o block) :
    ∃ nT nC nR cvTs cs rs, blockSplit block = some (cvTs, cs, rs) ∧ nT < 2 ^ 16 ∧ nC < 2 ^ 16 ∧ nR < 2 ^ 16 ∧
      (ws.getD o 0#64).toNat = nT + 2 ^ 16 * nC + 2 ^ 32 * nR ∧ cvTs.length = nT ∧ cs.length = nC ∧
      rs.length = nR ∧
      ∀ j (hj : j < cs.length), (ws.getD (o + 1 + 4 * (nT + j) + 1) 0#64).toNat % 2 ^ 32 = (cs[j]).1.name := by
  obtain ⟨nT, nC, nR, h1, h2, h3, hlen, hw, hk, -, hm⟩ := h
  obtain ⟨cvTs, cs, rs, s1, s2, s3, s4, s5⟩ := split_of ws top nC nT block (o + 1) (by omega)
    (fun i hi => hk i hi) hm
  exact ⟨nT, nC, nR, cvTs, cs, rs, s1, h1, h2, h3, hw, s2, s3, by omega, s5⟩

end ConLecheX86.Prove.F11.Pins
