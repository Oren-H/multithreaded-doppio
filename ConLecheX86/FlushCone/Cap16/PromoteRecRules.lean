import ConLecheX86.FlushCone.Cap16.PromoteRecCases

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

abbrev nOf (ws : List (BitVec 64)) (o : Nat) : Nat := fld (ws.getD (o + 4) 0) 0 32

omit [X86WP.XHost] in
/-- **Where the text walks no fire record, every rule's fire is `.plain`**: a rule that names a fire record
names the one by position (`FireAtW`), and that record lies in the tile (`KTails`), past rules that are not at
word 0, which is `FireWalked`. -/
theorem plain_of_not_walked {ws : List (BitVec 64)} {o lim : Nat} {v : CValH} {mI rP : Nat} {isK : Bool}
    {rs : List RecRuleH}
    (hcrec : CRecOK ws lim o (.recInfo v mI rP isK rs)) (htl : TailsIn ws o (.recInfo v mI rP isK rs))
    (hfa : FireAtW ws o) (hnwk : ¬ FireWalked ws o) (i : Nat) (hi : i < rs.length) :
    rs[i].fire = .plain := by
  have hk : KindAt ws lim o (.recInfo v mI rP isK rs) := hcrec.2.2.2.2
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := hk
  have tk : KTails ws o (.recInfo v mI rP isK rs) := htl.2.2.1
  simp only [KTails] at tk
  obtain ⟨tR, tF, -⟩ := tk
  have hR := k5 i hi
  obtain ⟨-, -, -, -, hF⟩ := hR
  have hT := tF i hi
  have hA := hfa k0 i (by simp only [rulesExtent]; omega)
  simp only [rulesExtent, fireExtent] at hA
  unfold InTile at tR hT
  unfold FireWalked at hnwk
  cases hf : rs[i].fire with
  | plain => rfl
  | levels lv =>
    rw [hf] at hF hT
    obtain ⟨h0', -⟩ := hF
    simp only [fireWords] at hT
    exact (hnwk ⟨by omega, by omega⟩).elim
  | nested lv ps =>
    rw [hf] at hF hT
    obtain ⟨h0', -⟩ := hF
    simp only [fireWords] at hT
    exact (hnwk ⟨by omega, by omega⟩).elim

/-- **Rule `i`'s handle words, as the arm's row names them.** -/
theorem rule_hs_old {ws : List (BitVec 64)} {o lim : Nat} {v : CValH} {mI rP : Nat} {isK : Bool}
    {rs : List RecRuleH}
    (hcrec : CRecOK ws lim o (.recInfo v mI rP isK rs))
    (h : 2 * pOf ws o + 4 * nOf ws o ≤ 2 * ws.length) (i : Nat) (hi : i < rs.length) (r : Rule)
    (hr0 : (rulesAt ws (pOf ws o) (nOf ws o))[i]? = some r) :
    r.ctor.toNat = rs[i].ctor ∧ r.rhs.toNat = rs[i].rhs := by
  have hk : KindAt ws lim o (.recInfo v mI rP isK rs) := hcrec.2.2.2.2
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := hk
  obtain ⟨-, h0, -, h2', -⟩ := k5 i hi
  have o0 : u32At ws (pOf ws o + 2 * i) 0 = r.ctor.toNat :=
    rule_old0 ws (pOf ws o) (nOf ws o) h i r hr0 0 (by omega) (pOf ws o + 2 * i) 0 (by omega)
  have o2 : u32At ws (pOf ws o + 2 * i + 1) 0 = r.rhs.toNat :=
    rule_old0 ws (pOf ws o) (nOf ws o) h i r hr0 2 (by omega) (pOf ws o + 2 * i + 1) 0 (by omega)
  rw [RecMem.fld_lo, o0] at h0
  rw [RecMem.fld_lo, o2] at h2'
  exact ⟨h0, h2'⟩

/-- **A rule's fire offset word is kept by a rules-only call.** -/
theorem fire_word_new0 (ws : List (BitVec 64)) (p n : Nat) (rs' : List Rule)
    (h : 2 * p + 4 * n ≤ 2 * ws.length) (hn : rs'.length = n)
    (hfo : rs'.map Rule.fire = (rulesAt ws p n).map Rule.fire) (i : Nat) (hi : i < n) :
    u32At (setHalves ws (2 * p) (rulesRun rs')) (p + 2 * i + 1) 1 = u32At ws (p + 2 * i + 1) 1 := by
  obtain ⟨-, hn0⟩ := rules_eq ws p n h
  obtain ⟨r, hr0⟩ : ∃ r, (rulesAt ws p n)[i]? = some r := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨r', hr1⟩ : ∃ r', rs'[i]? = some r' := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨-, -, -, n3⟩ := rule_new0 ws p n rs' h hn i r' hr1
  have o3 : u32At ws (p + 2 * i + 1) 1 = r.fire.toNat :=
    rule_old0 ws p n h i r hr0 3 (by omega) (p + 2 * i + 1) 1 (by omega)
  have hfo' : r'.fire = r.fire := by
    have := congrArg (·[i]?) hfo
    simp only [List.getElem?_map, hr0, hr1, Option.map_some, Option.some.injEq] at this
    exact this
  rw [n3, o3, hfo']

/-! ## For the region's split -/

omit [X86WP.XHost] in
theorem walked_iff (ws : List (BitVec 64)) (o : Nat) :
    FireWalked ws o ↔ (pOf ws o ≠ 0 ∧ pOf ws o + 2 * nOf ws o < o + crecSize ws o) := Iff.rfl

end ConLecheX86.Prove.Cap16.RecInv
