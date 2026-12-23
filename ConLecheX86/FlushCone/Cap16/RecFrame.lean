import ConLecheX86.FlushCone.Cap16.PromoteMach

open Kraken.X64

set_option linter.unusedVariables false

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Env
open ConLecheX86.Prove.Store (fld StoreImg)

namespace ConLecheX86.Prove.Cap16.EnvFrame

/-! ## The words a kind part reads -/

def InRun (p n q : Nat) : Prop := p ≤ q ∧ q < p + n

def KRuns (ws : List (BitVec 64)) (o : Nat) : CInfoH → Nat → Prop
  | .indInfo _ caps, q => InRun (fld (ws.getD (o + 4) 0) 0 32) (listWords caps.all.length) q ∨
      InRun (fld (ws.getD (o + 4) 0) 32 32) (listWords caps.ctors.length) q ∨
      (c5Of ws o ≠ 0 ∧ InRun (c5Of ws o) (tableWords (fld (ws.getD (c5Of ws o) 0) 32 32)) q)
  | .recInfo _ _ _ _ rules, q => InRun (fld (ws.getD (o + 4) 0) 32 32) (2 * rules.length) q ∨
      (∃ i, ∃ (hi : i < rules.length),
        InRun (fld (ws.getD (fld (ws.getD (o + 4) 0) 32 32 + 2 * i + 1) 0) 32 32) (fireWords rules[i].fire) q) ∨
      (fld (ws.getD (o + 4) 0) 32 32 ≠ 0 ∧ InRun (fireExtent ws o).1 (fireExtent ws o).2 q)
  | _, _ => False

structure KAgree (ws ws' : List (BitVec 64)) (o : Nat) (c : CInfoH) : Prop where
  w0 : ws'.getD o 0 = ws.getD o 0
  w2hi : fld (ws'.getD (o + 2) 0) 32 32 = fld (ws.getD (o + 2) 0) 32 32
  w3 : ws'.getD (o + 3) 0 = ws.getD (o + 3) 0
  w4 : ws'.getD (o + 4) 0 = ws.getD (o + 4) 0
  w5 : ws'.getD (o + 5) 0 = ws.getD (o + 5) 0
  runs : ∀ q, KRuns ws o c q → ws'.getD q 0 = ws.getD q 0

theorem KAgree.run {ws ws' : List (BitVec 64)} {o : Nat} {c : CInfoH} (ka : KAgree ws ws' o c)
    {p n : Nat} (hin : ∀ q, InRun p n q → KRuns ws o c q) : WAgree ws ws' p (p + n) :=
  fun q h1 h2 => ka.runs q (hin q ⟨h1, h2⟩)

theorem KAgree.size_eq {ws ws' : List (BitVec 64)} {o : Nat} {c : CInfoH} (ka : KAgree ws ws' o c) :
    crecSize ws' o = crecSize ws o := by
  unfold crecSize; rw [ka.w0]

theorem KAgree.kind_eq {ws ws' : List (BitVec 64)} {o : Nat} {c : CInfoH} (ka : KAgree ws ws' o c) :
    kindOf ws' o = kindOf ws o := by
  unfold kindOf; rw [ka.w0]

theorem KAgree.c5_eq {ws ws' : List (BitVec 64)} {o : Nat} {c : CInfoH} (ka : KAgree ws ws' o c) :
    c5Of ws' o = c5Of ws o := by
  unfold c5Of; rw [ka.w5]

theorem KAgree.rules_eq {ws ws' : List (BitVec 64)} {o : Nat} {c : CInfoH} (ka : KAgree ws ws' o c) :
    rulesExtent ws' o = rulesExtent ws o := by
  simp only [EnvFrame.rulesExtent, ka.w4]

theorem KAgree.fireBase_eq {ws ws' : List (BitVec 64)} {o : Nat} {c : CInfoH} (ka : KAgree ws ws' o c) :
    fireBase ws' o = fireBase ws o := by
  simp only [EnvFrame.fireBase, ka.rules_eq]

theorem KAgree.fireWalked_iff {ws ws' : List (BitVec 64)} {o : Nat} {c : CInfoH} (ka : KAgree ws ws' o c) :
    FireWalked ws' o ↔ FireWalked ws o := by
  unfold FireWalked; rw [ka.w4, ka.fireBase_eq, ka.size_eq]

/-! ## The kind's facts carry over -/

theorem KAgree.fire_parts {ws ws' : List (BitVec 64)} {o : Nat} {v : CValH} {mI rP : Nat} {isK : Bool}
    {rules : List RecRuleH} (ka : KAgree ws ws' o (.recInfo v mI rP isK rules))
    (hne : fld (ws.getD (o + 4) 0) 32 32 ≠ 0) :
    fireLv ws' o = fireLv ws o ∧ firePin ws' o = firePin ws o ∧ fireKind ws' o = fireKind ws o ∧
      (fireKind ws o = 1 → u32At ws' (firePin ws o) 0 = u32At ws (firePin ws o) 0) :=
  fire_parts_of ka.fireBase_eq (fun q h1 h2 => ka.runs q (Or.inr (Or.inr ⟨hne, h1, h2⟩)))

theorem KAgree.fireExtent_eq {ws ws' : List (BitVec 64)} {o : Nat} {v : CValH} {mI rP : Nat} {isK : Bool}
    {rules : List RecRuleH} (ka : KAgree ws ws' o (.recInfo v mI rP isK rules))
    (hne : fld (ws.getD (o + 4) 0) 32 32 ≠ 0) : fireExtent ws' o = fireExtent ws o :=
  fireExtent_of ka.fireBase_eq (fun q h1 h2 => ka.runs q (Or.inr (Or.inr ⟨hne, h1, h2⟩)))

/-- **The kind's own fields read the same.** -/
theorem KindAt.kframe {ws ws' : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hk : KindAt ws lim o c)
    (ka : KAgree ws ws' o c) : KindAt ws' lim o c := by
  have w0 := ka.w0
  have w3 := ka.w3
  have w4 := ka.w4
  cases c with
  | axiomInfo v => simp only [KindAt] at hk ⊢; rw [w0]; exact hk
  | defnInfo v x hint =>
    simp only [KindAt] at hk ⊢
    obtain ⟨h1, h2, h3⟩ := hk
    refine ⟨by rw [w0]; exact h1, by rw [ka.w2hi]; exact h2, ?_⟩
    rw [w0, w3]; exact h3
  | thmInfo v => simp only [KindAt] at hk ⊢; rw [w0]; exact hk
  | indInfo v caps =>
    simp only [KindAt] at hk ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6', h7, h8⟩ := hk
    rw [w0, w3, w4]
    exact ⟨h1, h2, h3, h4, h5, h6',
      ListAt.frame h7 (ka.run (fun q hq => Or.inl hq)),
      ListAt.frame h8 (ka.run (fun q hq => Or.inr (Or.inl hq)))⟩
  | ctorInfo v nP nF T =>
    simp only [KindAt] at hk ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hk
    rw [w0, ka.w2hi, w3]; exact ⟨h1, h2, h3, h4⟩
  | recInfo v mI rP isK rules =>
    simp only [KindAt] at hk ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6'⟩ := hk
    rw [w0, w3, w4]
    refine ⟨h1, h2, h3, h4, h5, fun i hi => ?_⟩
    have hrr : WAgree ws ws' (fld (ws.getD (o + 4) 0) 32 32 + 2 * i)
        (fld (ws.getD (o + 4) 0) 32 32 + 2 * i + 2) :=
      fun q q1 q2 => ka.runs q (Or.inl ⟨by omega, by omega⟩)
    exact RuleAt.frame (h6' i hi) hrr (ka.run (fun q hq => Or.inr (Or.inl ⟨i, hi, hq⟩)))

/-- **The kind's runs stay in the tile.** `hsz`: the size word is the same (`KAgree.size`). -/
theorem KTails.kframe {ws ws' : List (BitVec 64)} {o : Nat} {c : CInfoH} (kt : KTails ws o c)
    (ka : KAgree ws ws' o c) : KTails ws' o c := by
  have hs := ka.size_eq
  have iT : ∀ p n, InTile ws o p n → InTile ws' o p n := fun p n h => by unfold InTile at h ⊢; rw [hs]; exact h
  cases c with
  | indInfo v caps =>
    simp only [KTails] at kt ⊢
    rw [ka.w4, ka.c5_eq]
    refine ⟨iT _ _ kt.1, iT _ _ kt.2.1, fun hne => ?_⟩
    have hin := kt.2.2 hne
    have wc : ws'.getD (c5Of ws o) 0 = ws.getD (c5Of ws o) 0 :=
      ka.runs _ (Or.inr (Or.inr ⟨hne, Nat.le_refl _, by unfold tableWords; omega⟩))
    rw [wc]; exact iT _ _ hin
  | recInfo v mI rP isK rules =>
    simp only [KTails] at kt ⊢
    rw [ka.w4]
    refine ⟨iT _ _ kt.1, fun i hi => ?_, fun hw => ?_, fun hne => ?_⟩
    · have wr : ws'.getD (fld (ws.getD (o + 4) 0) 32 32 + 2 * i + 1) 0 =
          ws.getD (fld (ws.getD (o + 4) 0) 32 32 + 2 * i + 1) 0 :=
        ka.runs _ (Or.inl ⟨by omega, by omega⟩)
      rw [wr]; exact iT _ _ (kt.2.1 i hi)
    · have hw0 : FireWalked ws o := ka.fireWalked_iff.mp hw
      rw [ka.fireExtent_eq hw0.1]
      exact iT _ _ (kt.2.2.1 hw0)
    · rw [hs]; exact kt.2.2.2 hne
  | axiomInfo v => trivial
  | defnInfo v x hint => trivial
  | thmInfo v => trivial
  | ctorInfo v nP nF T => trivial

/-- **A rule's fire offset word reads the same.** -/
theorem KAgree.rule_word {ws ws' : List (BitVec 64)} {lim o i : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (ka : KAgree ws ws' o c) (h6 : kindOf ws o = 6) (hi : i < (rulesExtent ws o).2 / 2) :
    ws'.getD ((rulesExtent ws o).1 + 2 * i + 1) 0 = ws.getD ((rulesExtent ws o).1 + 2 * i + 1) 0 := by
  have hk := hc.2.2.2.2
  unfold kindOf at h6
  cases c with
  | recInfo v mI rP isK rules =>
    simp only [KindAt] at hk
    have hlen := hk.2.2.2.2.1
    simp only [EnvFrame.rulesExtent] at hi ⊢
    exact ka.runs _ (Or.inl ⟨by omega, by omega⟩)
  | axiomInfo v => exfalso; simp only [KindAt] at hk; omega
  | defnInfo v w hint => exfalso; simp only [KindAt] at hk; have := hk.1; omega
  | thmInfo v => exfalso; simp only [KindAt] at hk; omega
  | indInfo v caps => exfalso; simp only [KindAt] at hk; have := hk.1; omega
  | ctorInfo v nP nF T => exfalso; simp only [KindAt] at hk; have := hk.1; omega

/-- A record whose kind byte is 6 is a REC. -/
theorem rec_of_kind {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hk : KindAt ws lim o c)
    (h6 : kindOf ws o = 6) : ∃ v mI rP isK rules, c = .recInfo v mI rP isK rules := by
  unfold kindOf at h6
  cases c with
  | recInfo v mI rP isK rules => exact ⟨v, mI, rP, isK, rules, rfl⟩
  | axiomInfo v => simp only [KindAt] at hk; omega
  | defnInfo v x hint => simp only [KindAt] at hk; omega
  | thmInfo v => simp only [KindAt] at hk; omega
  | indInfo v caps => simp only [KindAt] at hk; omega
  | ctorInfo v nP nF T => simp only [KindAt] at hk; omega

theorem FireAtW.kframe {ws ws' : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (h : FireAtW ws o)
    (hc : CRecOK ws lim o c) (ka : KAgree ws ws' o c) : FireAtW ws' o := by
  have hre := ka.rules_eq
  have hfe : (fireExtent ws' o).1 = (fireExtent ws o).1 := ka.fireBase_eq
  intro h6' i hi
  rw [ka.kind_eq] at h6'
  rw [hre] at hi ⊢
  rw [hfe, ka.rule_word hc h6' hi]
  exact h h6' i hi

theorem FireLive.kframe {ws ws' : List (BitVec 64)} {lim o sb : Nat} {src : Store} {c : CInfoH}
    (h : FireLive ws sb src o) (hc : CRecOK ws lim o c) (ka : KAgree ws ws' o c) :
    FireLive ws' sb src o := by
  intro h6' hw'
  rw [ka.kind_eq] at h6'
  have hw : FireWalked ws o := ka.fireWalked_iff.mp hw'
  obtain ⟨v, mI, rP, isK, rules, rfl⟩ := rec_of_kind hc.2.2.2.2 h6'
  have hne' : fld (ws.getD (o + 4) 0) 32 32 ≠ 0 := hw.1
  obtain ⟨hl, hp, -, hu0⟩ := ka.fire_parts hne'
  have hb := ka.fireBase_eq
  have key : ∀ q, (fireExtent ws o).1 ≤ q → q < (fireExtent ws o).1 + (fireExtent ws o).2 →
      ws'.getD q 0 = ws.getD q 0 :=
    fun q h1 h2 => ka.runs q (Or.inr (Or.inr ⟨hne', h1, h2⟩))
  have hpos := fireExtent_pos ws o
  have he1 : (fireExtent ws o).1 = fireBase ws o := rfl
  have hpin : firePin ws o = fireBase ws o + 1 + (fireLv ws o + 1) / 2 := rfl
  have hu : ∀ p m, fireBase ws o ≤ p + m / 2 → p + m / 2 < fireBase ws o + (fireExtent ws o).2 →
      u32At ws' p m = u32At ws p m := by
    intro p m h1 h2; unfold u32At; rw [key (p + m / 2) (by omega) (by omega)]
  have hf0 : ws'.getD (fireBase ws o) 0 = ws.getD (fireBase ws o) 0 := key _ (by omega) (by omega)
  obtain ⟨hA, hB⟩ := h h6' hw
  rw [hb, hl, hp, hf0]
  refine ⟨fun hkb i hi hge => ?_, fun hkb i hi hge => ?_⟩
  · have hx := fireExtent_lv (ews := ws) (o := o) hkb
    rw [hu (fireBase ws o + 1) i (by omega) (by omega)] at hge ⊢; exact hA hkb i hi hge
  · have hx := fireExtent_one (ews := ws) (o := o) hkb
    rw [hu0 hkb] at hi
    rw [hu (firePin ws o) (i + 1) (by omega) (by omega)] at hge ⊢; exact hB hkb i hi hge

/-! ## Where `KAgree` comes from -/

/-- **The kind runs lie at word 0 or past the header** (`KTails`' `InTile`s). -/
theorem kRuns_out {ws : List (BitVec 64)} {o : Nat} {c : CInfoH} (ht : TailsIn ws o c) {q : Nat}
    (hq : KRuns ws o c q) : q = 0 ∨ o + 6 ≤ q := by
  have kt := ht.2.2.1
  have pl : ∀ {p n}, InTile ws o p n → InRun p n q → q = 0 ∨ o + 6 ≤ q := by
    intro p n hin hr
    obtain ⟨r1, r2⟩ := hr
    rcases hin with h | ⟨hp, hn⟩ | ⟨hp, hn⟩ <;> omega
  cases c with
  | indInfo v caps =>
    simp only [KTails] at kt
    simp only [KRuns] at hq
    rcases hq with hq | hq | ⟨hne, hq⟩
    · exact pl kt.1 hq
    · exact pl kt.2.1 hq
    · exact pl (kt.2.2 hne) hq
  | recInfo v mI rP isK rules =>
    simp only [KTails] at kt
    simp only [KRuns] at hq
    rcases hq with hq | ⟨i, hi, hq⟩ | ⟨hne, hq⟩
    · exact pl kt.1 hq
    · exact pl (kt.2.1 i hi) hq
    · by_cases hw : FireWalked ws o
      · exact pl (kt.2.2.1 hw) hq
      ·
        right
        have h6 : 6 ≤ crecSize ws o := ht.1
        have hb : o + crecSize ws o ≤ fireBase ws o := by unfold FireWalked at hw; omega
        have he1 : (fireExtent ws o).1 = fireBase ws o := rfl
        obtain ⟨r1, -⟩ := hq
        omega
  | axiomInfo v => simp only [KRuns] at hq
  | defnInfo v x hint => simp only [KRuns] at hq
  | thmInfo v => simp only [KRuns] at hq
  | ctorInfo v nP nF T => simp only [KRuns] at hq

theorem tailRuns_kframe {ws ws' : List (BitVec 64)} {o : Nat} {c : CInfoH} (ka : KAgree ws ws' o c)
    (w1 : fld (ws'.getD (o + 1) 0) 32 32 = fld (ws.getD (o + 1) 0) 32 32) :
    tailRuns ws' o c = tailRuns ws o c := by
  cases c with
  | indInfo v caps =>
    have wt : (if c5Of ws o = 0 then 0 else tableWords (fld (ws'.getD (c5Of ws o) 0) 32 32)) =
        (if c5Of ws o = 0 then 0 else tableWords (fld (ws.getD (c5Of ws o) 0) 32 32)) := by
      by_cases h5 : c5Of ws o = 0
      · rw [if_pos h5, if_pos h5]
      · rw [if_neg h5, if_neg h5,
          ka.runs (c5Of ws o) (Or.inr (Or.inr ⟨h5, Nat.le_refl _, by unfold tableWords; omega⟩))]
    unfold tailRuns
    rw [w1, ka.w4, ka.c5_eq, wt]
  | recInfo v mI rP isK rules =>
    have wf : (if FireWalked ws' o then (⟨(fireExtent ws' o).1, (fireExtent ws' o).2, true⟩ : TRun)
          else ⟨0, 0, false⟩) =
        (if FireWalked ws o then (⟨(fireExtent ws o).1, (fireExtent ws o).2, true⟩ : TRun)
          else ⟨0, 0, false⟩) := by
      by_cases hw : FireWalked ws o
      · rw [if_pos (ka.fireWalked_iff.mpr hw), if_pos hw, ka.fireExtent_eq hw.1]
      · rw [if_neg (fun h => hw (ka.fireWalked_iff.mp h)), if_neg hw]
    unfold tailRuns
    rw [w1, ka.w4, wf]
  | axiomInfo v => unfold tailRuns; rw [w1]
  | defnInfo v x hint => unfold tailRuns; rw [w1]
  | thmInfo v => unfold tailRuns; rw [w1]
  | ctorInfo v nP nF T => unfold tailRuns; rw [w1]

/-- **A write that misses the header words 0, 3, 4, 5, the high half of word 2 and every kind run.** -/
theorem KAgree.of_out {ws ws' : List (BitVec 64)} {o : Nat} {c : CInfoH}
    (w0 : ws'.getD o 0 = ws.getD o 0) (w2hi : fld (ws'.getD (o + 2) 0) 32 32 = fld (ws.getD (o + 2) 0) 32 32)
    (w3 : ws'.getD (o + 3) 0 = ws.getD (o + 3) 0) (w4 : ws'.getD (o + 4) 0 = ws.getD (o + 4) 0)
    (w5 : ws'.getD (o + 5) 0 = ws.getD (o + 5) 0)
    (hr : ∀ q, KRuns ws o c q → ws'.getD q 0 = ws.getD q 0) : KAgree ws ws' o c :=
  ⟨w0, w2hi, w3, w4, w5, hr⟩

end ConLecheX86.Prove.Cap16.EnvFrame
