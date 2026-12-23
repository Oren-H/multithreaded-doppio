import ConLecheX86.Prove.F11.Blk.CrecSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G2
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecOK ListAt listWords crecSize c5Of kindOf tableAt
  tableWords AgreeBelow)
open ConLecheX86.Prove.Env.Halves (halves join32)

namespace ConLecheX86.Prove.F11.Blk

/-! ## The u32 cells of a word list -/

/-- Cell `j` of `halves ws`: word `j / 2`, its low (`j` even) or high (`j` odd) half. -/
theorem halves_getD_toNat (ws : List (BitVec 64)) (j : Nat) :
    ((halves ws).getD j 0#32).toNat = (ws.getD (j / 2) 0#64).toNat / 2 ^ (32 * (j % 2)) % 2 ^ 32 := by
  induction ws generalizing j with
  | nil => simp [halves]
  | cons w ws ih =>
    rcases j with _ | _ | j
    · simp [halves, BitVec.extractLsb'_toNat]
    · simp [halves, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    · have e1 : (j + 1 + 1) / 2 = j / 2 + 1 := by omega
      have e2 : (j + 1 + 1) % 2 = j % 2 := by omega
      simp only [halves, List.getD_cons_succ, e1, e2]
      exact ih j

/-- KCallees' `u32At` as a number. -/
theorem u32At_toNat (ws : List (BitVec 64)) (j : Nat) :
    (u32At ws j).toNat = (ws.getD (j / 2) 0#64).toNat / 2 ^ (32 * (j % 2)) % 2 ^ 32 := by
  unfold u32At
  split
  · next h => simp [h, lo32, BitVec.toNat_setWidth]
  · next h =>
    have h1 : j % 2 = 1 := by omega
    simp [h1, hi32, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- Cell `j` of `halves ws` is KCallees' `u32At ws j`. -/
theorem halves_getD_u32At (ws : List (BitVec 64)) (j : Nat) : (halves ws).getD j 0#32 = u32At ws j :=
  BitVec.eq_of_toNat_eq (by rw [halves_getD_toNat, u32At_toNat])

/-- Cell `2 p + m` of `halves ws` is the ENV view's `u32At ws p m`. -/
theorem halves_getD_envU32 (ws : List (BitVec 64)) (p m : Nat) :
    ((halves ws).getD (2 * p + m) 0#32).toNat = ConLecheX86.Prove.Env.u32At ws p m := by
  rw [halves_getD_toNat]
  have e1 : (2 * p + m) / 2 = p + m / 2 := by omega
  have e2 : (2 * p + m) % 2 = m % 2 := by omega
  rw [e1, e2]
  rfl

/-- The count of a counted list's words. -/
theorem cntW_of_lpsAt {hs : List Handle} {lw : List (BitVec 64)} (h : LpsAt hs lw) : cntW lw = hs.length := by
  unfold cntW
  rw [halves_getD_u32At]
  exact h.2.1

/-! ## The parts -/

section Parts

variable [XHost]

/-- **A `ListIn` list**: its words, read in `x.src`, with the copy's bound. -/
theorem list_part (x : CmE) {L : BitVec 64} {hs : List Handle} (h : ListIn x.b x.R x.W L hs)
    (ht : x.b.top ≤ x.b.bw.length) (hacc : x.b.acc ∧ ROAcc x.R ∧ WRAcc x.W) :
    ∃ lw, SrcWords x.src L lw ∧ cntW lw + 1 ≤ 2 * lw.length ∧ LpsAt hs lw := by
  obtain ⟨lw, hS, hL⟩ := srcWords_list x h ht hacc
  refine ⟨lw, hS, ?_, hL⟩
  rw [cntW_of_lpsAt hL, hL.1]
  omega

/-- **A `TableIn` table**: its words, read in `x.src`, with the copy's bound and `TabW`. -/
theorem tab_part (x : CmE) {T : BitVec 64} {c : CInfoH} {t : ProjTableH} (h : TableIn x.b x.R x.W T c t)
    (hacc : x.b.acc ∧ ROAcc x.R ∧ WRAcc x.W) :
    ∃ tw, SrcWords x.src T tw ∧ 4 + ((halves tw).getD 1 0#32).toNat ≤ 2 * tw.length ∧ TabW tw c t := by
  obtain ⟨tw, hR, hl, h0, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨tw, srcWords_run x hR hacc, ?_, hl, h0, h1, h2, h3, h4, h5, h6⟩
  have e : ((halves tw).getD (2 * 0 + 1) 0#32).toNat = t.numFields := by
    rw [halves_getD_envU32]; exact h1
  rw [show (1 : Nat) = 2 * 0 + 1 from rfl, e, hl]
  unfold tableWords
  omega

/-- **A `RulesIn` run**: its words, read in `x.src`, with the copy's bound and `RulesW`. -/
theorem rules_part (x : CmE) {A : BitVec 64} {rules : List RecRuleH} (h : RulesIn x.b x.R x.W A rules)
    (hacc : x.b.acc ∧ ROAcc x.R ∧ WRAcc x.W) :
    ∃ rw, SrcWords x.src A rw ∧ 2 * rules.length ≤ rw.length ∧ RulesW rw rules := by
  obtain ⟨rw, hR, hl, hi⟩ := h
  exact ⟨rw, srcWords_run x hR hacc, by omega, hl, hi⟩

/-- **A `FireIn` record**: its words, read in `x.src`, with the copy's bounds and `FireW`. -/
theorem fire_part (x : CmE) {F : BitVec 64} {f : RecRuleFireH} (h : FireIn x.b x.R x.W F f)
    (hacc : x.b.acc ∧ ROAcc x.R ∧ WRAcc x.W) :
    ∃ fw, SrcWords x.src F fw ∧ 2 + ((halves fw).getD 1 0#32).toNat ≤ 2 * fw.length ∧
      ((fw.getD 0 0#64).toNat % 256 = 1 →
        2 + rnd2 ((halves fw).getD 1 0#32).toNat +
          ((halves fw).getD (2 + rnd2 ((halves fw).getD 1 0#32).toNat) 0#32).toNat + 1 ≤ 2 * fw.length) ∧
      FireW fw f := by
  cases f with
  | plain => exact h.elim
  | levels lvls =>
    obtain ⟨fw, hR, hl, hk, hn, hv⟩ := h
    have e : ((halves fw).getD 1 0#32).toNat = lvls.length := by
      rw [show (1 : Nat) = 2 * 0 + 1 from rfl, halves_getD_envU32]; exact hn
    refine ⟨fw, srcWords_run x hR hacc, ?_, ?_, hl, hk, hn, hv⟩
    · rw [e, hl]; omega
    · intro h1
      have : (fw.getD 0 0#64).toNat % 256 = 2 := by
        simpa [ConLecheX86.Prove.Store.fld] using hk
      omega
  | nested lvls pins =>
    obtain ⟨fw, hR, hl, hk, hn, hv, hP⟩ := h
    have e : ((halves fw).getD 1 0#32).toNat = lvls.length := by
      rw [show (1 : Nat) = 2 * 0 + 1 from rfl, halves_getD_envU32]; exact hn
    refine ⟨fw, srcWords_run x hR hacc, ?_, ?_, hl, hk, hn, hv, hP⟩
    · rw [e, hl]; omega
    · intro _
      rw [e]
      have e2 : 2 + rnd2 lvls.length = 2 * (1 + (lvls.length + 1) / 2) + 0 := by unfold rnd2; omega
      have ep : ((halves fw).getD (2 * (1 + (lvls.length + 1) / 2) + 0) 0#32).toNat = pins.length := by
        rw [halves_getD_envU32]; exact hP.2.1
      rw [e2, ep, hl]
      have := hP.1
      unfold listWords at this ⊢
      omega

end Parts

/-! ## The kind byte -/

theorem indFlagBits_mod (fl : Option ConLeche.IndFlags) : indFlagBits fl % 256 = 0 := by
  cases fl with
  | none => rfl
  | some f => simp only [indFlagBits]; omega

/-! ## The theorem -/

theorem src_of_desc' [XHost] (x : CmE) (ar : Bool) (hD : DescAtA ar x.b x.R x.W x.dw x.tb x.fv x.c)
    (ht : x.b.top ≤ x.b.bw.length) (hacc : RdOK x.D (8 * x.dw.length) ∧ x.b.acc ∧ ROAcc x.R ∧ WRAcc x.W) :
    ∃ g : CmG, SrcOK x ar g ∧ GOK x g := by
  have hdw := srcWords_dw x hacc.1
  have hacc3 := hacc.2
  have hG : DescAtG x.b x.R x.W x.dw x.c := by
    cases ar
    · exact hD.1.1
    · exact hD.1.1
  cases hc : x.c with
  | axiomInfo cv => rw [hc] at hG; exact hG.elim
  | defnInfo cv v hn => rw [hc] at hG; exact hG.elim
  | thmInfo cv => rw [hc] at hG; exact hG.elim
  | indInfo cv caps =>
    rw [hc] at hG
    obtain ⟨hlen, h0, -, -, hL, -, -, -, hA, hC⟩ := hG
    obtain ⟨lw, hlS, hlB, hlL⟩ := list_part x hL ht hacc3
    obtain ⟨aw, haS, haB, haL⟩ := list_part x hA ht hacc3
    obtain ⟨cw, hcS, hcB, hcL⟩ := list_part x hC ht hacc3
    have hk : kindB x = 4 := by
      unfold kindB dwW
      rw [h0]
      have := indFlagBits_mod caps.flags
      omega
    have htab : ∃ tw : List (BitVec 64),
        (hasTab x ar = true → SrcWords x.src (dwW x 6) tw ∧ 4 + ((halves tw).getD 1 0#32).toNat ≤ 2 * tw.length) ∧
        (match x.tb with
         | some t => TabW tw x.c t
         | none => True) := by
      cases ar with
      | false =>
        refine ⟨[], fun h => by simp [hasTab] at h, ?_⟩
        rw [hD.1.2]
        trivial
      | true =>
        have h2 := hD.1.2
        rw [hc] at h2
        cases htb : x.tb with
        | none =>
          rw [htb] at h2
          simp only at h2
          refine ⟨[], fun h => ?_, trivial⟩
          unfold hasTab at h
          rw [show dwW x 6 = 0#64 from h2] at h
          simp at h
        | some t =>
          rw [htb] at h2
          simp only at h2
          obtain ⟨tw, hS, hB, hW⟩ := tab_part x h2.2 hacc3
          refine ⟨tw, fun _ => ⟨hS, hB⟩, ?_⟩
          rw [hc]
          exact hW
    obtain ⟨tw, htS, htG⟩ := htab
    refine ⟨⟨lw, aw, cw, tw, [], []⟩, ⟨hdw, hlen, hlS, hlB, fun _ => ⟨haS, haB, hcS, hcB, htS⟩, fun h => ?_⟩, ?_⟩
    · rw [hk] at h; exact absurd h (by decide)
    · unfold GOK
      rw [hc] at htG ⊢
      exact ⟨hlL, haL, hcL, htG⟩
  | ctorInfo cv nP nF T =>
    rw [hc] at hG
    obtain ⟨hlen, h0, -, -, hL, -⟩ := hG
    obtain ⟨lw, hlS, hlB, hlL⟩ := list_part x hL ht hacc3
    have hk : kindB x = 5 := by
      unfold kindB dwW
      rw [h0]
      rfl
    refine ⟨⟨lw, [], [], [], [], []⟩, ⟨hdw, hlen, hlS, hlB, fun h => ?_, fun h => ?_⟩, ?_⟩
    · rw [hk] at h; exact absurd h (by decide)
    · rw [hk] at h; exact absurd h (by decide)
    · unfold GOK
      rw [hc]
      exact ⟨hlL, trivial⟩
  | recInfo cv mI rP isK rules =>
    rw [hc] at hG
    obtain ⟨hlen, h0, -, -, hL, -, -, -, h5, hRu, -⟩ := hG
    have hFE : FireE x.b x.R x.W x.dw x.fv x.c := by cases ar <;> exact hD.2
    rw [hc] at hFE
    obtain ⟨hfd, hall⟩ := hFE
    obtain ⟨lw, hlS, hlB, hlL⟩ := list_part x hL ht hacc3
    have hk : kindB x = 6 := by
      unfold kindB dwW
      rw [h0]
      omega
    have hn : nRul x = rules.length := by
      unfold nRul dwW
      simpa [ConLecheX86.Prove.Store.fld] using h5
    have hrw : ∃ rw : List (BitVec 64), 0 < rules.length →
        SrcWords x.src (dwW x 4) rw ∧ 2 * rules.length ≤ rw.length ∧ RulesW rw rules := by
      by_cases hr : 0 < rules.length
      · obtain ⟨rw, a, b, c⟩ := rules_part x (hRu hr) hacc3
        exact ⟨rw, fun _ => ⟨a, b, c⟩⟩
      · exact ⟨[], fun h => absurd h hr⟩
    have hfw : ∃ fw : List (BitVec 64), dwW x 6 ≠ 0#64 →
        SrcWords x.src (dwW x 6) fw ∧ 2 + ((halves fw).getD 1 0#32).toNat ≤ 2 * fw.length ∧
        ((fw.getD 0 0#64).toNat % 256 = 1 →
          2 + rnd2 ((halves fw).getD 1 0#32).toNat +
            ((halves fw).getD (2 + rnd2 ((halves fw).getD 1 0#32).toNat) 0#32).toNat + 1 ≤ 2 * fw.length) ∧
        FireW fw x.fv ∧ ∀ rl ∈ rules, rl.fire = x.fv := by
      rcases hfd with ⟨h6, -⟩ | ⟨h6, hFi⟩
      · exact ⟨[], fun h => absurd h6 h⟩
      · obtain ⟨fw, a, b, c, d⟩ := fire_part x hFi hacc3
        exact ⟨fw, fun _ => ⟨a, b, c, d, hall⟩⟩
    obtain ⟨rw, hrw⟩ := hrw
    obtain ⟨fw, hfw⟩ := hfw
    refine ⟨⟨lw, [], [], [], rw, fw⟩,
      ⟨hdw, hlen, hlS, hlB, fun h => ?_, fun _ => ⟨fun h => ?_, fun h => ?_⟩⟩, ?_⟩
    · rw [hk] at h; exact absurd h (by decide)
    · rw [hn] at h ⊢
      obtain ⟨a, b, -⟩ := hrw h
      exact ⟨a, b⟩
    · have h6 : dwW x 6 ≠ 0#64 := by simpa [hasFire] using h
      obtain ⟨a, b, c, -⟩ := hfw h6
      exact ⟨a, b, c⟩
    · unfold GOK
      rw [hc]
      exact ⟨hlL, fun h => (hrw h).2.2, fun h6 => (hfw h6).2.2.2⟩

end ConLecheX86.Prove.F11.Blk
