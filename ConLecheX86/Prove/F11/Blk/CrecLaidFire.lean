import ConLecheX86.Prove.F11.Blk.CrecDecode

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G2
open ConLecheX86.Prove.Env (CRecOK ListAt listWords crecSize c5Of kindOf)
open ConLecheX86.Prove.Env.Halves (halves join32)

namespace ConLecheX86.Prove.F11.Blk

namespace CrecLaidFire

open CrecDecode

theorem rec_img (x : CmE) (ar : Bool) (g : CmG) (hD : DescAtA ar x.b x.R x.W x.dw x.tb x.fv x.c) (hG : GOK x g)
    (ws : List (BitVec 64)) (o : Nat) (hroom : o + szOf x ar g ≤ ws.length) (hcap : ws.length < 2 ^ 32) :
    kindOf (crecImg x ar g ws o) o = kindB x ∧ crecSize (crecImg x ar g ws o) o = szOf x ar g ∧
    (kindB x = 6 →
      (crecImg x ar g ws o).getD (o + 4) 0 = pack (nRul x) (offA g o) ∧
      offA g o = o + 6 + lw2 (cntW g.lw) ∧
      szOf x ar g = 6 + lw2 (cntW g.lw) + (2 * nRul x + (if hasFire x then
        (nLev g + 3) / 2 + (if fireKind g = 1 then lw2 (nPin g) else 0) else 0)) ∧
      (∀ i, i < nRul x → (crecImg x ar g ws o).getD (offA g o + 2 * i + 1) 0 =
        pack ((g.rw.getD (2 * i + 1) 0#64).toNat % 2 ^ 32) (fireOff x g o)) ∧
      (hasFire x = true → SegW (crecImg x ar g ws o) (offA g o + 2 * nRul x) (join32 (fireOut g)) ∧
        Seg (crecImg x ar g ws o) (offA g o + 2 * nRul x) (fireOut g))) := by
  have hb := bounds_of x ar g hD hG
  have hlen := tailOut_length' x ar g o hb
  have h6 : 6 ≤ szOf x ar g := by have := szOf_ge x ar g; omega
  have hsz : o + szOf x ar g < 2 ^ 32 := by omega
  have hHl : (hdrOut x ar g o (szOf x ar g)).length = 6 := rfl
  obtain ⟨hL, hAg, hUp⟩ := img_frame ws _ _ o _ hHl hlen h6 hroom
  obtain ⟨hH, hW, hS⟩ := img_parts (ws.take o) (hdrOut x ar g o (szOf x ar g)) (ws.drop (o + szOf x ar g))
    (tailOut x ar g o) o (by rw [List.length_take]; omega) hHl (by omega)
  unfold crecImg
  generalize ws.take o ++ hdrOut x ar g o (szOf x ar g) ++ join32 (tailOut x ar g o) ++
    ws.drop (o + szOf x ar g) = ws' at hL hAg hUp hH hW hS ⊢
  obtain ⟨h0, _, _, _, h4, _⟩ := hdr_words hH
  have hw0 : (dwW x 0).toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  refine ⟨?_, ?_, fun hk => ?_⟩
  · unfold kindOf kindB; rw [h0, fld_pack hw0 (by omega)]; omega
  · unfold crecSize; rw [h0, fld_pack_hi hw0 (by omega)]
  · have hk4 : ¬ kindB x = 4 := by omega
    rw [ite_eq_right hk4, ite_eq_left hk] at h4
    unfold tailOut at hS hW
    rw [ite_eq_right hk4, ite_eq_left hk, List.append_assoc] at hS hW
    have e1 := listOut_length _ hb.1
    have hszv : szOf x ar g = 6 + lw2 (cntW g.lw) + (2 * nRul x + (if hasFire x then
        (nLev g + 3) / 2 + (if fireKind g = 1 then lw2 (nPin g) else 0) else 0)) := by
      unfold szOf; rw [ite_eq_right hk4, ite_eq_left hk]
    have hoA : offA g o = o + 6 + lw2 (cntW g.lw) := by unfold offA; rw [e1]; omega
    have hSW1 : SegW ws' (offA g o)
        (join32 (rulesOut g (nRul x) (fireOff x g o) ++ (if hasFire x then fireOut g else []))) :=
      SegJ.right hW (by rw [e1]; omega)
    have hRL : SegW ws' (offA g o) ((List.range (nRul x)).flatMap fun i =>
        [g.rw.getD (2 * i) 0#64, pack ((g.rw.getD (2 * i + 1) 0#64).toNat % 2 ^ 32) (fireOff x g o)]) := by
      have := SegJ.left hSW1 (by rw [rulesOut_length]; omega)
      unfold rulesOut at this; rwa [join32_halves] at this
    refine ⟨h4, hoA, hszv, fun i hi => ?_, fun hFi => ?_⟩
    · obtain ⟨-, hw1'⟩ := fm2_getD (fun i => g.rw.getD (2 * i) 0#64)
        (fun i => pack ((g.rw.getD (2 * i + 1) 0#64).toNat % 2 ^ 32) (fireOff x g o)) (nRul x) i hi
      rw [Nat.add_assoc, hRL (2 * i + 1) (by rw [fm2_length]; omega)]; exact hw1'
    · have h1 := SegJ.right hSW1 (by rw [rulesOut_length]; omega)
      have h2 := (hS.right (by rw [e1]; omega)).right (by rw [rulesOut_length]; omega)
      rw [rulesOut_length] at h1 h2
      simp only [hFi, ↓reduceIte] at h1 h2
      rw [show 4 * nRul x / 2 = 2 * nRul x by omega] at h1 h2
      exact ⟨h1, h2⟩

/-- The rules' count is a u32. -/
theorem nRul_lt (x : CmE) : nRul x < 2 ^ 32 := Nat.mod_lt _ (by decide)

theorem rec_ext {ws' : List (BitVec 64)} {x : CmE} {g : CmG} {o : Nat}
    (h4 : ws'.getD (o + 4) 0 = pack (nRul x) (offA g o)) (hoA : offA g o < 2 ^ 32) :
    ConLecheX86.Prove.Env.Laid.rulesExtent ws' o = (offA g o, 2 * nRul x) ∧
      ConLecheX86.Prove.Env.Laid.fireBase ws' o = offA g o + 2 * nRul x := by
  have e : ConLecheX86.Prove.Env.Laid.rulesExtent ws' o = (offA g o, 2 * nRul x) := by
    unfold ConLecheX86.Prove.Env.Laid.rulesExtent
    rw [h4, fld_pack_hi (nRul_lt x) hoA, fld_pack_lo (nRul_lt x) hoA]
  refine ⟨e, ?_⟩
  unfold ConLecheX86.Prove.Env.Laid.fireBase
  rw [e]

end CrecLaidFire

open CrecDecode CrecLaidFire

/-- **A REC rule's fire record is absent or the one by position** at the maker's image (`Laid.FireAtW`): every
rule's fire word is `fireOff`, which is 0 without a fire record and `offA + 2 nRules` with one. -/
theorem crec_fireAt (x : CmE) (ar : Bool) (g : CmG) (hD : DescAtA ar x.b x.R x.W x.dw x.tb x.fv x.c) (hG : GOK x g)
    (ws : List (BitVec 64)) (o : Nat) (hroom : o + szOf x ar g ≤ ws.length) (hcap : ws.length < 2 ^ 32) :
    ConLecheX86.Prove.Env.Laid.FireAtW (crecImg x ar g ws o) o := by
  obtain ⟨hk, -, hR⟩ := rec_img x ar g hD hG ws o hroom hcap
  intro h6 i hi
  rw [hk] at h6
  obtain ⟨h4, hoA, hszv, hrule, -⟩ := hR h6
  have hoA_lt : offA g o < 2 ^ 32 := by omega
  have hfo_lt : fireOff x g o < 2 ^ 32 := by unfold fireOff; split <;> omega
  obtain ⟨e, hfb⟩ := rec_ext h4 hoA_lt
  rw [e] at hi ⊢
  rw [ConLecheX86.Prove.Env.Laid.fireExtent_fst, hfb]
  dsimp only at hi ⊢
  rw [hrule i (by omega), fld_pack_hi (Nat.mod_lt _ (by decide)) hfo_lt]
  unfold fireOff
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem crec_fireNamed (x : CmE) (ar : Bool) (g : CmG) (hD : DescAtA ar x.b x.R x.W x.dw x.tb x.fv x.c)
    (hG : GOK x g) (ws : List (BitVec 64)) (o : Nat) (hroom : o + szOf x ar g ≤ ws.length)
    (hcap : ws.length < 2 ^ 32) (hfn : nRul x ≠ 0 ∨ dwW x 6 = 0#64) :
    ConLecheX86.Prove.Env.Laid.FireNamed (crecImg x ar g ws o) o := by
  obtain ⟨hk, hsz', hR⟩ := rec_img x ar g hD hG ws o hroom hcap
  intro h6 hWk
  rw [hk] at h6
  obtain ⟨h4, hoA, hszv, hrule, -⟩ := hR h6
  have hoA_lt : offA g o < 2 ^ 32 := by omega
  have hfo_lt : fireOff x g o < 2 ^ 32 := by unfold fireOff; split <;> omega
  obtain ⟨e, hfb⟩ := rec_ext h4 hoA_lt
  obtain ⟨-, hlt⟩ := hWk
  rw [hfb, hsz'] at hlt
  rw [hfb, e]
  dsimp only
  cases hF : hasFire x
  · simp only [hF, Bool.false_eq_true, ↓reduceIte] at hszv
    omega
  · have hnz : nRul x ≠ 0 := by
      rcases hfn with h | h
      · exact h
      · exact absurd h ((hasFire_iff x).1 hF)
    refine Or.inr (Or.inl ⟨0, by omega, ?_⟩)
    rw [hrule 0 (by omega), fld_pack_hi (Nat.mod_lt _ (by decide)) hfo_lt]
    unfold fireOff
    rw [hF]
    rfl

theorem crec_fireNamed_core (x : CmE) (ar : Bool) (g : CmG) (hD : DescAtA ar x.b x.R x.W x.dw x.tb x.fv x.c)
    (hG : GOK x g) (ws : List (BitVec 64)) (o : Nat) (hroom : o + szOf x ar g ≤ ws.length)
    (hcap : ws.length < 2 ^ 32) :
    kindOf (crecImg x ar g ws o) o = 6 → ConLecheX86.Prove.Env.Laid.FireWalked (crecImg x ar g ws o) o →
      (∃ i, i < (ConLecheX86.Prove.Env.Laid.rulesExtent (crecImg x ar g ws o) o).2 / 2 ∧
        fld ((crecImg x ar g ws o).getD
          ((ConLecheX86.Prove.Env.Laid.rulesExtent (crecImg x ar g ws o) o).1 + 2 * i + 1) 0) 32 32 =
          ConLecheX86.Prove.Env.Laid.fireBase (crecImg x ar g ws o) o) ∨
      (ConLecheX86.Prove.Env.Laid.rulesExtent (crecImg x ar g ws o) o).2 = 0 := by
  obtain ⟨hk, hsz', hR⟩ := rec_img x ar g hD hG ws o hroom hcap
  intro h6 hWk
  rw [hk] at h6
  obtain ⟨h4, hoA, hszv, hrule, -⟩ := hR h6
  have hoA_lt : offA g o < 2 ^ 32 := by omega
  have hfo_lt : fireOff x g o < 2 ^ 32 := by unfold fireOff; split <;> omega
  obtain ⟨e, hfb⟩ := rec_ext h4 hoA_lt
  obtain ⟨-, hlt⟩ := hWk
  rw [hfb, hsz'] at hlt
  rw [hfb, e]
  dsimp only
  by_cases hnz : nRul x = 0
  · exact Or.inr (by omega)
  · cases hF : hasFire x
    · simp only [hF, Bool.false_eq_true, ↓reduceIte] at hszv
      omega
    · refine Or.inl ⟨0, by omega, ?_⟩
      rw [hrule 0 (by omega), fld_pack_hi (Nat.mod_lt _ (by decide)) hfo_lt]
      unfold fireOff
      rw [hF]
      rfl

theorem crec_fireCopy (x : CmE) (ar : Bool) (g : CmG) (hD : DescAtA ar x.b x.R x.W x.dw x.tb x.fv x.c)
    (hG : GOK x g) (ws : List (BitVec 64)) (o : Nat) (hroom : o + szOf x ar g ≤ ws.length)
    (hcap : ws.length < 2 ^ 32) :
    ∀ cv mI rP isK rules, x.c = .recInfo cv mI rP isK rules → hasFire x = true →
      FireW g.fw x.fv ∧ (∀ rl ∈ rules, rl.fire = x.fv) ∧
        ConLecheX86.Prove.Env.FireAt (crecImg x ar g ws o) (o + szOf x ar g)
          (ConLecheX86.Prove.Env.Laid.fireBase (crecImg x ar g ws o) o) x.fv := by
  intro cv mI rP isK rules hc hFi
  have hDG := descA_G hD
  rw [hc] at hDG
  have hk6 := kindB_rec hDG.2.1
  obtain ⟨-, -, hR⟩ := rec_img x ar g hD hG ws o hroom hcap
  obtain ⟨h4, hoA, hszv, -, hFseg⟩ := hR hk6
  have hGr := hG
  unfold GOK at hGr
  rw [hc] at hGr
  obtain ⟨-, -, hF⟩ := hGr
  have hoA_lt : offA g o < 2 ^ 32 := by omega
  obtain ⟨-, hfb⟩ := rec_ext h4 hoA_lt
  rw [hfb]
  obtain ⟨hFW, hall⟩ := hF ((hasFire_iff x).1 hFi)
  obtain ⟨hFW1, hFS1⟩ := hFseg hFi
  simp only [hFi, ↓reduceIte] at hszv
  exact ⟨hFW, hall,
    fire_at g _ (o + szOf x ar g) (offA g o + 2 * nRul x) x.fv hFW (by omega) hFW1 hFS1 (by omega)⟩

theorem crec_ktails_fire (x : CmE) (ar : Bool) (g : CmG) (hD : DescAtA ar x.b x.R x.W x.dw x.tb x.fv x.c)
    (hG : GOK x g) (ws : List (BitVec 64)) (o : Nat) (hroom : o + szOf x ar g ≤ ws.length)
    (hcap : ws.length < 2 ^ 32) :
    ∀ cv mI rP isK rules, x.c = .recInfo cv mI rP isK rules →
      (∀ i (hi : i < rules.length),
        ConLecheX86.Prove.Env.Laid.InTile (crecImg x ar g ws o) o
          (fld ((crecImg x ar g ws o).getD (fld ((crecImg x ar g ws o).getD (o + 4) 0) 32 32 + 2 * i + 1) 0) 32 32)
          (ConLecheX86.Prove.Env.Laid.fireWords rules[i].fire)) ∧
      (ConLecheX86.Prove.Env.Laid.FireWalked (crecImg x ar g ws o) o →
        ConLecheX86.Prove.Env.Laid.InTile (crecImg x ar g ws o) o
          (ConLecheX86.Prove.Env.Laid.fireExtent (crecImg x ar g ws o) o).1
          (ConLecheX86.Prove.Env.Laid.fireExtent (crecImg x ar g ws o) o).2) := by
  intro cv mI rP isK rules hc
  have hDG := descA_G hD
  rw [hc] at hDG
  have hk6 := kindB_rec hDG.2.1
  obtain ⟨-, hsz', hR⟩ := rec_img x ar g hD hG ws o hroom hcap
  obtain ⟨h4, hoA, hszv, hrule, hFseg⟩ := hR hk6
  have hGr := hG
  unfold GOK at hGr
  rw [hc] at hGr
  obtain ⟨-, -, hF⟩ := hGr
  obtain ⟨_, _, _, _, _, _, _, _, hn, _, hfire⟩ := hDG
  have hnr : nRul x = rules.length := by unfold nRul; rw [← hn, fld_lo32]
  have hoA_lt : offA g o < 2 ^ 32 := by omega
  have hfo_lt : fireOff x g o < 2 ^ 32 := by unfold fireOff; split <;> omega
  obtain ⟨-, hfb⟩ := rec_ext h4 hoA_lt
  generalize crecImg x ar g ws o = ws' at h4 hrule hFseg hsz' hfb ⊢
  have hAt : ∀ hFi : hasFire x = true, ∃ f, FireW g.fw f ∧ (∀ rl ∈ rules, rl.fire = f) ∧
      ConLecheX86.Prove.Env.FireAt ws' (o + szOf x ar g) (offA g o + 2 * nRul x) f := by
    intro hFi
    obtain ⟨hFW, hall⟩ := hF ((hasFire_iff x).1 hFi)
    obtain ⟨hFW1, hFS1⟩ := hFseg hFi
    have hszv' := hszv
    simp only [hFi, ↓reduceIte] at hszv'
    exact ⟨x.fv, hFW, hall, fire_at g ws' (o + szOf x ar g) (offA g o + 2 * nRul x) x.fv hFW (by omega) hFW1 hFS1
      (by omega)⟩
  refine ⟨fun i hi => ?_, fun hWk => ?_⟩
  · rw [h4, fld_pack_hi (nRul_lt x) hoA_lt, hrule i (by omega), fld_pack_hi (Nat.mod_lt _ (by decide)) hfo_lt]
    unfold ConLecheX86.Prove.Env.Laid.InTile
    rw [hsz']
    cases hFi : hasFire x
    · have h6 : dwW x 6 = 0#64 := by
        refine Decidable.byContradiction fun h => ?_
        have := (hasFire_iff x).2 h
        rw [hFi] at this; exact Bool.false_ne_true this
      refine Or.inl ?_
      rcases hfire with ⟨_, hpl⟩ | ⟨f, hne, _, _⟩
      · rw [hpl _ (List.getElem_mem hi)]; rfl
      · exact absurd h6 hne
    · obtain ⟨f, hFW, hall, hFA⟩ := hAt hFi
      rw [hall _ (List.getElem_mem hi)]
      have hfo : fireOff x g o = offA g o + 2 * nRul x := by unfold fireOff; rw [hFi]; rfl
      rw [hfo]
      refine Or.inr (Or.inr ⟨by omega, ?_⟩)
      cases f with
      | plain => exact hFW.elim
      | levels lvls =>
        obtain ⟨_, hle, _⟩ := hFA
        simp only [ConLecheX86.Prove.Env.Laid.fireWords]
        omega
      | nested lvls pins =>
        obtain ⟨_, _, _, _, _, hLA⟩ := hFA
        have := hLA.1
        simp only [ConLecheX86.Prove.Env.Laid.fireWords]
        omega
  · obtain ⟨-, hlt⟩ := hWk
    rw [hfb, hsz'] at hlt
    unfold ConLecheX86.Prove.Env.Laid.InTile
    rw [ConLecheX86.Prove.Env.Laid.fireExtent_fst, hfb, hsz']
    cases hFi : hasFire x
    · simp only [hFi, Bool.false_eq_true, ↓reduceIte] at hszv
      omega
    · obtain ⟨f, hFW, -, hFA⟩ := hAt hFi
      refine Or.inr (Or.inr ⟨by omega, ?_⟩)
      cases f with
      | plain => exact hFW.elim
      | levels lvls =>
        obtain ⟨_, hle, hk2, hL, _⟩ := hFA
        have hfk : ConLecheX86.Prove.Env.Laid.fireKind ws' o = 2 := by
          unfold ConLecheX86.Prove.Env.Laid.fireKind; rw [hfb]; exact hk2
        have hfl : ConLecheX86.Prove.Env.Laid.fireLv ws' o = lvls.length := by
          unfold ConLecheX86.Prove.Env.Laid.fireLv; rw [hfb]; exact hL
        rw [ConLecheX86.Prove.Env.Laid.fireExtent_two hfk, hfl]
        omega
      | nested lvls pins =>
        obtain ⟨_, _, hk1, hL, _, hLA⟩ := hFA
        have hfk : ConLecheX86.Prove.Env.Laid.fireKind ws' o = 1 := by
          unfold ConLecheX86.Prove.Env.Laid.fireKind; rw [hfb]; exact hk1
        have hfl : ConLecheX86.Prove.Env.Laid.fireLv ws' o = lvls.length := by
          unfold ConLecheX86.Prove.Env.Laid.fireLv; rw [hfb]; exact hL
        have hfp : ConLecheX86.Prove.Env.Laid.firePin ws' o = offA g o + 2 * nRul x + 1 + (lvls.length + 1) / 2 := by
          unfold ConLecheX86.Prove.Env.Laid.firePin; rw [hfb, hfl]
        rw [ConLecheX86.Prove.Env.Laid.fireExtent_one hfk, hfp, hLA.2.1]
        have := hLA.1
        unfold listWords at this
        omega

theorem crec_fireAt_fv (x : CmE) (ar : Bool) (g : CmG) (hD : DescAtA ar x.b x.R x.W x.dw x.tb x.fv x.c)
    (hG : GOK x g) (ws : List (BitVec 64)) (o : Nat) (hroom : o + szOf x ar g ≤ ws.length)
    (hcap : ws.length < 2 ^ 32) :
    kindOf (crecImg x ar g ws o) o = 6 → ConLecheX86.Prove.Env.Laid.FireWalked (crecImg x ar g ws o) o →
      ConLecheX86.Prove.Env.FireAt (crecImg x ar g ws o) (o + szOf x ar g)
        (ConLecheX86.Prove.Env.Laid.fireBase (crecImg x ar g ws o) o) x.fv := by
  obtain ⟨hk, hsz', hR⟩ := rec_img x ar g hD hG ws o hroom hcap
  intro h6 hWk
  rw [hk] at h6
  have hDG := descA_G hD
  obtain ⟨h4, hoA, hszv, -, -⟩ := hR h6
  cases hc : x.c with
  | recInfo cv mI rP isK rules =>
    cases hF : hasFire x
    · have hoA_lt : offA g o < 2 ^ 32 := by omega
      obtain ⟨-, hfb⟩ := rec_ext h4 hoA_lt
      obtain ⟨-, hlt⟩ := hWk
      rw [hfb, hsz'] at hlt
      simp only [hF, Bool.false_eq_true, ↓reduceIte] at hszv
      omega
    · exact (crec_fireCopy x ar g hD hG ws o hroom hcap cv mI rP isK rules hc hF).2.2
  | indInfo cv caps =>
    rw [hc] at hDG
    have := kindB_ind hDG.2.1
    omega
  | ctorInfo cv nP nF T =>
    rw [hc] at hDG
    have := kindB_ctor hDG.2.1
    omega
  | axiomInfo cv => rw [hc] at hDG; exact hDG.elim
  | defnInfo cv v hn => rw [hc] at hDG; exact hDG.elim
  | thmInfo cv => rw [hc] at hDG; exact hDG.elim

end ConLecheX86.Prove.F11.Blk
