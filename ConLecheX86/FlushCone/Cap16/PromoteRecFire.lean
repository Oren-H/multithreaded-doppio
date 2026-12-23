import ConLecheX86.FlushCone.Cap16.PromoteRecFireStmt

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

/-! ## The fire record by position, in the words the text reads -/

theorem fireAt_len (ws : List (BitVec 64)) (f : Nat) (h : 2 * f + 2 ≤ (halves ws).length)
    (hk : fld (ws.getD f 0) 0 8 = 1) :
    (fireAt ws f).2.2 = 2 + (fireLev ws f + padLen (fireLev ws f) + 1 + u32At ws (firePinW ws f) 0) :=
  fireAt_ext_one ws f h hk

theorem fireAt_lev_room (ws : List (BitVec 64)) (f : Nat) (h : 2 * f + 2 ≤ (halves ws).length)
    (hk : fld (ws.getD f 0) 0 8 = 1 ∨ fld (ws.getD f 0) 0 8 = 2) :
    2 + fireLev ws f ≤ (fireAt ws f).2.2 := by
  rcases hk with hk | hk
  · rw [fireAt_ext_one ws f h hk]; omega
  · rw [fireAt_ext_two ws f h hk]; omega

theorem fireLv_eq (ws : List (BitVec 64)) (o : Nat) :
    fireLv ws o = u32At ws (pOf ws o + 2 * nOf ws o) 1 := RecMem.fld_hi ws _

theorem firePin_eq (ws : List (BitVec 64)) (o : Nat) :
    firePin ws o = firePinW ws (pOf ws o + 2 * nOf ws o) := by
  have e3 : fireBase ws o = pOf ws o + 2 * nOf ws o := rfl
  show fireBase ws o + 1 + (fireLv ws o + 1) / 2 =
    pOf ws o + 2 * nOf ws o + 1 + (u32At ws (pOf ws o + 2 * nOf ws o) 1 + 1) / 2
  rw [fireLv_eq, e3]

/-- **`fireExtent` in the words the text reads**, by the kind byte. -/
theorem fireExt_eq (ws : List (BitVec 64)) (o : Nat) :
    (fireExtent ws o).1 = pOf ws o + 2 * nOf ws o ∧
    (fireExtent ws o).2 =
      if fld (ws.getD (pOf ws o + 2 * nOf ws o) 0) 0 8 = 1 then
        1 + (u32At ws (pOf ws o + 2 * nOf ws o) 1 + 1) / 2 +
          (u32At ws (firePinW ws (pOf ws o + 2 * nOf ws o)) 0 + 2) / 2
      else if fld (ws.getD (pOf ws o + 2 * nOf ws o) 0) 0 8 = 2 then
        1 + (u32At ws (pOf ws o + 2 * nOf ws o) 1 + 1) / 2
      else 1 := by
  refine ⟨rfl, ?_⟩
  have e3 : fireBase ws o = pOf ws o + 2 * nOf ws o := rfl
  have hkd : fireKind ws o = fld (ws.getD (pOf ws o + 2 * nOf ws o) 0) 0 8 := rfl
  by_cases h1 : fld (ws.getD (pOf ws o + 2 * nOf ws o) 0) 0 8 = 1
  · rw [if_pos h1, fireExtent_one (by rw [hkd]; exact h1), firePin_eq]
    have e4 : firePinW ws (pOf ws o + 2 * nOf ws o) =
        pOf ws o + 2 * nOf ws o + 1 + (u32At ws (pOf ws o + 2 * nOf ws o) 1 + 1) / 2 := rfl
    omega
  · rw [if_neg h1]
    by_cases h2 : fld (ws.getD (pOf ws o + 2 * nOf ws o) 0) 0 8 = 2
    · rw [if_pos h2, fireExtent_two (by rw [hkd]; exact h2), fireLv_eq]
    · rw [if_neg h2]
      show (if fireKind ws o = 1 then _ else if fireKind ws o = 2 then _ else _) = 1
      rw [if_neg (by rw [hkd]; exact h1), if_neg (by rw [hkd]; exact h2)]

theorem walked_geom {ws : List (BitVec 64)} {o lim : Nat} {v : CValH} {mI rP : Nat} {isK : Bool}
    {rs : List RecRuleH}
    (hcrec : CRecOK ws lim o (.recInfo v mI rP isK rs)) (htl : TailsIn ws o (.recInfo v mI rP isK rs))
    (hT : o + crecSize ws o ≤ ws.length) (hwk : FireWalked ws o) :
    o + 6 ≤ pOf ws o ∧ 2 * pOf ws o + 4 * nOf ws o + 2 ≤ 2 * ws.length ∧
      2 * pOf ws o + recLen ws (pOf ws o) (nOf ws o) ≤ 2 * ((fireExtent ws o).1 + (fireExtent ws o).2) ∧
      (fireExtent ws o).1 + (fireExtent ws o).2 ≤ o + crecSize ws o := by
  have ep : pOf ws o = fld (ws.getD (o + 4) 0) 32 32 := rfl
  have en : nOf ws o = fld (ws.getD (o + 4) 0) 0 32 := rfl
  have hk : KindAt ws lim o (.recInfo v mI rP isK rs) := hcrec.2.2.2.2
  have k4 : nOf ws o = rs.length := hk.2.2.2.2.1
  have tk : KTails ws o (.recInfo v mI rP isK rs) := htl.2.2.1
  simp only [KTails] at tk
  obtain ⟨tR, -, tW, -⟩ := tk
  have tW' := tW hwk
  obtain ⟨hf1, hf2⟩ := fireExt_eq ws o
  unfold InTile at tR tW'
  have hwk' := (walked_iff ws o).mp hwk
  have hH := length_halves ws
  have hpos := fireExtent_pos ws o
  have hfw : (fireExtent ws o).1 + (fireExtent ws o).2 ≤ o + crecSize ws o := by omega
  have hA : 2 * (pOf ws o + 2 * nOf ws o) + 2 ≤ (halves ws).length := by rw [hH]; omega
  have hpa := pad_add (fireLev ws (pOf ws o + 2 * nOf ws o))
  have eL : fireLev ws (pOf ws o + 2 * nOf ws o) = u32At ws (pOf ws o + 2 * nOf ws o) 1 := rfl
  have hrl : recLen ws (pOf ws o) (nOf ws o) =
      4 * nOf ws o + (fireAt ws (pOf ws o + 2 * nOf ws o)).2.2 := rfl
  refine ⟨by omega, by omega, ?_, hfw⟩
  by_cases h1 : fld (ws.getD (pOf ws o + 2 * nOf ws o) 0) 0 8 = 1
  · have hFL := fireAt_ext_one ws (pOf ws o + 2 * nOf ws o) hA h1
    rw [if_pos h1] at hf2
    omega
  · by_cases h2 : fld (ws.getD (pOf ws o + 2 * nOf ws o) 0) 0 8 = 2
    · have hFL := fireAt_ext_two ws (pOf ws o + 2 * nOf ws o) hA h2
      rw [if_neg h1, if_pos h2] at hf2
      omega
    · have hFL := fireAt_ext_other ws (pOf ws o + 2 * nOf ws o) hA h1 h2
      rw [if_neg h1, if_neg h2] at hf2
      omega

/-! ## The handles the walked call reads -/

theorem fire_live_old {ws : List (BitVec 64)} {o sb : Nat} {src : Store}
    (h6 : kindOf ws o = 6) (hwk : FireWalked ws o) (hfl : FireLive ws sb src o)
    (hA : 2 * (pOf ws o + 2 * nOf ws o) + 2 ≤ (halves ws).length)
    (hX : 2 * (pOf ws o + 2 * nOf ws o) + (fireAt ws (pOf ws o + 2 * nOf ws o)).2.2 ≤ (halves ws).length) :
    ∀ u ∈ (fireOf ws (pOf ws o) (nOf ws o)).1.hs, sb ≤ u → (src.node? u).isSome := by
  obtain ⟨hL1, hL2⟩ := hfl h6 hwk
  have e3 : fireBase ws o = pOf ws o + 2 * nOf ws o := rfl
  rw [fireLv_eq, e3] at hL1
  rw [firePin_eq, e3] at hL2
  have hlev : ∀ (hk : fld (ws.getD (pOf ws o + 2 * nOf ws o) 0) 0 8 = 1 ∨
      fld (ws.getD (pOf ws o + 2 * nOf ws o) 0) 0 8 = 2),
      (fireOf ws (pOf ws o) (nOf ws o)).1.lev.length = u32At ws (pOf ws o + 2 * nOf ws o) 1 ∧
      ∀ i, i < u32At ws (pOf ws o + 2 * nOf ws o) 1 →
        ((fireOf ws (pOf ws o) (nOf ws o)).1.lev.getD i 0).toNat = u32At ws (pOf ws o + 2 * nOf ws o + 1) i := by
    intro hk
    have hR := fireAt_lev_room ws _ hA hk
    exact fireAt_lev ws _ hA (by omega) hk
  have hpin : ∀ (hk : fld (ws.getD (pOf ws o + 2 * nOf ws o) 0) 0 8 = 1),
      (fireOf ws (pOf ws o) (nOf ws o)).1.pins.length = u32At ws (firePinW ws (pOf ws o + 2 * nOf ws o)) 0 ∧
      ∀ i, i < u32At ws (firePinW ws (pOf ws o + 2 * nOf ws o)) 0 →
        ((fireOf ws (pOf ws o) (nOf ws o)).1.pins.getD i 0).toNat =
          u32At ws (firePinW ws (pOf ws o + 2 * nOf ws o)) (i + 1) :=
    fun hk => fireAt_pins ws _ hA hX hk
  have hK : (fireOf ws (pOf ws o) (nOf ws o)).1.kind.toNat = u32At ws (pOf ws o + 2 * nOf ws o) 0 :=
    fireAt_kind ws _ hA
  have hbyte : fld (ws.getD (pOf ws o + 2 * nOf ws o) 0) 0 8 =
      (fireOf ws (pOf ws o) (nOf ws o)).1.kind.toNat % 256 := by
    rw [← kind_byte, RecMem.fld_lo, hK]
  intro u hu hge
  unfold Fire.hs at hu
  by_cases hk1 : (fireOf ws (pOf ws o) (nOf ws o)).1.kind.toNat % 256 = 1
  · obtain ⟨hl1, hl2⟩ := hlev (Or.inl (by rw [hbyte]; exact hk1))
    obtain ⟨hp1, hp2⟩ := hpin (by rw [hbyte]; exact hk1)
    rw [if_pos hk1, List.map_append, List.mem_append] at hu
    rcases hu with hu | hu
    · simp only [List.mem_map] at hu
      obtain ⟨w, hw, rfl⟩ := hu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      have hi2 : i < u32At ws (pOf ws o + 2 * nOf ws o) 1 := by omega
      have hv := hl2 i hi2
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hv
      rw [hv] at hge ⊢
      exact (hL1 (Or.inl (by rw [hbyte]; exact hk1)) i hi2 hge).2
    · simp only [List.mem_map] at hu
      obtain ⟨w, hw, rfl⟩ := hu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      have hi2 : i < u32At ws (firePinW ws (pOf ws o + 2 * nOf ws o)) 0 := by omega
      have hv := hp2 i hi2
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hv
      rw [hv] at hge ⊢
      exact (hL2 (by rw [hbyte]; exact hk1) i hi2 hge).2
  rw [if_neg hk1] at hu
  by_cases hk2 : (fireOf ws (pOf ws o) (nOf ws o)).1.kind.toNat % 256 = 2
  · obtain ⟨hl1, hl2⟩ := hlev (Or.inr (by rw [hbyte]; exact hk2))
    rw [if_pos hk2] at hu
    simp only [List.mem_map] at hu
    obtain ⟨w, hw, rfl⟩ := hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have hi2 : i < u32At ws (pOf ws o + 2 * nOf ws o) 1 := by omega
    have hv := hl2 i hi2
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hv
    rw [hv] at hge ⊢
    exact (hL1 (Or.inr (by rw [hbyte]; exact hk2)) i hi2 hge).2
  · rw [if_neg hk2] at hu
    simp at hu

theorem rule_fire_hs {ws : List (BitVec 64)} {o lim : Nat} {v : CValH} {mI rP : Nat} {isK : Bool}
    {rs : List RecRuleH}
    (hcrec : CRecOK ws lim o (.recInfo v mI rP isK rs)) (hfa : FireAtW ws o)
    (hA : 2 * (pOf ws o + 2 * nOf ws o) + 2 ≤ (halves ws).length)
    (hX : 2 * (pOf ws o + 2 * nOf ws o) + (fireAt ws (pOf ws o + 2 * nOf ws o)).2.2 ≤ (halves ws).length)
    (i : Nat) (hi : i < rs.length) (u : Handle) (hu : u ∈ rs[i].fire.hs) :
    u ∈ (fireOf ws (pOf ws o) (nOf ws o)).1.hs := by
  have hk : KindAt ws lim o (.recInfo v mI rP isK rs) := hcrec.2.2.2.2
  have k0 : kindOf ws o = 6 := hk.1
  have k4 : fld (ws.getD (o + 4) 0) 0 32 = rs.length := hk.2.2.2.2.1
  have e3 : fireBase ws o = fld (ws.getD (o + 4) 0) 32 32 + 2 * fld (ws.getD (o + 4) 0) 0 32 := rfl
  have hR := hk.2.2.2.2.2 i hi
  obtain ⟨-, -, -, -, hF⟩ := hR
  have hA' := hfa k0 i (by simp only [rulesExtent]; omega)
  simp only [rulesExtent, fireExtent] at hA'
  have hlev : ∀ (hk : fld (ws.getD (pOf ws o + 2 * nOf ws o) 0) 0 8 = 1 ∨
      fld (ws.getD (pOf ws o + 2 * nOf ws o) 0) 0 8 = 2),
      (fireOf ws (pOf ws o) (nOf ws o)).1.lev.length = u32At ws (pOf ws o + 2 * nOf ws o) 1 ∧
      ∀ i, i < u32At ws (pOf ws o + 2 * nOf ws o) 1 →
        ((fireOf ws (pOf ws o) (nOf ws o)).1.lev.getD i 0).toNat = u32At ws (pOf ws o + 2 * nOf ws o + 1) i := by
    intro hk
    have hR := fireAt_lev_room ws _ hA hk
    exact fireAt_lev ws _ hA (by omega) hk
  have hpin : ∀ (hk : fld (ws.getD (pOf ws o + 2 * nOf ws o) 0) 0 8 = 1),
      (fireOf ws (pOf ws o) (nOf ws o)).1.pins.length = u32At ws (firePinW ws (pOf ws o + 2 * nOf ws o)) 0 ∧
      ∀ i, i < u32At ws (firePinW ws (pOf ws o + 2 * nOf ws o)) 0 →
        ((fireOf ws (pOf ws o) (nOf ws o)).1.pins.getD i 0).toNat =
          u32At ws (firePinW ws (pOf ws o + 2 * nOf ws o)) (i + 1) :=
    fun hk => fireAt_pins ws _ hA hX hk
  have hK : (fireOf ws (pOf ws o) (nOf ws o)).1.kind.toNat = u32At ws (pOf ws o + 2 * nOf ws o) 0 :=
    fireAt_kind ws _ hA
  have hbyte : fld (ws.getD (pOf ws o + 2 * nOf ws o) 0) 0 8 =
      (fireOf ws (pOf ws o) (nOf ws o)).1.kind.toNat % 256 := by
    rw [← kind_byte, RecMem.fld_lo, hK]
  cases hf : rs[i].fire with
  | plain => rw [hf] at hu; simp [RecRuleFireH.hs] at hu
  | levels lv =>
    rw [hf] at hF hu
    obtain ⟨h0, hb, hkb, hc, hv⟩ := hF
    have hf' : fld (ws.getD (fld (ws.getD (o + 4) 0) 32 32 + 2 * i + 1) 0) 32 32 =
        fld (ws.getD (o + 4) 0) 32 32 + 2 * fld (ws.getD (o + 4) 0) 0 32 := by omega
    rw [hf'] at hkb hc hv
    have hkb' : fld (ws.getD (pOf ws o + 2 * nOf ws o) 0) 0 8 = 2 := hkb
    obtain ⟨hl1, hl2⟩ := hlev (Or.inr hkb')
    rw [RecMem.fld_hi] at hc
    have hc' : u32At ws (pOf ws o + 2 * nOf ws o) 1 = lv.length := hc
    have hv' : ∀ j (hj : j < lv.length), u32At ws (pOf ws o + 2 * nOf ws o + 1) j = lv[j] := hv
    have hkind : (fireOf ws (pOf ws o) (nOf ws o)).1.kind.toNat % 256 = 2 := by rw [← hbyte]; exact hkb'
    have hn1 : ¬ ((fireOf ws (pOf ws o) (nOf ws o)).1.kind.toNat % 256 = 1) := by omega
    simp only [RecRuleFireH.hs] at hu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
    unfold Fire.hs
    rw [if_neg hn1, if_pos hkind]
    have hjl : j < (fireOf ws (pOf ws o) (nOf ws o)).1.lev.length := by omega
    have e := hl2 j (by omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some] at e
    rw [← hv' j hj, ← e]
    exact List.mem_map_of_mem (List.getElem_mem hjl)
  | nested lv ps =>
    rw [hf] at hF hu
    obtain ⟨h0, hb, hkb, hc, hv, hlb, hl0, hlp⟩ := hF
    have hf' : fld (ws.getD (fld (ws.getD (o + 4) 0) 32 32 + 2 * i + 1) 0) 32 32 =
        fld (ws.getD (o + 4) 0) 32 32 + 2 * fld (ws.getD (o + 4) 0) 0 32 := by omega
    rw [hf'] at hkb hc hv hl0 hlp
    have hkb' : fld (ws.getD (pOf ws o + 2 * nOf ws o) 0) 0 8 = 1 := hkb
    obtain ⟨hl1, hl2⟩ := hlev (Or.inl hkb')
    obtain ⟨hp1, hp2⟩ := hpin hkb'
    rw [RecMem.fld_hi] at hc
    have hc' : u32At ws (pOf ws o + 2 * nOf ws o) 1 = lv.length := hc
    have hv' : ∀ j (hj : j < lv.length), u32At ws (pOf ws o + 2 * nOf ws o + 1) j = lv[j] := hv
    have hPw : firePinW ws (pOf ws o + 2 * nOf ws o) = pOf ws o + 2 * nOf ws o + 1 + (lv.length + 1) / 2 := by
      show pOf ws o + 2 * nOf ws o + 1 + (u32At ws (pOf ws o + 2 * nOf ws o) 1 + 1) / 2 = _
      rw [hc']
    have hl0' : u32At ws (pOf ws o + 2 * nOf ws o + 1 + (lv.length + 1) / 2) 0 = ps.length := hl0
    have hlp' : ∀ j (hj : j < ps.length),
        u32At ws (pOf ws o + 2 * nOf ws o + 1 + (lv.length + 1) / 2) (j + 1) = ps[j] := hlp
    rw [hPw] at hp1 hp2
    have hkind : (fireOf ws (pOf ws o) (nOf ws o)).1.kind.toNat % 256 = 1 := by rw [← hbyte]; exact hkb'
    simp only [RecRuleFireH.hs, List.mem_append] at hu
    unfold Fire.hs
    rw [if_pos hkind, List.map_append, List.mem_append]
    rcases hu with hu | hu
    · left
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
      have hjl : j < (fireOf ws (pOf ws o) (nOf ws o)).1.lev.length := by omega
      have e := hl2 j (by omega)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some] at e
      rw [← hv' j hj, ← e]
      exact List.mem_map_of_mem (List.getElem_mem hjl)
    · right
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
      have hjl : j < (fireOf ws (pOf ws o) (nOf ws o)).1.pins.length := by omega
      have e := hp2 j (by omega)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some] at e
      rw [← hlp' j hj, ← e]
      exact List.mem_map_of_mem (List.getElem_mem hjl)

/-! ## The new words -/

/-- **A rule's fire offset word is kept by the walked call.** -/
theorem fire_word_new (ws : List (BitVec 64)) (p n : Nat) (rs' : List Rule) (fi' : Fire)
    (h2 : 2 * p + 4 * n + 2 ≤ 2 * ws.length) (hlen : 2 * p + recLen ws p n ≤ 2 * ws.length)
    (hn : rs'.length = n) (hlv : fi'.lev.length = (fireOf ws p n).1.lev.length)
    (hpn : fi'.pins.length = (fireOf ws p n).1.pins.length) (hkd : fi'.kind = (fireOf ws p n).1.kind)
    (hfo : rs'.map Rule.fire = (rulesAt ws p n).map Rule.fire) (i : Nat) (hi : i < n) :
    u32At (setHalves ws (2 * p) (recRun ws p n rs' fi')) (p + 2 * i + 1) 1 = u32At ws (p + 2 * i + 1) 1 := by
  obtain ⟨-, hn0, -⟩ := run_eq ws p n h2 hlen
  obtain ⟨r, hr0⟩ : ∃ r, (rulesAt ws p n)[i]? = some r := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨r', hr1⟩ : ∃ r', rs'[i]? = some r' := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hj : 2 * p + (recRun ws p n rs' fi').length ≤ 2 * ws.length := by
    rw [length_recRun ws p n h2 hlen rs' fi' hn hlv hpn hkd]; exact hlen
  obtain ⟨-, -, -, n3⟩ := rule_new ws p n rs' fi' hj hn i r' hr1
  have o3 : u32At ws (p + 2 * i + 1) 1 = r.fire.toNat :=
    rule_old ws p n h2 hlen i r hr0 3 (by omega) (p + 2 * i + 1) 1 (by omega)
  have hfo' : r'.fire = r.fire := by
    have := congrArg (·[i]?) hfo
    simp only [List.getElem?_map, hr0, hr1, Option.map_some, Option.some.injEq] at this
    exact this
  rw [n3, o3, hfo']

theorem fire_ext_new (ws : List (BitVec 64)) (o : Nat) (rs' : List Rule) (fi' : Fire)
    (h2 : 2 * pOf ws o + 4 * nOf ws o + 2 ≤ 2 * ws.length)
    (hlen : 2 * pOf ws o + recLen ws (pOf ws o) (nOf ws o) ≤ 2 * ws.length)
    (hn : rs'.length = nOf ws o)
    (hlv : fi'.lev.length = (fireOf ws (pOf ws o) (nOf ws o)).1.lev.length)
    (hpn : fi'.pins.length = (fireOf ws (pOf ws o) (nOf ws o)).1.pins.length)
    (hkd : fi'.kind = (fireOf ws (pOf ws o) (nOf ws o)).1.kind)
    (hr : RunIn ws o (pOf ws o) (recRun ws (pOf ws o) (nOf ws o) rs' fi')) :
    fireExtent (setHalves ws (2 * pOf ws o) (recRun ws (pOf ws o) (nOf ws o) rs' fi')) o = fireExtent ws o := by
  have hF2 := two_le_length_fireU32 (fireOf ws (pOf ws o) (nOf ws o)).1 (fireOf ws (pOf ws o) (nOf ws o)).2.1
  obtain ⟨-, -, hpad⟩ := run_eq ws _ _ h2 hlen
  have hH := length_halves ws
  have hA : 2 * (pOf ws o + 2 * nOf ws o) + 2 ≤ (halves ws).length := by rw [hH]; omega
  have hF := length_fire_old ws _ _ h2 hlen
  have hrl0 : recLen ws (pOf ws o) (nOf ws o) =
      4 * nOf ws o + (fireAt ws (pOf ws o + 2 * nOf ws o)).2.2 := rfl
  have e3 : fireBase ws o = pOf ws o + 2 * nOf ws o := rfl
  have hcn : u32At (setHalves ws (2 * pOf ws o) (recRun ws (pOf ws o) (nOf ws o) rs' fi'))
      (pOf ws o + 2 * nOf ws o) 1 = u32At ws (pOf ws o + 2 * nOf ws o) 1 :=
    fire_same ws _ _ rs' fi' h2 hlen hn hlv hpn hkd (pOf ws o + 2 * nOf ws o) 1 1 (by omega) (by omega)
      (by rw [fireU32_count, fireU32_count, hlv])
  have hkn : u32At (setHalves ws (2 * pOf ws o) (recRun ws (pOf ws o) (nOf ws o) rs' fi'))
      (pOf ws o + 2 * nOf ws o) 0 = u32At ws (pOf ws o + 2 * nOf ws o) 0 :=
    fire_same ws _ _ rs' fi' h2 hlen hn hlv hpn hkd (pOf ws o + 2 * nOf ws o) 0 0 (by omega) (by omega)
      (by rw [fireU32_kind, fireU32_kind, hkd])
  have hfb : fireBase (setHalves ws (2 * pOf ws o) (recRun ws (pOf ws o) (nOf ws o) rs' fi')) o =
      fireBase ws o := hr.fb_eq
  have hlv' : fireLv (setHalves ws (2 * pOf ws o) (recRun ws (pOf ws o) (nOf ws o) rs' fi')) o = fireLv ws o := by
    unfold fireLv
    rw [hfb, RecMem.fld_hi, RecMem.fld_hi]
    exact hcn
  have hpin : firePin (setHalves ws (2 * pOf ws o) (recRun ws (pOf ws o) (nOf ws o) rs' fi')) o =
      firePin ws o := by
    unfold firePin; rw [hfb, hlv']
  have hkk : fireKind (setHalves ws (2 * pOf ws o) (recRun ws (pOf ws o) (nOf ws o) rs' fi')) o =
      fireKind ws o := by
    unfold fireKind
    rw [hfb, e3, ← kb_u32At, ← kb_u32At, hkn]
  unfold fireExtent
  rw [hfb, hpin, hkk, hlv']
  by_cases h1 : fireKind ws o = 1
  · have h1' : fld (ws.getD (pOf ws o + 2 * nOf ws o) 0) 0 8 = 1 := h1
    have hk1 : (fireOf ws (pOf ws o) (nOf ws o)).1.kind.toNat % 256 = 1 := by rw [fireAt_kb ws _ hA]; exact h1'
    have hk1' : fi'.kind.toNat % 256 = 1 := by rw [hkd]; exact hk1
    have hFl : (fireU32 (fireOf ws (pOf ws o) (nOf ws o)).1 (fireOf ws (pOf ws o) (nOf ws o)).2.1).length =
        3 + (fireOf ws (pOf ws o) (nOf ws o)).1.lev.length + (fireOf ws (pOf ws o) (nOf ws o)).2.1.length +
          (fireOf ws (pOf ws o) (nOf ws o)).1.pins.length := by
      rw [length_fireU32, if_pos hk1]
    have hpad1 : (fireOf ws (pOf ws o) (nOf ws o)).2.1.length = padLen (fireOf ws (pOf ws o) (nOf ws o)).1.lev.length := by
      rw [hpad, padK_lev12 (Or.inl hk1)]
    have hFL := fireAt_len ws _ hA h1'
    have hB : 2 * (pOf ws o + 2 * nOf ws o) + 2 + fireLev ws (pOf ws o + 2 * nOf ws o) ≤ (halves ws).length := by
      omega
    have hl1 : (fireOf ws (pOf ws o) (nOf ws o)).1.lev.length = u32At ws (pOf ws o + 2 * nOf ws o) 1 :=
      (fireAt_lev ws _ hA hB (Or.inl h1')).1
    have hpa := pad_add (fireOf ws (pOf ws o) (nOf ws o)).1.lev.length
    have e1 := fireU32_pinc fi' (fireOf ws (pOf ws o) (nOf ws o)).2.1 hk1'
    have e2 := fireU32_pinc (fireOf ws (pOf ws o) (nOf ws o)).1 (fireOf ws (pOf ws o) (nOf ws o)).2.1 hk1
    rw [hlv, hpn] at e1
    have ePw : firePinW ws (pOf ws o + 2 * nOf ws o) =
        pOf ws o + 2 * nOf ws o + 1 + (u32At ws (pOf ws o + 2 * nOf ws o) 1 + 1) / 2 := rfl
    have hpc : u32At (setHalves ws (2 * pOf ws o) (recRun ws (pOf ws o) (nOf ws o) rs' fi')) (firePin ws o) 0 =
        u32At ws (firePin ws o) 0 := by
      rw [firePin_eq]
      exact fire_same ws _ _ rs' fi' h2 hlen hn hlv hpn hkd (firePinW ws (pOf ws o + 2 * nOf ws o)) 0
        (2 + (fireOf ws (pOf ws o) (nOf ws o)).1.lev.length + (fireOf ws (pOf ws o) (nOf ws o)).2.1.length)
        (by omega) (by omega) (by rw [e1, e2])
    rw [if_pos h1, if_pos h1, hpc]
  · rw [if_neg h1, if_neg h1]

end ConLecheX86.Prove.Cap16.RecInv
