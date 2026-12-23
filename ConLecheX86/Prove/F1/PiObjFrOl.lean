import ConLecheX86.Prove.F1.PiObjFr

open Kraken.X64

namespace ConLecheX86.Prove.F1.PiObj

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc

/-- An object-list member: `pi_objlist`
returned `ListRes` (its words, its tops, its `ListFresh` between the tops at the call and at the return), the
cells kept except at the row's two words. -/
theorem fst_objlist {x : OArgs} {sn : Nat} {cc c' : Cells} {j : Nat} (hk1 : 1 ≤ x.k) (hk5 : x.k ≤ 5)
    (hob : x.ob + blockWords x.k ≤ (areaOf x.k x.c).n) (htr : Tr x.k x.ob x.c cc) (hokc : cc.OK)
    (h : FSt x sn cc) (hj : j < (tabOf x.k).m) (hfree : sn.testBit j = false) (hvk : (rowOf x.k j).vk = 4)
    {os : List ObjRec}
    (hd0 : c'.IA.W.getD (x.ob + (rowOf x.k j).off) 0#64 =
      (areaOf (rowOf x.k j).sub cc).b + BitVec.ofNat 64 (8 * (areaOf (rowOf x.k j).sub cc).n))
    (hd1 : c'.IA.W.getD (x.ob + (rowOf x.k j).off + 1) 0#64 = BitVec.ofNat 64 os.length)
    (htop : (areaOf (rowOf x.k j).sub c').n =
      (areaOf (rowOf x.k j).sub cc).n + blockWords (rowOf x.k j).sub * os.length)
    (hkeep : cc.Keep c' (fun i => i = x.ob + (rowOf x.k j).off ∨ i = x.ob + (rowOf x.k j).off + 1)
      (fun _ => False))
    (hok : c'.OK) (h4 : (rowOf x.k j).sub = 4 → c'.IA.n = cc.IA.n)
    (hlf : ListFresh (rowOf x.k j).sub c'.IA.W c'.LA.b c'.RA.b (areaOf (rowOf x.k j).sub cc).n os.length
      (tops cc) (tops c')) :
    FSt x (sn ||| 2 ^ j) c' := by
  obtain ⟨-, -, -, -, hwj, -, -, hcond, -⟩ := rows_ok x.k hk1 hk5 j hj
  have hwj2 : width (rowOf x.k j) = 2 := by simp [width]; omega
  rw [hwj2] at hwj
  have hk35 := hcond hvk
  have hk4 : x.k ≠ 4 := by omega
  have hA : areaOf x.k x.c = x.c.IA := by unfold areaOf; rw [if_neg hk4]
  rw [hA] at hob
  obtain ⟨-, ⟨hLb, -, hLn, -⟩, ⟨hIb, -, hIn, hIw⟩, ⟨hRb, -, hRn, -⟩, -⟩ := hkeep
  obtain ⟨-, ⟨-, -, hLn0, -⟩, ⟨-, -, hIn0, -⟩, ⟨-, -, hRn0, -⟩, -⟩ := htr
  obtain ⟨-, ⟨hIn1, hIb1⟩, ⟨hRn1, hRb1⟩⟩ := hokc
  obtain ⟨-, ⟨hIn2, hIb2⟩, ⟨hRn2, hRb2⟩⟩ := hok
  have hkw : ∀ j', j' < (tabOf x.k).m → j' ≠ j → 3 ≤ (rowOf x.k j').vk → ∀ i, i < 2 →
      c'.IA.W.getD (x.ob + (rowOf x.k j').off + i) 0#64 = cc.IA.W.getD (x.ob + (rowOf x.k j').off + i) 0#64 := by
    intro j' hj' hne hv' i hi
    obtain ⟨-, -, -, -, hw', -⟩ := rows_ok x.k hk1 hk5 j' hj'
    have hw2' : width (rowOf x.k j') = 2 := by simp [width]; omega
    have hd := rows_disj x.k hk1 hk5 hj hj' (Ne.symm hne)
    rw [hwj2, hw2'] at hd
    rw [hw2'] at hw'
    exact hIw _ (by omega) (by omega)
  have eo : ∀ (b : BitVec 64) j', j' < (tabOf x.k).m → j' ≠ j → 3 ≤ (rowOf x.k j').vk →
      wOff c'.IA.W b (x.ob + (rowOf x.k j').off) = wOff cc.IA.W b (x.ob + (rowOf x.k j').off) := by
    intro b j' hj' hne hv'
    have e := hkw j' hj' hne hv' 0 (by decide)
    simp only [Nat.add_zero] at e
    unfold wOff; rw [e]
  have en : ∀ j', j' < (tabOf x.k).m → j' ≠ j → 3 ≤ (rowOf x.k j').vk →
      wn c'.IA.W (x.ob + (rowOf x.k j').off + 1) = wn cc.IA.W (x.ob + (rowOf x.k j').off + 1) := by
    intro j' hj' hne hv'
    show (c'.IA.W.getD _ 0#64).toNat = (cc.IA.W.getD _ 0#64).toNat
    rw [hkw j' hj' hne hv' 1 (by decide)]
  have hbit : ∀ j', j' ≠ j → (sn ||| 2 ^ j).testBit j' = true → sn.testBit j' = true := fun j' hne hb => by
    rwa [testBit_or_pow_ne (Ne.symm hne)] at hb
  have hne3 : ∀ j', (rowOf x.k j').vk = 3 → j' ≠ j := fun j' hv' e => by subst e; omega
  refine ⟨fun j' hj' hv' hb' => ?_, fun j1 j2 hj1 hj2 hv1 hv2 hne12 hb1 hb2 => ?_,
    fun h3 j' hj' hv' hb' => ?_, fun h5 => ?_⟩
  ·
    have e := hne3 j' hv'
    rw [eo _ j' hj' e (by omega), en j' hj' e (by omega), hLb]
    exact (h.nl j' hj' hv' (hbit j' e hb')).mono (Nat.le_refl _) hLn
  ·
    have e1 := hne3 j1 hv1
    have e2 := hne3 j2 hv2
    rw [eo _ j1 hj1 e1 (by omega), en j1 hj1 e1 (by omega), eo _ j2 hj2 e2 (by omega), en j2 hj2 e2 (by omega),
      hLb]
    exact h.nl2 j1 j2 hj1 hj2 hv1 hv2 hne12 (hbit j1 e1 hb1) (hbit j2 e2 hb2)
  ·
    by_cases e : j' = j
    · subst e
      have hs4 : (rowOf x.k j').sub = 4 := by omega
      have hAs : ∀ c : Cells, areaOf (rowOf x.k j').sub c = c.RA := fun c => by unfold areaOf; rw [if_pos hs4]
      rw [hAs] at hd0
      rw [hAs, hAs, hs4, show blockWords 4 = 4 by decide] at htop
      have hos : os.length < 2 ^ 64 := by omega
      have hwo : wOff c'.IA.W c'.RA.b (x.ob + (rowOf x.k j').off) = cc.RA.n :=
        wOff_eq (by rw [hd0, hRb]) (by omega)
      have hwn : wn c'.IA.W (x.ob + (rowOf x.k j').off + 1) = os.length := by
        show (c'.IA.W.getD _ 0#64).toNat = _
        rw [hd1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hos]
      rw [hwo, hwn]
      exact winIn_of hRn0 (by omega)
    · rw [eo _ j' hj' e (by omega), en j' hj' e (by omega), hRb]
      exact (h.rl h3 j' hj' hv' (hbit j' e hb')).mono (Nat.le_refl _) hRn
  ·
    obtain ⟨T, hT1, hT2⟩ := h.ind h5
    have hs : 1 ≤ (rowOf x.k j).sub ∧ (rowOf x.k j).sub ≤ 3 := by omega
    have hAs : ∀ c : Cells, areaOf (rowOf x.k j).sub c = c.IA := fun c => by
      unfold areaOf; rw [if_neg (by omega)]
    rw [hAs] at hd0 hlf
    rw [hAs, hAs] at htop
    have hbs : 1 ≤ blockWords (rowOf x.k j).sub := by
      rcases (show (rowOf x.k j).sub = 1 ∨ (rowOf x.k j).sub = 2 ∨ (rowOf x.k j).sub = 3 by omega)
        with h' | h' | h' <;> rw [h'] <;> decide
    have hlos : os.length ≤ blockWords (rowOf x.k j).sub * os.length := Nat.le_mul_of_pos_left _ hbs
    have hos : os.length < 2 ^ 64 := by omega
    have hwo : wOff c'.IA.W c'.IA.b (x.ob + (rowOf x.k j).off) = cc.IA.n :=
      wOff_eq (by rw [hd0, hIb]) (by omega)
    have hwn : wn c'.IA.W (x.ob + (rowOf x.k j).off + 1) = os.length := by
      show (c'.IA.W.getD _ 0#64).toNat = _
      rw [hd1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hos]
    refine ⟨fun j' => if j' = j then (tops cc, tops c') else T j', fun j' hj' hv' hb' => ?_,
      fun j1 j2 hj1 hj2 hv1 hv2 hne12 hb1 hb2 => ?_⟩
    · dsimp only
      by_cases e : j' = j
      · subst e
        rw [if_pos rfl, hwo, hwn]
        exact ⟨hlf, Nat.le_refl _, Nat.le_of_eq htop.symm, hIn0, Nat.le_refl _, Nat.le_refl _⟩
      · rw [if_neg e]
        obtain ⟨hlf', h1, h2, h3, h4, h6⟩ := hT1 j' hj' hv' (hbit j' e hb')
        rw [eo _ j' hj' e (by omega), en j' hj' e (by omega), hIb, hLb, hRb]
        exact ⟨ListFresh.congr (fun q hq => hIw _ (by omega) (by omega)) hlf', h1, h2, h3,
          Nat.le_trans h4 hIn, Nat.le_trans h6 hLn⟩
    · dsimp only
      by_cases e1 : j1 = j
      · by_cases e2 : j2 = j
        · exact absurd (e1.trans e2.symm) hne12
        · rw [if_pos e1, if_neg e2]
          obtain ⟨-, -, -, -, h4, h6⟩ := hT1 j2 hj2 hv2 (hbit j2 e2 hb2)
          exact ⟨Or.inr h6, Or.inr h4⟩
      · by_cases e2 : j2 = j
        · rw [if_neg e1, if_pos e2]
          obtain ⟨-, -, -, -, h4, h6⟩ := hT1 j1 hj1 hv1 (hbit j1 e1 hb1)
          exact ⟨Or.inl h6, Or.inl h4⟩
        · rw [if_neg e1, if_neg e2]
          exact hT2 j1 j2 hj1 hj2 hv1 hv2 hne12 (hbit j1 e1 hb1) (hbit j2 e2 hb2)

end ConLecheX86.Prove.F1.PiObj
