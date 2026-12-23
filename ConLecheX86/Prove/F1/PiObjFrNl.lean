import ConLecheX86.Prove.F1.PiObjFr

open Kraken.X64

namespace ConLecheX86.Prove.F1.PiObj

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc

/-- A bit other than `j` is among `sn ||| 2 ^ j` iff it is among `sn`. -/
private theorem nl_tb_or {sn j j' : Nat} (hne : j' ≠ j) : (sn ||| 2 ^ j).testBit j' = sn.testBit j' := by
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  simp [Ne.symm hne]

/-- Two stores at `i`, `i + 1` keep every other word. -/
private theorem nl_getD_set2 {W : List (BitVec 64)} {i a : Nat} {p q : BitVec 64} (h1 : a ≠ i) (h2 : a ≠ i + 1) :
    ((W.set i p).set (i + 1) q).getD a 0#64 = W.getD a 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h2), List.getElem?_set_ne (Ne.symm h1)]

private theorem nl_getD_set2_i {W : List (BitVec 64)} {i : Nat} {p q : BitVec 64} (hi : i + 1 < W.length) :
    ((W.set i p).set (i + 1) q).getD i 0#64 = p := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega : i + 1 ≠ i),
    List.getElem?_set_self (by omega : i < W.length), Option.getD_some]

private theorem nl_getD_set2_i1 {W : List (BitVec 64)} {i : Nat} {p q : BitVec 64} (hi : i + 1 < W.length) :
    ((W.set i p).set (i + 1) q).getD (i + 1) 0#64 = q := by
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_set_self (by rw [List.length_set]; exact hi : i + 1 < (W.set i p).length), Option.getD_some]

/-- A NAT-list member: `pi_natlist` put the NATs `xs` at LISTBUF's top and the window's
pointer and count at the row's two words: the new window lies between the old top and the new one, apart from
the windows before it. -/
theorem fst_natlist {x : OArgs} {sn : Nat} {cc : Cells} {j : Nat} (hk1 : 1 ≤ x.k) (hk5 : x.k ≤ 5)
    (hob : x.ob + blockWords x.k ≤ (areaOf x.k x.c).n) (htr : Tr x.k x.ob x.c cc) (hok : cc.OK)
    (h : FSt x sn cc) (hj : j < (tabOf x.k).m) (hfree : sn.testBit j = false) (hvk : (rowOf x.k j).vk = 3)
    (xs : List Nat) (f : BitVec 64) (hroom : cc.LA.n + xs.length ≤ cc.LA.W.length) :
    FSt x (sn ||| 2 ^ j) (nlCells x.k cc (x.ob + (rowOf x.k j).off) xs f) := by
  obtain ⟨-, -, -, -, hwd, -, -, -, hk4'⟩ := rows_ok x.k hk1 hk5 j hj
  have hk4 : x.k ≠ 4 := fun e => by have := hk4' e; omega
  have hwj : width (rowOf x.k j) = 2 := by unfold width; rw [ite_eq_right (by omega)]
  rw [hwj] at hwd
  rw [areaOf_def, ite_eq_right hk4] at hob
  have htrL : x.c.LA.n ≤ cc.LA.n := htr.2.1.2.2.1
  have htrI : x.c.IA.n ≤ cc.IA.n := htr.2.2.1.2.2.1
  have hIok : cc.IA.n ≤ cc.IA.W.length := hok.2.1.1
  obtain ⟨hLn0, hL64⟩ := hok.1
  have hxs : xs.length < 2 ^ 64 := by omega
  have h8n : 8 * cc.LA.n < 2 ^ 64 := by omega
  have hsep : ∀ j', j' < (tabOf x.k).m → j' ≠ j → 3 ≤ (rowOf x.k j').vk →
      x.ob + (rowOf x.k j').off ≠ x.ob + (rowOf x.k j).off ∧
      x.ob + (rowOf x.k j').off ≠ x.ob + (rowOf x.k j).off + 1 ∧
      x.ob + (rowOf x.k j').off + 1 ≠ x.ob + (rowOf x.k j).off ∧
      x.ob + (rowOf x.k j').off + 1 ≠ x.ob + (rowOf x.k j).off + 1 := by
    intro j' hj' hne hv
    have hw' : width (rowOf x.k j') = 2 := by unfold width; rw [ite_eq_right (by omega)]
    have hd := rows_disj x.k hk1 hk5 hj hj' (Ne.symm hne)
    rw [hwj, hw'] at hd
    omega
  have hi1 : x.ob + (rowOf x.k j).off + 1 < cc.IA.W.length := by omega
  have hsn : ∀ j', j' ≠ j → (sn ||| 2 ^ j).testBit j' = sn.testBit j' := fun j' hne => nl_tb_or hne
  generalize hi : x.ob + (rowOf x.k j).off = i at hsep hi1 ⊢
  have hIW : (nlCells x.k cc i xs f).IA.W =
      (cc.IA.W.set i (cc.LA.b + BitVec.ofNat 64 (8 * cc.LA.n))).set (i + 1) (BitVec.ofNat 64 xs.length) := by
    simp [nlCells, setW, hk4]
  have hIb : (nlCells x.k cc i xs f).IA.b = cc.IA.b := by simp [nlCells, setW, hk4]
  have hIn : (nlCells x.k cc i xs f).IA.n = cc.IA.n := by simp [nlCells, setW, hk4]
  have hRA : (nlCells x.k cc i xs f).RA = cc.RA := by simp [nlCells, setW, hk4]
  have hLb : (nlCells x.k cc i xs f).LA.b = cc.LA.b := rfl
  have hLn : (nlCells x.k cc i xs f).LA.n = cc.LA.n + xs.length := rfl
  generalize nlCells x.k cc i xs f = c' at hIW hIb hIn hRA hLb hLn ⊢
  have hW' : ∀ a, a ≠ i → a ≠ i + 1 → c'.IA.W.getD a 0#64 = cc.IA.W.getD a 0#64 := fun a h1 h2 => by
    rw [hIW]; exact nl_getD_set2 h1 h2
  have hO : ∀ a, a ≠ i → a ≠ i + 1 → ∀ b, wOff c'.IA.W b a = wOff cc.IA.W b a := fun a h1 h2 b => by
    unfold wOff; rw [hW' a h1 h2]
  have hN : ∀ a, a ≠ i → a ≠ i + 1 → wn c'.IA.W a = wn cc.IA.W a := fun a h1 h2 => by
    unfold wn; rw [hW' a h1 h2]
  have hOj : wOff c'.IA.W c'.LA.b i = cc.LA.n := by
    rw [hLb]
    exact wOff_eq (by rw [hIW]; exact nl_getD_set2_i hi1) h8n
  have hNj : wn c'.IA.W (i + 1) = xs.length := by
    unfold wn
    rw [hIW, nl_getD_set2_i1 hi1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxs]
  refine ⟨fun j' hj' hv' hb' => ?_, fun a b ha hb hva hvb hne hta htb => ?_, fun hk3 j' hj' hv' hb' => ?_,
    fun hk5' => ?_⟩
  ·
    by_cases e : j' = j
    · rw [e, hi, hOj, hNj, hLn]
      exact winIn_of htrL (Nat.le_refl _)
    · rw [hsn j' e] at hb'
      obtain ⟨s1, s2, s3, s4⟩ := hsep j' hj' e (by omega)
      rw [hO _ s1 s2, hN _ s3 s4, hLb, hLn]
      exact (h.nl j' hj' hv' hb').mono (Nat.le_refl _) (Nat.le_add_right _ _)
  ·
    by_cases ea : a = j
    · by_cases eb : b = j
      · exact absurd (ea.trans eb.symm) hne
      · rw [hsn b eb] at htb
        obtain ⟨s1, s2, s3, s4⟩ := hsep b hb eb (by omega)
        rw [ea, hi, hOj, hNj, hO _ s1 s2, hN _ s3 s4, hLb]
        exact WinApart.of_sep (winIn_of (Nat.le_refl cc.LA.n) (Nat.le_refl _)) (h.nl b hb hvb htb)
          (Or.inr (Nat.le_refl _))
    · by_cases eb : b = j
      · rw [hsn a ea] at hta
        obtain ⟨s1, s2, s3, s4⟩ := hsep a ha ea (by omega)
        rw [eb, hi, hOj, hNj, hO _ s1 s2, hN _ s3 s4, hLb]
        exact WinApart.of_sep (h.nl a ha hva hta) (winIn_of (Nat.le_refl cc.LA.n) (Nat.le_refl _))
          (Or.inl (Nat.le_refl _))
      · rw [hsn a ea] at hta
        rw [hsn b eb] at htb
        obtain ⟨s1, s2, s3, s4⟩ := hsep a ha ea (by omega)
        obtain ⟨t1, t2, t3, t4⟩ := hsep b hb eb (by omega)
        rw [hO _ s1 s2, hN _ s3 s4, hO _ t1 t2, hN _ t3 t4, hLb]
        exact h.nl2 a b ha hb hva hvb hne hta htb
  ·
    have e : j' ≠ j := fun e => by rw [e] at hv'; omega
    rw [hsn j' e] at hb'
    obtain ⟨s1, s2, s3, s4⟩ := hsep j' hj' e (by omega)
    rw [hO _ s1 s2, hN _ s3 s4, hRA]
    exact h.rl hk3 j' hj' hv' hb'
  ·
    obtain ⟨T, hT1, hT2⟩ := h.ind hk5'
    refine ⟨T, fun j' hj' hv' hb' => ?_, fun a b ha hb hva hvb hne hta htb => ?_⟩
    · have e : j' ≠ j := fun e => by rw [e] at hv'; omega
      rw [hsn j' e] at hb'
      obtain ⟨s1, s2, s3, s4⟩ := hsep j' hj' e (by omega)
      obtain ⟨hLF, b1, b2, b3, b4, b5⟩ := hT1 j' hj' hv' hb'
      rw [hO _ s1 s2, hN _ s3 s4, hIb, hLb, hRA, hIn, hLn]
      refine ⟨ListFresh.congr (fun jj _ => hW' _ (by omega) (by omega)) hLF, b1, b2, b3, b4, by omega⟩
    · have ea : a ≠ j := fun e => by rw [e] at hva; omega
      have eb : b ≠ j := fun e => by rw [e] at hvb; omega
      rw [hsn a ea] at hta
      rw [hsn b eb] at htb
      exact hT2 a b ha hb hva hvb hne hta htb

end ConLecheX86.Prove.F1.PiObj
