import ConLecheX86.Prove.F1.PiObjFr

open Kraken.X64

namespace ConLecheX86.Prove.F1.PiObj

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc

/-- `FSt` carries over to cells with the same LISTBUF, the same INDBUF and RULEBUF bases and tops, INDBUF's words
the same at every list row's two words (and, for an IND, at and above the INDBUF top at the call), and no list
row among the new seen bits that was not among the old ones. -/
private theorem fst_transfer {x : OArgs} {sn sn' : Nat} {cc cc' : Cells} (h : FSt x sn cc)
    (hbits : ∀ j', j' < (tabOf x.k).m → ((rowOf x.k j').vk = 3 ∨ (rowOf x.k j').vk = 4) →
      sn'.testBit j' = true → sn.testBit j' = true)
    (hLA : cc'.LA = cc.LA) (hIb : cc'.IA.b = cc.IA.b) (hIn : cc'.IA.n = cc.IA.n) (hRb : cc'.RA.b = cc.RA.b)
    (hRn : cc'.RA.n = cc.RA.n)
    (hw1 : ∀ j', j' < (tabOf x.k).m → ((rowOf x.k j').vk = 3 ∨ (rowOf x.k j').vk = 4) →
      cc'.IA.W.getD (x.ob + (rowOf x.k j').off) 0#64 = cc.IA.W.getD (x.ob + (rowOf x.k j').off) 0#64 ∧
      cc'.IA.W.getD (x.ob + (rowOf x.k j').off + 1) 0#64 = cc.IA.W.getD (x.ob + (rowOf x.k j').off + 1) 0#64)
    (hw2 : x.k = 5 → ∀ q, x.c.IA.n ≤ q → cc'.IA.W.getD q 0#64 = cc.IA.W.getD q 0#64) :
    FSt x sn' cc' := by
  have eo : ∀ (b : BitVec 64) j', j' < (tabOf x.k).m → ((rowOf x.k j').vk = 3 ∨ (rowOf x.k j').vk = 4) →
      wOff cc'.IA.W b (x.ob + (rowOf x.k j').off) = wOff cc.IA.W b (x.ob + (rowOf x.k j').off) := by
    intro b j' hj' hv'
    unfold wOff; rw [(hw1 j' hj' hv').1]
  have en : ∀ j', j' < (tabOf x.k).m → ((rowOf x.k j').vk = 3 ∨ (rowOf x.k j').vk = 4) →
      wn cc'.IA.W (x.ob + (rowOf x.k j').off + 1) = wn cc.IA.W (x.ob + (rowOf x.k j').off + 1) := by
    intro j' hj' hv'
    show (cc'.IA.W.getD _ 0#64).toNat = (cc.IA.W.getD _ 0#64).toNat
    rw [(hw1 j' hj' hv').2]
  refine ⟨fun j' hj' hv' hb' => ?_, fun j' j'' hj' hj'' hv' hv'' hne hb' hb'' => ?_,
    fun h3 j' hj' hv' hb' => ?_, fun h5 => ?_⟩
  · rw [eo _ j' hj' (Or.inl hv'), en j' hj' (Or.inl hv'), hLA]
    exact h.nl j' hj' hv' (hbits j' hj' (Or.inl hv') hb')
  · rw [eo _ j' hj' (Or.inl hv'), en j' hj' (Or.inl hv'), eo _ j'' hj'' (Or.inl hv''),
      en j'' hj'' (Or.inl hv''), hLA]
    exact h.nl2 j' j'' hj' hj'' hv' hv'' hne (hbits j' hj' (Or.inl hv') hb') (hbits j'' hj'' (Or.inl hv'') hb'')
  · rw [eo _ j' hj' (Or.inr hv'), en j' hj' (Or.inr hv'), hRb, hRn]
    exact h.rl h3 j' hj' hv' (hbits j' hj' (Or.inr hv') hb')
  · obtain ⟨T, hT1, hT2⟩ := h.ind h5
    refine ⟨T, fun j' hj' hv' hb' => ?_, fun j' j'' hj' hj'' hv' hv'' hne hb' hb'' =>
      hT2 j' j'' hj' hj'' hv' hv'' hne (hbits j' hj' (Or.inr hv') hb') (hbits j'' hj'' (Or.inr hv'') hb'')⟩
    obtain ⟨hlf, h1, h2, h3, h4, h6⟩ := hT1 j' hj' hv' (hbits j' hj' (Or.inr hv') hb')
    rw [eo _ j' hj' (Or.inr hv'), en j' hj' (Or.inr hv'), hIb, hLA, hRb, hIn]
    refine ⟨ListFresh.congr (fun q _ => hw2 h5 _ (by omega)) hlf, h1, h2, h3, h4, h6⟩

/-- A word of INDBUF other than the one `setW` writes is kept. -/
private theorem setW_IA_get {k : Nat} {c : Cells} {i q : Nat} {v : BitVec 64} (hq : i ≠ q) :
    (setW k c i v).IA.W.getD q 0#64 = c.IA.W.getD q 0#64 := by
  unfold setW
  split
  · rfl
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hq]

private theorem setW_bases {k : Nat} {c : Cells} {i : Nat} {v : BitVec 64} :
    (setW k c i v).LA = c.LA ∧ (setW k c i v).IA.b = c.IA.b ∧ (setW k c i v).IA.n = c.IA.n ∧
      (setW k c i v).RA.b = c.RA.b ∧ (setW k c i v).RA.n = c.RA.n := by
  unfold setW
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A NAT or a BOOL member written at its word of the block: the lists' words are
other words, and the tops do not move. -/
theorem fst_val {x : OArgs} {sn : Nat} {cc : Cells} {j : Nat} (hk1 : 1 ≤ x.k) (hk5 : x.k ≤ 5)
    (hob : x.ob + blockWords x.k ≤ (areaOf x.k x.c).n) (htr : Tr x.k x.ob x.c cc) (hok : cc.OK)
    (h : FSt x sn cc) (hj : j < (tabOf x.k).m) (hfree : sn.testBit j = false) (hvk : (rowOf x.k j).vk ≤ 2)
    (v : BitVec 64) :
    FSt x (sn ||| 2 ^ j) (setW x.k cc (x.ob + (rowOf x.k j).off) v) := by
  obtain ⟨-, -, -, -, hwj, -⟩ := rows_ok x.k hk1 hk5 j hj
  have hwj1 : width (rowOf x.k j) = 1 := by simp [width, hvk]
  obtain ⟨hLA, hIb, hIn, hRb, hRn⟩ := setW_bases (k := x.k) (c := cc) (i := x.ob + (rowOf x.k j).off) (v := v)
  have hne : ∀ j', ((rowOf x.k j').vk = 3 ∨ (rowOf x.k j').vk = 4) → j ≠ j' := by
    intro j' hv' e; subst e; omega
  refine fst_transfer h (fun j' _ hv' hb' => ?_) hLA hIb hIn hRb hRn (fun j' hj' hv' => ?_) (fun h5 q hq => ?_)
  · have e := hne j' hv'
    simp only [Nat.testBit_or, Nat.testBit_two_pow, e, decide_false, Bool.or_false] at hb'
    exact hb'
  · have e := hne j' hv'
    have hw2 : width (rowOf x.k j') = 2 := by simp [width]; omega
    have hd := rows_disj x.k hk1 hk5 hj hj' e
    rw [hwj1, hw2] at hd
    exact ⟨setW_IA_get (by omega), setW_IA_get (by omega)⟩
  · have hA : areaOf x.k x.c = x.c.IA := by unfold areaOf; split <;> first | omega | rfl
    rw [hA] at hob
    exact setW_IA_get (by omega)

end ConLecheX86.Prove.F1.PiObj
