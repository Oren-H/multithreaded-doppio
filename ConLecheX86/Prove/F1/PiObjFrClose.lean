import ConLecheX86.Prove.F1.PiObjBase

open Kraken.X64

namespace ConLecheX86.Prove.F1.PiObj

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc

/-- The descriptor tables: every NAT-list field of kinds 1, 2, 3 is the word of a required row of value kind 3. -/
private theorem nat_rows_l : ∀ k ∈ [1, 2, 3], ∀ f ∈ natFields k, ∃ j ∈ List.range (tabOf k).m,
    (rowOf k j).vk = 3 ∧ (rowOf k j).off = f ∧ (tabOf k).req.testBit j = true ∧ 1 ≤ f := by
  decide +kernel

private theorem nat_rows {k : Nat} (h1 : 1 ≤ k) (h3 : k ≤ 3) {f : Nat} (hf : f ∈ natFields k) :
    ∃ j, j < (tabOf k).m ∧ (rowOf k j).vk = 3 ∧ (rowOf k j).off = f ∧ (tabOf k).req.testBit j = true ∧ 1 ≤ f := by
  have hk : k ∈ [1, 2, 3] := by simp; omega
  obtain ⟨j, hj, h⟩ := nat_rows_l k hk f hf
  exact ⟨j, List.mem_range.mp hj, h⟩

/-- A required row is among the seen bits. -/
private theorem sn_bit {sn req j : Nat} (h : sn &&& req = req) (hj : req.testBit j = true) :
    sn.testBit j = true := by
  have e := congrArg (fun m => m.testBit j) h
  simp only [Nat.testBit_and, hj, Bool.and_true] at e
  exact e

private theorem getD_set_ne' {W : List (BitVec 64)} {i q : Nat} {v : BitVec 64} (h : i ≠ q) :
    (W.set i v).getD q 0#64 = W.getD q 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

private theorem wOff_set {W : List (BitVec 64)} {i q : Nat} {v b : BitVec 64} (h : i ≠ q) :
    wOff (W.set i v) b q = wOff W b q := by
  unfold wOff; rw [getD_set_ne' h]

private theorem wn_set {W : List (BitVec 64)} {i q : Nat} {v : BitVec 64} (h : i ≠ q) :
    wn (W.set i v) q = wn W q := by
  show ((W.set i v).getD q 0#64).toNat = (W.getD q 0#64).toNat
  rw [getD_set_ne' h]

/-- A list's freshness survives a store below its blocks. -/
private theorem listFresh_set {k : Nat} {W : List (BitVec 64)} {lb rb v : BitVec 64} {i o0 n : Nat}
    {t0 t1 : Tops} (hi : i < o0) (h : ListFresh k W lb rb o0 n t0 t1) : ListFresh k (W.set i v) lb rb o0 n t0 t1 :=
  ListFresh.congr (fun j _ => getD_set_ne' (by omega)) h

/-- **At the close, the block is `Fresh`.** -/
theorem fst_close {x : OArgs} {sn : Nat} {cc : Cells} (hk1 : 1 ≤ x.k) (hk5 : x.k ≤ 5)
    (hob : x.ob + blockWords x.k ≤ (areaOf x.k x.c).n) (htr : Tr x.k x.ob x.c cc) (hok : cc.OK)
    (h : FSt x sn cc) (hreq : sn &&& (tabOf x.k).req = (tabOf x.k).req) :
    Fresh x.k (setW x.k cc x.ob (BitVec.ofNat 64 sn)).IA.W (setW x.k cc x.ob (BitVec.ofNat 64 sn)).IA.b
      (setW x.k cc x.ob (BitVec.ofNat 64 sn)).LA.b (setW x.k cc x.ob (BitVec.ofNat 64 sn)).RA.b x.ob (tops x.c)
      (tops (setW x.k cc x.ob (BitVec.ofNat 64 sn))) := by
  by_cases h4 : x.k = 4
  · rw [fresh_blk (by omega), h4]; exact freshBlk_rule _ _ _ _ _ _
  have e1 : (setW x.k cc x.ob (BitVec.ofNat 64 sn)).IA.W = cc.IA.W.set x.ob (BitVec.ofNat 64 sn) := by
    rw [setW, if_neg h4]
  have e2 : (setW x.k cc x.ob (BitVec.ofNat 64 sn)).IA.b = cc.IA.b := by rw [setW, if_neg h4]
  have e3 : (setW x.k cc x.ob (BitVec.ofNat 64 sn)).LA.b = cc.LA.b := by rw [setW, if_neg h4]
  have e4 : (setW x.k cc x.ob (BitVec.ofNat 64 sn)).RA.b = cc.RA.b := by rw [setW, if_neg h4]
  have e5 : tops (setW x.k cc x.ob (BitVec.ofNat 64 sn)) = tops cc := by rw [setW, if_neg h4]; rfl
  rw [e1, e2, e3, e4, e5]
  rw [areaOf_def, if_neg h4] at hob
  by_cases h5 : x.k = 5
  ·
    rw [h5, fresh_ind]
    have hbw : blockWords x.k = 10 := by rw [h5]; rfl
    obtain ⟨T, hT, hTT⟩ := h.ind h5
    have hm : (tabOf x.k).m = 5 := by rw [h5]; rfl
    have hreq' : ∀ j, j = 1 ∨ j = 3 ∨ j = 4 → sn.testBit j = true := by
      rintro j (rfl | rfl | rfl) <;> exact sn_bit hreq (by rw [h5]; decide)
    have hv : ∀ j, j = 1 ∨ j = 3 ∨ j = 4 → (rowOf x.k j).vk = 4 := by
      rintro j (rfl | rfl | rfl) <;> (rw [h5]; rfl)
    have r4 : (rowOf x.k 4).sub = 1 ∧ (rowOf x.k 4).off = 8 := by rw [h5]; exact ⟨rfl, rfl⟩
    have r1 : (rowOf x.k 1).sub = 2 ∧ (rowOf x.k 1).off = 3 := by rw [h5]; exact ⟨rfl, rfl⟩
    have r3 : (rowOf x.k 3).sub = 3 ∧ (rowOf x.k 3).off = 6 := by rw [h5]; exact ⟨rfl, rfl⟩
    obtain ⟨t1, t2, t3, t4, t5, -⟩ := hT 4 (by omega) (hv 4 (by omega)) (hreq' 4 (by omega))
    obtain ⟨c1, c2, c3, c4, c5, -⟩ := hT 1 (by omega) (hv 1 (by omega)) (hreq' 1 (by omega))
    obtain ⟨s1, s2, s3, s4, s5, -⟩ := hT 3 (by omega) (hv 3 (by omega)) (hreq' 3 (by omega))
    rw [r4.1, r4.2] at t1 t3
    rw [r4.2] at t2
    rw [r1.1, r1.2] at c1 c3
    rw [r1.2] at c2
    rw [r3.1, r3.2] at s1 s3
    rw [r3.2] at s2
    obtain ⟨lTC, iTC⟩ := hTT 4 1 (by omega) (by omega) (hv 4 (by omega)) (hv 1 (by omega)) (by omega)
      (hreq' 4 (by omega)) (hreq' 1 (by omega))
    obtain ⟨lTR, iTR⟩ := hTT 4 3 (by omega) (by omega) (hv 4 (by omega)) (hv 3 (by omega)) (by omega)
      (hreq' 4 (by omega)) (hreq' 3 (by omega))
    obtain ⟨lCR, iCR⟩ := hTT 1 3 (by omega) (by omega) (hv 1 (by omega)) (hv 3 (by omega)) (by omega)
      (hreq' 1 (by omega)) (hreq' 3 (by omega))
    rw [bw1] at t3
    rw [bw2] at c3
    rw [bw3] at s3
    rw [wOff_set (by omega), wOff_set (by omega), wOff_set (by omega), wn_set (by omega), wn_set (by omega),
      wn_set (by omega), show x.ob + 9 = x.ob + 8 + 1 by omega, show x.ob + 4 = x.ob + 3 + 1 by omega,
      show x.ob + 7 = x.ob + 6 + 1 by omega]
    rw [hbw] at hob
    exact indApart_of (listFresh_set (by omega) t1) (listFresh_set (by omega) c1) (listFresh_set (by omega) s1)
      (by omega) (by omega) (by omega) lTC lTR lCR
  ·
    rw [fresh_blk h5]
    have h3 : x.k ≤ 3 := by omega
    refine ⟨fun f hf => ?_, fun f hf f' hf' hne => ?_, fun hk3 => ?_⟩
    · obtain ⟨j, hj, hv, ho, hb, hf1⟩ := nat_rows hk1 h3 hf
      have w := h.nl j hj hv (sn_bit hreq hb)
      rw [ho] at w
      rw [wOff_set (by omega), wn_set (by omega)]
      exact w
    · obtain ⟨j, hj, hv, ho, hb, hf1⟩ := nat_rows hk1 h3 hf
      obtain ⟨j', hj', hv', ho', hb', hf1'⟩ := nat_rows hk1 h3 hf'
      have hjj : j ≠ j' := by intro e; subst e; exact hne (ho.symm.trans ho')
      have w := h.nl2 j j' hj hj' hv hv' hjj (sn_bit hreq hb) (sn_bit hreq hb')
      rw [ho, ho'] at w
      rw [wOff_set (by omega), wn_set (by omega), wOff_set (by omega), wn_set (by omega)]
      exact w
    · have hv : (rowOf x.k 9).vk = 4 := by rw [hk3]; rfl
      have ho : (rowOf x.k 9).off = 12 := by rw [hk3]; rfl
      have w := h.rl hk3 9 (by rw [hk3]; decide) hv (sn_bit hreq (by rw [hk3]; decide))
      rw [ho] at w
      rw [wOff_set (by omega), wn_set (by omega), show x.ob + 13 = x.ob + 12 + 1 by omega]
      exact w

end ConLecheX86.Prove.F1.PiObj
