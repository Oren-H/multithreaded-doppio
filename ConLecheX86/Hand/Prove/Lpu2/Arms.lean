import ConLecheX86.Hand.Prove.Lpu2.Call
import ConLecheX86.Hand.Prove.Lpu2.Cuts
import ConLecheX86.F2.Prove.F9.LpShape

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Lp
open ConLecheX86.Prove.F9.Lp (LpKind kid1 kid2 kid3 K1 K2 isLet kid1_kind kid2_kind kid3_kind)
open ConLecheX86.F2.Prove.F9.Lp (Compound Compound3 rd_lp2 rd_live2 kid1_read kid2_read kid3_read kid1_read3
  kid2_read3 k1_of_c3 k2_of_c3)

namespace ConLecheX86.Hand.Prove.Lpu2

open ConLecheX86.Hand.Prove.Lpu2.Code

/-- A `letE` node has 4 words. -/
private theorem let_words4 {v : Node} (h : isLet v = true) : 4 ≤ v.words := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_)
  all_goals first | exact Bool.noConfusion h | exact Nat.le_refl 4

/-- The caller's frame around a call from an arm (`s` = the state at the arm's cut, `s.rsp = t.rsp - 24`): the three
pushed words, the return address and `R`. -/
private def ArmFr (R : SepProp) (ra : Int64) (t s : MachineData) : SepProp :=
  ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R

private theorem armAny {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

private theorem armAnyFr {R : SepProp} {ra : Int64} {t s : MachineData} {m : Mem 64}
    (hm : m ⊨ anyHeap ∗ ArmFr R ra t s) : m ⊨ anyHeap ∗ R := by
  simp only [ArmFr] at hm; exact armAny (armAny (armAny (armAny hm)))

/-- The code of `lpu2_go`, block by block. -/
private abbrev codeA : Program :=
  j0 ++ j1 ++ j2 ++ j3 ++ j4 ++ j5 ++ j6 ++ j7 ++ j8 ++ j9 ++ j10 ++ j11 ++ j12 ++ j13 ++ j14 ++ j15 ++ j16 ++
    j17 ++ j18 ++ j19 ++ j20 ++ j21 ++ j22 ++ j23 ++ j24 ++ j25 ++ j26 ++ j27

/-- The used names of two children: the union of theirs. -/
private theorem uAll_two (U : Handle → Option (List Handle)) (a b : Handle) :
    uAll U [a, b] = cat2 (U a) (U b) := by
  rw [uAll, uAll_single]

variable [XHost]

set_option maxHeartbeats 1000000 in
/-- **`lpu2_go__c3`'s region**: the first child of a 12-byte node (unit `h + 1`), called if its `hasLP` bit is set,
then the second child's handle (unit `h + 2`) into `edi`, on to `lpu2_go__last`. -/
theorem r_c3 {k : Nat} (hk : XInfixAt codeGo k) (x : U2Args)
    (hb : (lpu2Q fun y _ => y.h < x.h).Meets 0 (Kraken.Labels.label! "lpu2_go")) (R : SepProp) (ra : Int64)
    (t : MachineData) (v : Node) :
    (u2cuts x R ra t).Region (lpu2C.Outcome 0 x R ra t) (.c3 v) := by
  have hk : XInfixAt codeA k := hk
  xenter hk
  obtain ⟨⟨hrs, hbx3, h143, h153, hbp, hdf, hkept⟩, hent, hv, harm, hr13, hr12⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, hdi, hwf, har, ⟨v', hv', hkd'⟩, hlp, hU, hinv, hdict, hwl, hinv2, hdict2, hwl2, hlo,
    hRb⟩, ⟨hrB, hrL, hrR, hrT, hwD, hwS, hsa⟩, hal16, hlim, hretT⟩ := hent0
  obtain ⟨hc3, hkids⟩ := id harm
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h143]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h153]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.R := by rw [hbx3]; exact hbx
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hrs]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hrs.symm
  have hlive := rd_live2 hwf har hv
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
  have hh1 : s.regs.rbp.toBitVec.toNat + 1 < x.us.length := by rw [hbp]; simp only [Handle] at *; lia
  have hh2 : s.regs.rbp.toBitVec.toNat + 2 < x.us.length := by rw [hbp]; simp only [Handle] at *; lia
  obtain ⟨hk1r, hk1lt⟩ := kid1_read3 hwf.toWF har hv hc3
  obtain ⟨hk2r, hk2lt⟩ := kid2_read3 hwf.toWF har hv hc3
  obtain ⟨w1, hw1, hkd1⟩ := kid1_kind hwf.toWF hv (k1_of_c3 hc3)
  have hix1 : (BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 1) 0#32)).toNat = kid1 v := by
    rw [hbp, hk1r]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; simp only [Handle] at *; lia
  have hix2 : (BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat = kid2 v := by
    rw [hbp, hk2r]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; simp only [Handle] at *; lia
  have hb1 : (BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 1) 0#32)).toNat < x.us.length := by
    rw [hix1]; simp only [Handle] at *; lia
  have hw1' : x.st.node? (BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 1) 0#32)).toNat = some w1 := by
    rw [hix1]; exact hw1
  have hrB0 := hrB
  simp only [Mem3, U2Cells]
  rw [e1, e2, e3, e0, ← h15s]
  rw [← h15s] at hrB
  have hneed : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hsa.below (n := 32) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hmem3 : ∀ (D2 : List Handle) (dw2 : List (BitVec 32)) (ws2 : List (BitVec 64)) m,
      m ⊨ U2Cells x D2 dw2 ws2 s.regs.rsp.toBitVec ∗ ArmFr R ra t s → m ⊨ Mem3 x R ra t D2 dw2 ws2 := by
    intro D2 dw2 ws2 m hm
    simp only [Mem3, U2Cells, ArmFr] at hm ⊢
    rw [e1, e2, e3, e0]
    xsep hm
  have hfr : ∀ s2 : MachineData, s2.regs.rsp = s.regs.rsp → s2.regs.rbx = s.regs.rbx →
      s2.regs.r14 = s.regs.r14 → s2.regs.r15 = s.regs.r15 → s2.regs.rbp = s.regs.rbp →
      s2.df = false → FrN 24 x t s2 := by
    intro s2 h1 h2 h4 h5 h6 h7
    exact ⟨by rw [h1, hrs], h2.trans hbx3, h4.trans h143, h5.trans h153, by rw [h6]; exact hbp, h7, Kept.intro⟩
  have hpre2 : kidsU v = [kid1 v] ++ [kid2 v] := hkids
  xrun hk
  rotate_left
  · have hlp1 : x.st.hasLP (kid1 v) = false := by rw [← hix1]; exact (rd_lp2 har hw1').1 ‹_›
    xcut (.last v [kid1 v] (kid2 v) x.D2 x.dw2 x.ws2)
    · refine ⟨hfr _ rfl rfl rfl rfl rfl hdf, hent, hv, Or.inr hc3, hpre2, hix2,
        ⟨List.prefix_refl _, hdict2, hwl2, hinv2⟩, ?_⟩
      rw [uAll_single, UsedSpec.cut hU hw1 hkd1 hlp1, hr13, hr12]
      exact Claim2.nil x.D x.D2
    · exact hmem3 x.D2 x.dw2 x.ws2 m (by simp only [U2Cells, ArmFr]; rw [← h15s]; xsep hm)
  · have hbit := ‹(_ == _) = false›
    have hlp1 : x.st.hasLP (kid1 v) = true := by
      cases hc : x.st.hasLP (kid1 v)
      · rw [← hix1] at hc
        exact absurd ((rd_lp2 har hw1').2 hc) (by simpa using hbit)
      · rfl
    refine wpS_callU2 (F := ArmFr R ra t s) (by xtgt) hb { x with h := kid1 v } ?_ ?_ ?_ hrB0 hrL hrR hrT hwD hwS
      hneed harea hal0 hdf ?_ ?_
    · simp only [U2Cells, ArmFr]
      rw [← h15s]
      xent
    · refine ⟨?_, ?_, ?_, ?_, hwf, har, ⟨w1, hw1, hkd1⟩, hlp1, hU, hinv, hdict, hwl, hinv2, hdict2, hwl2, hlo, hRb⟩
      · simpa [callEntry, Reg64s.get64, Reg64s.set64] using h14s
      · simpa [callEntry, Reg64s.get64, Reg64s.set64] using h15s
      · simpa [callEntry, Reg64s.get64, Reg64s.set64] using hbxs
      · simpa [callEntry, Reg64s.get64, Reg64s.set64] using hix1
    · show kid1 v < x.h
      exact hk1lt
    · intro s2 D2' dw2' ws2' hpost
      obtain ⟨hpre', hdict', hwl', hinv', hcl'⟩ := hpost
      simp only [U2Cells, ArmFr]
      rw [← h15s]
      xrun hk
      xcut (.last v [kid1 v] (kid2 v) D2' dw2' ws2')
      · refine ⟨hfr _ rfl rfl rfl rfl rfl rfl, hent, hv, Or.inr hc3, hpre2, hix2, ⟨hpre', hdict', hwl', hinv'⟩, ?_⟩
        rw [uAll_single]
        exact hcl'
      · exact hmem3 D2' dw2' ws2' m (by simp only [U2Cells, ArmFr]; rw [← h15s]; xsep hm)
    · intro ra' a' s' hg ha hm'
      exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h143 h153 hkept, ha⟩,
        armAnyFr hm'⟩))

set_option maxHeartbeats 1000000 in
/-- **`lpu2_go__two`'s region**: the first child of a `max` or `imax` (unit `h + 2`), called if its `hasLP` bit is
set, then the second child's handle (unit `h + 3`) into `edi`, on to `lpu2_go__last`. -/
theorem r_two {k : Nat} (hk : XInfixAt codeGo k) (x : U2Args)
    (hb : (lpu2Q fun y _ => y.h < x.h).Meets 0 (Kraken.Labels.label! "lpu2_go")) (R : SepProp) (ra : Int64)
    (t : MachineData) (v : Node) :
    (u2cuts x R ra t).Region (lpu2C.Outcome 0 x R ra t) (.two v) := by
  have hk : XInfixAt codeA k := hk
  xenter hk
  obtain ⟨⟨hrs, hbx3, h143, h153, hbp, hdf, hkept⟩, hent, hv, harm, hr13, hr12⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, hdi, hwf, har, ⟨v', hv', hkd'⟩, hlp, hU, hinv, hdict, hwl, hinv2, hdict2, hwl2, hlo,
    hRb⟩, ⟨hrB, hrL, hrR, hrT, hwD, hwS, hsa⟩, hal16, hlim, hretT⟩ := hent0
  obtain ⟨hcp, hk1, hk2, hkids⟩ := id harm
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h143]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h153]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.R := by rw [hbx3]; exact hbx
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hrs]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hrs.symm
  have hlive := rd_live2 hwf har hv
  have hu := ConLecheX86.F2.Prove.F9.Lp.compound_units hcp
  have hw2 : 2 ≤ v.words := by unfold Node.words; split <;> (try split) <;> lia
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
  have hh2 : s.regs.rbp.toBitVec.toNat + 2 < x.us.length := by rw [hbp]; simp only [Handle] at *; lia
  have hh3 : s.regs.rbp.toBitVec.toNat + 3 < x.us.length := by rw [hbp]; simp only [Handle] at *; lia
  obtain ⟨hk1r, hk1lt⟩ := kid1_read hwf.toWF har hv hcp hk1
  obtain ⟨hk2r, hk2lt⟩ := kid2_read hwf.toWF har hv hcp hk2
  obtain ⟨w1, hw1, hkd1⟩ := kid1_kind hwf.toWF hv hk1
  have hix1 : (BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat = kid1 v := by
    rw [hbp, hk1r]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; simp only [Handle] at *; lia
  have hix2 : (BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat = kid2 v := by
    rw [hbp, hk2r]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; simp only [Handle] at *; lia
  have hb1 : (BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat < x.us.length := by
    rw [hix1]; simp only [Handle] at *; lia
  have hw1' : x.st.node? (BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat = some w1 := by
    rw [hix1]; exact hw1
  have hrB0 := hrB
  simp only [Mem3, U2Cells]
  rw [e1, e2, e3, e0, ← h15s]
  rw [← h15s] at hrB
  have hneed : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hsa.below (n := 32) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hmem3 : ∀ (D2 : List Handle) (dw2 : List (BitVec 32)) (ws2 : List (BitVec 64)) m,
      m ⊨ U2Cells x D2 dw2 ws2 s.regs.rsp.toBitVec ∗ ArmFr R ra t s → m ⊨ Mem3 x R ra t D2 dw2 ws2 := by
    intro D2 dw2 ws2 m hm
    simp only [Mem3, U2Cells, ArmFr] at hm ⊢
    rw [e1, e2, e3, e0]
    xsep hm
  have hfr : ∀ s2 : MachineData, s2.regs.rsp = s.regs.rsp → s2.regs.rbx = s.regs.rbx →
      s2.regs.r14 = s.regs.r14 → s2.regs.r15 = s.regs.r15 → s2.regs.rbp = s.regs.rbp →
      s2.df = false → FrN 24 x t s2 := by
    intro s2 h1 h2 h4 h5 h6 h7
    exact ⟨by rw [h1, hrs], h2.trans hbx3, h4.trans h143, h5.trans h153, by rw [h6]; exact hbp, h7, Kept.intro⟩
  have hpre2 : kidsU v = [kid1 v] ++ [kid2 v] := hkids
  xrun hk
  rotate_left
  · have hlp1 : x.st.hasLP (kid1 v) = false := by rw [← hix1]; exact (rd_lp2 har hw1').1 ‹_›
    xcut (.last v [kid1 v] (kid2 v) x.D2 x.dw2 x.ws2)
    · refine ⟨hfr _ rfl rfl rfl rfl rfl hdf, hent, hv, Or.inl hcp, hpre2, hix2,
        ⟨List.prefix_refl _, hdict2, hwl2, hinv2⟩, ?_⟩
      rw [uAll_single, UsedSpec.cut hU hw1 hkd1 hlp1, hr13, hr12]
      exact Claim2.nil x.D x.D2
    · exact hmem3 x.D2 x.dw2 x.ws2 m (by simp only [U2Cells, ArmFr]; rw [← h15s]; xsep hm)
  · have hbit := ‹(_ == _) = false›
    have hlp1 : x.st.hasLP (kid1 v) = true := by
      cases hc : x.st.hasLP (kid1 v)
      · rw [← hix1] at hc
        exact absurd ((rd_lp2 har hw1').2 hc) (by simpa using hbit)
      · rfl
    refine wpS_callU2 (F := ArmFr R ra t s) (by xtgt) hb { x with h := kid1 v } ?_ ?_ ?_ hrB0 hrL hrR hrT hwD hwS
      hneed harea hal0 hdf ?_ ?_
    · simp only [U2Cells, ArmFr]
      rw [← h15s]
      xent
    · refine ⟨?_, ?_, ?_, ?_, hwf, har, ⟨w1, hw1, hkd1⟩, hlp1, hU, hinv, hdict, hwl, hinv2, hdict2, hwl2, hlo, hRb⟩
      · simpa [callEntry, Reg64s.get64, Reg64s.set64] using h14s
      · simpa [callEntry, Reg64s.get64, Reg64s.set64] using h15s
      · simpa [callEntry, Reg64s.get64, Reg64s.set64] using hbxs
      · simpa [callEntry, Reg64s.get64, Reg64s.set64] using hix1
    · show kid1 v < x.h
      exact hk1lt
    · intro s2 D2' dw2' ws2' hpost
      obtain ⟨hpre', hdict', hwl', hinv', hcl'⟩ := hpost
      simp only [U2Cells, ArmFr]
      rw [← h15s]
      xrun hk
      xcut (.last v [kid1 v] (kid2 v) D2' dw2' ws2')
      · refine ⟨hfr _ rfl rfl rfl rfl rfl rfl, hent, hv, Or.inl hcp, hpre2, hix2, ⟨hpre', hdict', hwl', hinv'⟩, ?_⟩
        rw [uAll_single]
        exact hcl'
      · exact hmem3 D2' dw2' ws2' m (by simp only [U2Cells, ArmFr]; rw [← h15s]; xsep hm)
    · intro ra' a' s' hg ha hm'
      exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h143 h153 hkept, ha⟩,
        armAnyFr hm'⟩))

set_option maxHeartbeats 1000000 in
/-- **`lpu2_go__let`'s region**: the first two children of a `letE` (units `h + 2`, `h + 3`), each called if its
`hasLP` bit is set, the second's masks OR-ed in, then the third child's handle (unit `h + 6`) into `edi`, on to
`lpu2_go__last`. -/
theorem r_lett {k : Nat} (hk : XInfixAt codeGo k) (x : U2Args)
    (hb : (lpu2Q fun y _ => y.h < x.h).Meets 0 (Kraken.Labels.label! "lpu2_go")) (R : SepProp) (ra : Int64)
    (t : MachineData) (v : Node) :
    (u2cuts x R ra t).Region (lpu2C.Outcome 0 x R ra t) (.lett v) := by
  have hk : XInfixAt codeA k := hk
  xenter hk
  obtain ⟨⟨hrs, hbx3, h143, h153, hbp, hdf, hkept⟩, hent, hv, harm, hr13, hr12⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, hdi, hwf, har, ⟨v', hv', hkd'⟩, hlp, hU, hinv, hdict, hwl, hinv2, hdict2, hwl2, hlo,
    hRb⟩, ⟨hrB, hrL, hrR, hrT, hwD, hwS, hsa⟩, hal16, hlim, hretT⟩ := hent0
  obtain ⟨hcp, hk1, hk2, hlet, hkids⟩ := id harm
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h143]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h153]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.R := by rw [hbx3]; exact hbx
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hrs]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hrs.symm
  have hlive := rd_live2 hwf har hv
  have hu := ConLecheX86.F2.Prove.F9.Lp.compound_units hcp
  have hw4 : 4 ≤ v.words := let_words4 hlet
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
  have hh2 : s.regs.rbp.toBitVec.toNat + 2 < x.us.length := by rw [hbp]; simp only [Handle] at *; lia
  have hh3 : s.regs.rbp.toBitVec.toNat + 3 < x.us.length := by rw [hbp]; simp only [Handle] at *; lia
  have hh6 : s.regs.rbp.toBitVec.toNat + 6 < x.us.length := by rw [hbp]; simp only [Handle] at *; lia
  obtain ⟨hk1r, hk1lt⟩ := kid1_read hwf.toWF har hv hcp hk1
  obtain ⟨hk2r, hk2lt⟩ := kid2_read hwf.toWF har hv hcp hk2
  obtain ⟨hk3r, hk3lt⟩ := kid3_read hwf.toWF har hv hlet
  obtain ⟨w1, hw1, hkd1⟩ := kid1_kind hwf.toWF hv hk1
  obtain ⟨w2, hw2, hkd2⟩ := kid2_kind hwf.toWF hv hk2
  have hix1 : (BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat = kid1 v := by
    rw [hbp, hk1r]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; simp only [Handle] at *; lia
  have hix2 : (BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat = kid2 v := by
    rw [hbp, hk2r]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; simp only [Handle] at *; lia
  have hix3 : (BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 6) 0#32)).toNat = kid3 v := by
    rw [hbp, hk3r]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; simp only [Handle] at *; lia
  have hb1 : (BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat < x.us.length := by
    rw [hix1]; simp only [Handle] at *; lia
  have hb2 : (BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat < x.us.length := by
    rw [hix2]; simp only [Handle] at *; lia
  have hw1' : x.st.node? (BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat = some w1 := by
    rw [hix1]; exact hw1
  have hw2' : x.st.node? (BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat = some w2 := by
    rw [hix2]; exact hw2
  have hrB0 := hrB
  simp only [Mem3, U2Cells]
  rw [e1, e2, e3, e0, ← h15s]
  rw [← h15s] at hrB
  have hneed : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hsa.below (n := 32) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hmem3 : ∀ (D2 : List Handle) (dw2 : List (BitVec 32)) (ws2 : List (BitVec 64)) m,
      m ⊨ U2Cells x D2 dw2 ws2 s.regs.rsp.toBitVec ∗ ArmFr R ra t s → m ⊨ Mem3 x R ra t D2 dw2 ws2 := by
    intro D2 dw2 ws2 m hm
    simp only [Mem3, U2Cells, ArmFr] at hm ⊢
    rw [e1, e2, e3, e0]
    xsep hm
  have hfr : ∀ s2 : MachineData, s2.regs.rsp = s.regs.rsp → s2.regs.rbx = s.regs.rbx →
      s2.regs.r14 = s.regs.r14 → s2.regs.r15 = s.regs.r15 → s2.regs.rbp = s.regs.rbp →
      s2.df = false → FrN 24 x t s2 := by
    intro s2 h1 h2 h4 h5 h6 h7
    exact ⟨by rw [h1, hrs], h2.trans hbx3, h4.trans h143, h5.trans h153, by rw [h6]; exact hbp, h7, Kept.intro⟩
  have hpre3 : kidsU v = [kid1 v, kid2 v] ++ [kid3 v] := hkids
  have hlp2c : (x.us.getD (BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat 0#32 &&&
      512#32 = 0#32) → x.st.hasLP (kid2 v) = false := by
    intro h; rw [← hix2]; exact (rd_lp2 har hw2').1 h
  have hlp2s : ((x.us.getD (BitVec.setWidth 64 (x.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat 0#32 &&&
      512#32) == 0#32) = false → x.st.hasLP (kid2 v) = true := by
    intro hbit
    cases hc : x.st.hasLP (kid2 v)
    · rw [← hix2] at hc
      exact absurd ((rd_lp2 har hw2').2 hc) (by simpa using hbit)
    · rfl
  xrun hk
  rotate_right
  · have hlp1 : x.st.hasLP (kid1 v) = false := by rw [← hix1]; exact (rd_lp2 har hw1').1 ‹_›
    have hlp2 : x.st.hasLP (kid2 v) = false := hlp2c (by assumption)
    xcut (.last v [kid1 v, kid2 v] (kid3 v) x.D2 x.dw2 x.ws2)
    · refine ⟨hfr _ rfl rfl rfl rfl rfl hdf, hent, hv, Or.inl hcp, hpre3, hix3,
        ⟨List.prefix_refl _, hdict2, hwl2, hinv2⟩, ?_⟩
      rw [uAll_two, UsedSpec.cut hU hw1 hkd1 hlp1, UsedSpec.cut hU hw2 hkd2 hlp2, cat2_nil_left, hr13, hr12]
      exact Claim2.nil x.D x.D2
    · exact hmem3 x.D2 x.dw2 x.ws2 m (by simp only [U2Cells, ArmFr]; rw [← h15s]; xsep hm)
  rotate_left
  · have hlp1 : x.st.hasLP (kid1 v) = false := by rw [← hix1]; exact (rd_lp2 har hw1').1 ‹_›
    have hlp2 : x.st.hasLP (kid2 v) = true := hlp2s (by assumption)
    refine wpS_callU2 (F := ArmFr R ra t s) (by xtgt) hb { x with h := kid2 v } ?_ ?_ ?_ hrB0 hrL hrR hrT hwD hwS
      hneed harea hal0 hdf ?_ ?_
    · simp only [U2Cells, ArmFr]
      rw [← h15s]
      xent
    · refine ⟨?_, ?_, ?_, ?_, hwf, har, ⟨w2, hw2, hkd2⟩, hlp2, hU, hinv, hdict, hwl, hinv2, hdict2, hwl2, hlo, hRb⟩
      · simpa [callEntry, Reg64s.get64, Reg64s.set64] using h14s
      · simpa [callEntry, Reg64s.get64, Reg64s.set64] using h15s
      · simpa [callEntry, Reg64s.get64, Reg64s.set64] using hbxs
      · simpa [callEntry, Reg64s.get64, Reg64s.set64] using hix2
    · show kid2 v < x.h
      exact hk2lt
    · intro s2 D2' dw2' ws2' hpost
      obtain ⟨hpre', hdict', hwl', hinv', hcl'⟩ := hpost
      simp only [U2Cells, ArmFr]
      rw [← h15s]
      xrun hk
      xcut (.last v [kid1 v, kid2 v] (kid3 v) D2' dw2' ws2')
      · refine ⟨hfr _ rfl rfl rfl rfl rfl rfl, hent, hv, Or.inl hcp, hpre3, hix3, ⟨hpre', hdict', hwl', hinv'⟩, ?_⟩
        have h1 : Claim2 x.D D2' (x.U (kid1 v)) s.regs.r13.toBitVec s.regs.r12.toBitVec := by
          rw [hr13, hr12, UsedSpec.cut hU hw1 hkd1 hlp1]; exact Claim2.nil x.D D2'
        rw [uAll_two]
        exact Claim2.cat h1 hcl'
      · exact hmem3 D2' dw2' ws2' m (by simp only [U2Cells, ArmFr]; rw [← h15s]; xsep hm)
    · intro ra' a' s' hg ha hm'
      exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h143 h153 hkept, ha⟩,
        armAnyFr hm'⟩))
  · have hbit := ‹(_ == _) = false›
    have hlp1 : x.st.hasLP (kid1 v) = true := by
      cases hc : x.st.hasLP (kid1 v)
      · rw [← hix1] at hc
        exact absurd ((rd_lp2 har hw1').2 hc) (by simpa using hbit)
      · rfl
    refine wpS_callU2 (F := ArmFr R ra t s) (by xtgt) hb { x with h := kid1 v } ?_ ?_ ?_ hrB0 hrL hrR hrT hwD hwS
      hneed harea hal0 hdf ?_ ?_
    · simp only [U2Cells, ArmFr]
      rw [← h15s]
      xent
    · refine ⟨?_, ?_, ?_, ?_, hwf, har, ⟨w1, hw1, hkd1⟩, hlp1, hU, hinv, hdict, hwl, hinv2, hdict2, hwl2, hlo, hRb⟩
      · simpa [callEntry, Reg64s.get64, Reg64s.set64] using h14s
      · simpa [callEntry, Reg64s.get64, Reg64s.set64] using h15s
      · simpa [callEntry, Reg64s.get64, Reg64s.set64] using hbxs
      · simpa [callEntry, Reg64s.get64, Reg64s.set64] using hix1
    · show kid1 v < x.h
      exact hk1lt
    · intro s2 D2' dw2' ws2' hpost
      obtain ⟨hpre', hdict', hwl', hinv', hcl'⟩ := hpost
      simp only [U2Cells, ArmFr]
      rw [← h15s]
      xrun hk
      rotate_left
      · have hlp2 : x.st.hasLP (kid2 v) = false := hlp2c (by assumption)
        xcut (.last v [kid1 v, kid2 v] (kid3 v) D2' dw2' ws2')
        · refine ⟨hfr _ rfl rfl rfl rfl rfl rfl, hent, hv, Or.inl hcp, hpre3, hix3, ⟨hpre', hdict', hwl', hinv'⟩, ?_⟩
          rw [uAll_two, UsedSpec.cut hU hw2 hkd2 hlp2, cat2_nil_right]
          exact hcl'
        · exact hmem3 D2' dw2' ws2' m (by simp only [U2Cells, ArmFr]; rw [← h15s]; xsep hm)
      · have hlp2 : x.st.hasLP (kid2 v) = true := hlp2s (by assumption)
        refine wpS_callU2 (F := ArmFr R ra t s) (by xtgt) hb
          { x with h := kid2 v, D2 := D2', dw2 := dw2', ws2 := ws2' }
          ?_ ?_ ?_ hrB0 hrL hrR hrT hwD hwS hneed harea hal0 rfl ?_ ?_
        · simp only [U2Cells, ArmFr]
          rw [← h15s]
          xent
        · refine ⟨?_, ?_, ?_, ?_, hwf, har, ⟨w2, hw2, hkd2⟩, hlp2, hU, hinv, hdict, hwl, hinv', hdict', hwl', hlo,
            hRb⟩
          · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using h14s
          · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using h15s
          · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using hbxs
          · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using hix2
        · show kid2 v < x.h
          exact hk2lt
        · intro s3 D2'' dw2'' ws2'' hpost
          obtain ⟨hpre'', hdict'', hwl'', hinv'', hcl''⟩ := hpost
          simp only [U2Cells, ArmFr]
          rw [← h15s]
          xrun hk
          xcut (.last v [kid1 v, kid2 v] (kid3 v) D2'' dw2'' ws2'')
          · refine ⟨hfr _ rfl rfl rfl rfl rfl rfl, hent, hv, Or.inl hcp, hpre3, hix3,
              ⟨hpre'.trans hpre'', hdict'', hwl'', hinv''⟩, ?_⟩
            rw [uAll_two]
            exact Claim2.cat (hcl'.prefix hpre'' hinv''.nodup) hcl''
          · exact hmem3 D2'' dw2'' ws2'' m (by simp only [U2Cells, ArmFr]; rw [← h15s]; xsep hm)
        · intro ra' a' s' hg ha hm'
          exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h143 h153 hkept, ha⟩,
            armAnyFr hm'⟩))
    · intro ra' a' s' hg ha hm'
      exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h143 h153 hkept, ha⟩,
        armAnyFr hm'⟩))

end ConLecheX86.Hand.Prove.Lpu2
