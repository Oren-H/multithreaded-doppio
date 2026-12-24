import ConLecheX86.F2.Prove.F9.UnTopC
import ConLecheX86.F2.Prove.F9.UnCall
import ConLecheX86.F2.Prove.F9.CrTop
import ConLecheX86.Hand.Memo.RangeNum
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.F2.Prove.F9.UwCode
open ConLecheX86.F2.Prove.F9.Uc.CrForm
open ConLecheX86.F2.Prove.F9.Cr (MOK)
open ConLecheX86.F2.Prove.F9.Cr.Top (start_mok cleared_mok)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc numW)
open ConLecheX86.F2.Prove.Walk.Wn.Key (bwClearC raise_lt raise_ge)
open ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.F9.Un.Top

variable [XHost]

theorem wpS_callClear {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {S : BitVec 64}
    {c : NumSt} (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec) (hc : bwClearC.Meets 64 f)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 72) 72 ∗ (NumCells S ⟨0, c.old, c.wn, c.wk⟩ ∗ F)) (h14 : s.regs.r14.toBitVec = S) (hno : NumOK c) (hS : WrOK S 4096) (hN : NumAcc S)
    (hstk : StackAt 64 (s.regs.rsp.toBitVec - 8#64)) (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ s' : MachineData, c.wk.turn.toNat + 1 < 2 ^ 32 →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 72) 72 ∗ (NumCells S c.cleared ∗ F))))
    (hend : ∀ (a' : Int64) (s' : MachineData), a' = Kraken.Labels.label! "cl_exhausted" → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  subst h14
  have hr : ∀ x : Int64, (callEntry s x).noMem.regs.r14 = s.regs.r14 := fun _ => rfl
  have hr5 : ∀ x : Int64, (callEntry s x).noMem.regs.r15 = s.regs.r15 := fun _ => rfl
  have hp : ∀ x t, bwClearC.pre x t = NumCells t.regs.r14.toBitVec x := fun _ _ => rfl
  refine wpS_callR' htgt hc (x := ⟨0, c.old, c.wn, c.wk⟩) (F := F) (D := 72) (by lia) (by lia) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  · rw [hp, hr]; exact hmem
  · show c.wn.length = _ ∧ ConLecheX86.F2.Prove.Walk.Wn.NumGeom (callEntry s 0).noMem.regs.r14.toBitVec
    rw [hr]; exact ⟨hno.len, hN.2.1⟩
  · intro s' _ mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [bwClearC] at hh1
    rw [hr, sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨-, -, -, -, -, -, -, ht⟩, hh1⟩ := hh1
    exact hret s' ht mm ⟨hh, hh1, hh2⟩
  · intro ra a' s' he hm
    obtain ⟨e1, e2, e3, e4, -⟩ := he
    exact hend a' s' e1 (e2.trans (hr ra)) (e3.trans (hr5 ra)) e4 hm
  · show WrOK (callEntry s 0).noMem.regs.r14.toBitVec 4096 ∧ WrOK ((callEntry s 0).noMem.regs.r14.toBitVec + _) _
    rw [hr]; exact ⟨hS, hN.1⟩
  · exact hstk

set_option maxHeartbeats 2000000 in
theorem r_str {k : Nat} (hk : XInfixAt code_top k) (hcl : bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear")) (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) (f : Nat) :
    (cuts x R ra t).Region (ucTopN.Outcome 0 x R ra t) (.str c f) := by
  xenter hk
  obtain ⟨hfr, hent, hcls, hno, hfl⟩ := hpre
  obtain ⟨hbx, hsp, hbp, h14, h15, hdf, hkept⟩ := id hfr
  obtain ⟨⟨htop, -, h112⟩, ⟨hacc, hN⟩, hal16, -⟩ := id hent
  have hS : WrOK x.S 4096 := hacc.1.state
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h14]; exact htop.1
  have hrt := t.regs.rsp.toBitVec.isLt
  have e40 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hw : WrOK (s.regs.r14.toBitVec + 3640#64) 4 := by rw [h14s]; exact hS.sub 3640 4 (by decide)
  obtain ⟨F, hF⟩ := rest_room x ra t f h112
  rw [hF, ← h14s, ← hsp]
  generalize hM : memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 72) 72 = M
  simp only [NumCells]
  generalize hN0 : numW c.num = n0
  xrun hk
  ·
    have hnc : c.num + 1 < 2 ^ 16 := raise_lt hno.num (by rw [hN0]; assumption)
    xcut (.go1 { c with num := c.num + 1 } f)
    · exact ⟨hfr, hent, hcls, start_mok _ hno hnc, hfl⟩
    · rw [hF, ← h14s, ← hsp, hM]
      simp only [NumCells]
      rw [← Range.numW_succ hnc, hN0]
      xsep hm
  ·
    have hc : ¬ c.num + 1 < 2 ^ 16 := raise_ge hno.num (by rw [hN0]; assumption)
    rw [show n0 + 65536#32 = numW 0 by rw [← hN0]; exact Range.numW_last hno.num hc]
    refine wpS_callClear (S := s.regs.r14.toBitVec) (c := c) (F := F ∗ R) (by xtgt) hcl ?_ rfl hno (by rw [h14s]; exact hS) (by rw [h14s]; exact hN) ?_ ?_ hdf ?_ ?_
    · show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 72) 72 ∗ _
      rw [hM]
      simp only [NumCells]
      xent
    · show StackAt 64 (s.regs.rsp.toBitVec - 8#64)
      have hb := (hacc.2.2.2.2.2.2.2.below (n := 48) (by lia)).guard (slack := 64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hb
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      lia
    · intro s' ht
      show wpS _ _ _ _ (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 72) 72 ∗ _))
      rw [hM]
      generalize hNc : NumCells s.regs.r14.toBitVec c.cleared = N
      xrun hk
      xcut (.go1 c.cleared f)
      · exact ⟨⟨hbx, hsp, hbp, h14, h15, rfl, hkept⟩, hent, hcls, cleared_mok _ hno ht, hfl⟩
      · rw [hF, ← h14s, ← hsp, hM, hNc]
        xsep hm
    · intro a' s' ha g14 g15 gdf hm
      subst ha
      refine Runs.done (Or.inl (top_end ⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, g14.trans h14, g15.trans h15, gdf, Kept.intro⟩ (Or.inl rfl) ?_))
      rw [← sepConj_assoc] at hm
      exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

set_option maxHeartbeats 2000000 in
theorem r_men {k : Nat} (hk : XInfixAt code_top k) (hcl : bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear")) (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) (f : Nat) :
    (cuts x R ra t).Region (ucTopN.Outcome 0 x R ra t) (.men c f) := by
  xenter hk
  obtain ⟨hfr, hent, hcls, hno, hfl⟩ := hpre
  obtain ⟨hbx, hsp, hbp, h14, h15, hdf, hkept⟩ := id hfr
  obtain ⟨⟨htop, -, h112⟩, ⟨hacc, hN⟩, hal16, -⟩ := id hent
  have hS : WrOK x.S 4096 := hacc.1.state
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h14]; exact htop.1
  have hrt := t.regs.rsp.toBitVec.isLt
  have e40 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hw : WrOK (s.regs.r14.toBitVec + 3640#64) 4 := by rw [h14s]; exact hS.sub 3640 4 (by decide)
  obtain ⟨F, hF⟩ := rest_room x ra t f h112
  rw [hF, ← h14s, ← hsp]
  generalize hM : memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 72) 72 = M
  simp only [NumCells]
  generalize hN0 : numW c.num = n0
  xrun hk
  ·
    have hnc : c.num + 1 < 2 ^ 16 := raise_lt hno.num (by rw [hN0]; assumption)
    xcut (.go2 { c with num := c.num + 1 } f)
    · exact ⟨hfr, hent, hcls, start_mok _ hno hnc, hfl⟩
    · rw [hF, ← h14s, ← hsp, hM]
      simp only [NumCells]
      rw [← Range.numW_succ hnc, hN0]
      xsep hm
  ·
    have hc : ¬ c.num + 1 < 2 ^ 16 := raise_ge hno.num (by rw [hN0]; assumption)
    rw [show n0 + 65536#32 = numW 0 by rw [← hN0]; exact Range.numW_last hno.num hc]
    refine wpS_callClear (S := s.regs.r14.toBitVec) (c := c) (F := F ∗ R) (by xtgt) hcl ?_ rfl hno (by rw [h14s]; exact hS) (by rw [h14s]; exact hN) ?_ ?_ hdf ?_ ?_
    · show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 72) 72 ∗ _
      rw [hM]
      simp only [NumCells]
      xent
    · show StackAt 64 (s.regs.rsp.toBitVec - 8#64)
      have hb := (hacc.2.2.2.2.2.2.2.below (n := 48) (by lia)).guard (slack := 64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hb
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      lia
    · intro s' ht
      show wpS _ _ _ _ (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 72) 72 ∗ _))
      rw [hM]
      generalize hNc : NumCells s.regs.r14.toBitVec c.cleared = N
      xrun hk
      xcut (.go2 c.cleared f)
      · exact ⟨⟨hbx, hsp, hbp, h14, h15, rfl, hkept⟩, hent, hcls, cleared_mok _ hno ht, hfl⟩
      · rw [hF, ← h14s, ← hsp, hM, hNc]
        xsep hm
    · intro a' s' ha g14 g15 gdf hm
      subst ha
      refine Runs.done (Or.inl (top_end ⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, g14.trans h14, g15.trans h15, gdf, Kept.intro⟩ (Or.inl rfl) ?_))
      rw [← sepConj_assoc] at hm
      exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

end ConLecheX86.F2.Prove.F9.Un.Top
