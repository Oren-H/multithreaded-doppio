import ConLecheX86.F2.Prove.F9.UnTopC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.F2.Prove.F9.UwCode
open ConLecheX86.F2.Prove.F9.Uc (TopArgs TopAcc ucTopC)
open ConLecheX86.F2.Prove.F9.Uc.CrForm
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumCells)

namespace ConLecheX86.F2.Prove.F9.Un.Top
open ConLecheX86.F2.Prove.F9.Uc.Top (anyAbs)

variable [XHost]

theorem r_full {k : Nat} (hk : XInfixAt code_top k) (hB : ucTopC.Meets 0 (Kraken.Labels.label! "unres_class")) (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) (f : Nat) :
    (cuts x R ra t).Region (ucTopN.Outcome 0 x R ra t) (.full c f) := by
  xenter hk
  obtain ⟨⟨hbx, h14, h15, hdf, hkept⟩, hent, hfl⟩ := hpre
  obtain ⟨⟨htop, -, h112⟩, ⟨hacc, -⟩, hal16, hret⟩ := id hent
  have hrt := t.regs.rsp.toBitVec.isLt
  have hh32 : @LT.lt Nat _ x.h (2 ^ 32) := by obtain ⟨v, hv⟩ := htop.2.2.2.2.2.1; exact (ConLecheX86.Prove.Store.handle_bounds htop.2.2.2.1.wf hv).2
  have hrd4 : RdOK (s.regs.rbx.toBitVec - 40#64) 4 := by
    rw [hbx]
    have h := (hacc.2.2.2.2.2.2.2.guard (slack := 40) (by lia)).1.sub 0 4 (by decide)
    simpa using h
  generalize hP : NumCells x.S c ∗ Rest x R ra t f = P
  have hrd : MemRd (Satisfies P) (s.regs.rbx.toBitVec - 40#64) .W32 (BitVec.ofNat 32 x.h) := by
    rw [hbx, ← hP]
    unfold Rest UMem UFrame
    refine MemRd.of_pts32 (F := NumCells x.S c ∗ (TopCells x.toCArgs x.gen x.aws f (t.regs.rsp.toBitVec - 40#64) ∗ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
      memRegion (t.regs.rsp.toBitVec - 40#64 + BitVec.ofNat 64 4) 4 ∗ R))) (Entails.of_eq (by ac_rfl))
  xstep 3
  refine wpS_jmpR' (by xtgt) hB (x := { x.toCArgs with f := f }) (R := NumCells x.S c ∗ R) (ra := ra) (D := 0) (Nat.le_refl 0) (by decide) ?_ ?_ hdf ?_ ?_ ?_ ?_
  ·
    show P ⊢ (s.regs.rbx.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (s.regs.rbx.toBitVec - BitVec.ofNat 64 0) 0 ∗ (TopCells x.toCArgs x.gen x.aws f s.regs.rbx.toBitVec ∗ (NumCells x.S c ∗ R)))
    rw [← hP, hbx, memRegion_zero, emp_sepConj]
    refine entails_trans (sepConj_mono_right (rest_entry x R ra t f (by lia))) (Entails.of_eq (by ac_rfl))
  · show s.regs.rbx.toBitVec.toNat % 16 = 8
    rw [hbx]; exact hal16
  · obtain ⟨a1, a2, -, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := htop
    refine ⟨by show s.regs.r14.toBitVec = _; rw [h14]; exact a1, by show s.regs.r15.toBitVec = _; rw [h15]; exact a2, ?_, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
      by show x.lo.toNat + 96 ≤ s.regs.rbx.toBitVec.toNat; rw [hbx]; exact a14, a15, by show f < 2 ^ 64; lia⟩
    show (BitVec.setWidth 64 (BitVec.ofNat 32 x.h)).toNat = x.h
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh32, Nat.mod_eq_of_lt (by lia)]
  · intro m st hm hout
    rcases hout with ⟨-, -, -, hno⟩ | ⟨⟨hg, hcl⟩, hany⟩
    · exact hno.elim
    · exact Runs.done (Or.inl (top_end ⟨hg.1, hg.2.1.trans h14, hg.2.2.1.trans h15, hg.2.2.2.1, Kept.intro⟩ hcl (anyAbs hany)))
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hacc
    exact ⟨b1, b2, b3, b4, b5, b6, b7, by show StackArea x.lo s.regs.rbx.toBitVec; rw [hbx]; exact b8⟩
  · show StackAt 0 s.regs.rbx.toBitVec
    rw [hbx]
    exact StackArea.guard (slack := 0) hacc.2.2.2.2.2.2.2 (by lia)

end ConLecheX86.F2.Prove.F9.Un.Top
