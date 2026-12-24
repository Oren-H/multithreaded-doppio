import ConLecheX86.F2.Walk.Text
import ConLecheX86.F2.Compose.SketchC
import ConLecheX86.Isa.LinkTopHeap

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs ClaimAcc PureAccepts bytesOf SliceOk textImage)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Prove.F9.Top
open ConLecheX86.Prove.F9.ClCheck (padOf pre_frame pre_frame2 keep_tail ret_tail wr_at addr_zero exitCells_def exit_cells_open boot_of_ult wr_from BootOK Wof Lof wbase_aligned)
open ConLecheX86.Prove.F9.ClCheckCap (FrontOutRE frontOutE_eq)
open ConLecheX86.F2.Prove.F9.ClCheckCap (PartsCE)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Compose.B (RO2 fold_pre)
open ConLecheX86.F2.Compose.C (PartsF2)
open ConLecheX86.Prove.Exit (GiveUpAt Saved ExitCells)

namespace ConLecheX86.F2.Walk.Fold

/-! ## Memory lemmas -/

theorem rsplit8 (a : BitVec 64) (o n N o' : Nat) (hN : 8 + n = N) (h : N ≤ 2 ^ 64) (h' : o + 8 = o') :
    memRegion (a + BitVec.ofNat 64 o) N =
      memRegion (a + BitVec.ofNat 64 o) 8 ∗ memRegion (a + BitVec.ofNat 64 o') n := by
  subst hN h'
  rw [memRegion_split _ 8 n h, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem region56' (S : BitVec 64) :
    memRegion (S + BitVec.ofNat 64 0) 56 =
      memRegion (S + BitVec.ofNat 64 0) 8 ∗ memRegion (S + BitVec.ofNat 64 8) 8 ∗
      memRegion (S + BitVec.ofNat 64 16) 8 ∗ memRegion (S + BitVec.ofNat 64 24) 8 ∗
      memRegion (S + BitVec.ofNat 64 32) 8 ∗ memRegion (S + BitVec.ofNat 64 40) 8 ∗
      memRegion (S + BitVec.ofNat 64 48) 8 := by
  rw [rsplit8 S 0 48 56 8 rfl (by omega) rfl, rsplit8 S 8 40 48 16 rfl (by omega) rfl,
    rsplit8 S 16 32 40 24 rfl (by omega) rfl, rsplit8 S 24 24 32 32 rfl (by omega) rfl,
    rsplit8 S 32 16 24 40 rfl (by omega) rfl, rsplit8 S 40 8 16 48 rfl (by omega) rfl]

/-- The 56 bytes of saves as seven 8-byte regions. -/
theorem region56 (S : BitVec 64) :
    memRegion S 56 ⊢ memRegion S 8 ∗ memRegion (S + 8#64) 8 ∗ memRegion (S + 16#64) 8 ∗
      memRegion (S + 24#64) 8 ∗ memRegion (S + 32#64) 8 ∗ memRegion (S + 40#64) 8 ∗
      memRegion (S + 48#64) 8 := by
  have h := region56' S
  rw [← addr_zero S] at h
  rw [h]
  exact entails_refl _

variable [XHost]

/-- A pure fact in front of the memory, opened. -/
theorem wpS_pureL {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {φ : Prop} {P : SepProp} (h : φ → wpS p Q E s (Satisfies P)) :
    wpS p Q E s (Satisfies (⌜φ⌝ ∗ P)) :=
  fun m ⟨hp, hh, hk⟩ => by
    rw [pure_sepConj] at hh
    exact h hh.1 m ⟨hp, hh.2, hk⟩

/-! ## The cut of `cl_fold` and the exits -/

/-! ## The region of `cl_fold` -/

set_option hygiene false in
/-- A NO_CLAIM return with nothing written (the boot check's and every guard's give-up). -/
macro "noclaim_end" : tactic => `(tactic| (
    xend
    refine Or.inl ⟨rfl, ⟨?_, hdf, hsaved, ?_⟩, hkept, show (3#64 : BitVec 64).toNat < 4 by decide,
      fun h => absurd h (show (3#64 : BitVec 64) ≠ 0#64 by decide)⟩
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]
    · apply sysv_ret_mem (by omega)
      rw [memRegion_zero, emp_sepConj, ← hsp]
      refine Satisfies.mono ?_ hm
      exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (entails_anyHeap _) (entails_refl _))))

end ConLecheX86.F2.Walk.Fold

namespace ConLecheX86.F2.Walk.Fold

end ConLecheX86.F2.Walk.Fold
