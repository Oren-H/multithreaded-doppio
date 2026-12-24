import ConLecheX86.F2.Entries.JunctionAreas
import ConLecheX86.F2.Walk.Text
import ConLecheX86.F2.Compose.SketchC
import ConLecheX86.Prove.F9.ClCheckCapE
import ConLecheX86.F2.Walk.Support
import ConLecheX86.F2.Prove.F9.ClCheck
import ConLecheX86.Hand.Own.PinCells

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Walk.Parse

open ConLecheX86.Prove.F9.ClCheck (zbytes padOf zb_region pre_frame pre_frame2 keep_tail ret_tail drop_two wr_at addr_boot addr_zero ArgCells saved0 exitCells_def exit_cells_open carve boot_of_ult wr_from callPre_def BootOK Wof Lof RO3 GrantAcc Cut wbase_aligned)
open ConLecheX86.F2.Prove.F9.ClCheck (Gaps block0 gapOffs ArgCellsOfW)
open ConLecheX86.Prove.F9.ClCheckCap (FrontOutRE frontOutE_eq)
open ConLecheX86.F2.Prove.F9.ClCheckCap (PartsCE)
open ConLecheX86.Check (CallArgs ClaimAcc PureAccepts callPre bytesOf SliceOk)
open ConLecheX86.Prove.F9.Top
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Compose.C (PartsF2 KeepCells)

/-! ## The 56 bytes of saves as seven words -/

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

/-- Seven 8-byte regions are the 56 bytes of saves. -/
theorem region56_back (S : BitVec 64) :
    memRegion S 8 ∗ memRegion (S + 8#64) 8 ∗ memRegion (S + 16#64) 8 ∗
      memRegion (S + 24#64) 8 ∗ memRegion (S + 32#64) 8 ∗ memRegion (S + 40#64) 8 ∗
      memRegion (S + 48#64) 8 ⊢ memRegion S 56 := by
  have h := region56' S
  rw [← addr_zero S] at h
  rw [h]
  exact entails_refl _

variable [XHost]

open ConLecheX86.Prove.Exit (GiveUpAt Saved ExitCells)
open ConLecheX86.Prove.F9.Decl (room StackCells)
open ConLecheX86.Prove.F9.Flush (FlushI)

/-- `clParseC`'s post at the answer 4. -/
theorem post_eq4 {code ro : Program} {k0 k1 : Nat} {J : CallArgs → SepProp} {x : CallArgs} {t : MachineData}
    (st : MachineData) (h : st.regs.rax.toBitVec = ANS_PARSED) :
    (clParseC code ro k0 k1 J).post x t st = J x ∗ anyHeap := if_pos h

/-- `clParseC`'s post at an answer other than 4. -/
theorem post_ne4 {code ro : Program} {k0 k1 : Nat} {J : CallArgs → SepProp} {x : CallArgs} {t : MachineData}
    (st : MachineData) (h : st.regs.rax.toBitVec ≠ ANS_PARSED) :
    (clParseC code ro k0 k1 J).post x t st = anyHeap := if_neg h

variable [ConLecheX86.F2.Flush.Tiers.SecondRun]

def JPar {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) : CallArgs → SepProp :=
  fun a => SupportedIn (RegionCell code ro k0 k1 a) (JA P a)

omit [XHost] in
theorem mem_gapOffs_4088 : 4088 ∈ gapOffs := by decide +kernel

omit [XHost] in
def GapsRF (S : BitVec 64) : SepProp :=
  ConLecheX86.Prove.F0.Layout.cellsAt S ((gapOffs.map (·, 0#64)).erase (4088, 0#64))

omit [XHost] in
theorem gaps_4088_eqF (S : BitVec 64) : Gaps S = ((S + 4088#64) ↦₆₄ 0#64) ∗ GapsRF S := by
  have hm : ((4088 : Nat), (0#64 : BitVec 64)) ∈ gapOffs.map (·, 0#64) :=
    List.mem_map.2 ⟨4088, mem_gapOffs_4088, rfl⟩
  unfold Gaps GapsRF
  rw [ConLecheX86.Prove.F0.Layout.cellsAt_perm S (List.perm_cons_erase hm)]
  rfl

omit [XHost] in
theorem gaps_split (S : BitVec 64) : ∃ GR : SepProp, (Gaps S ⊢ ((S + 4088#64) ↦₆₄ 0#64) ∗ GR) ∧
    (((S + 4088#64) ↦₆₄ 0#64) ∗ GR ⊢ Gaps S) :=
  ⟨GapsRF S, by rw [gaps_4088_eqF]; exact fun _ h => h, by rw [gaps_4088_eqF]; exact fun _ h => h⟩

omit [XHost] in
/-- `block0` with the word S+4088 split off. -/
theorem block0P (S : BitVec 64) {GR : SepProp} (hg : Gaps S ⊢ ((S + 4088#64) ↦₆₄ 0#64) ∗ GR) :
    zbytes S 4096 ⊢ ExitCells S saved0 ∗ ArgCells S 0 0 0 0 0 0 0 ∗ (((S + 4088#64) ↦₆₄ 0#64) ∗ GR) :=
  entails_trans (block0 S) (sepConj_mono_right (sepConj_mono_right hg))

attribute [local irreducible] ConLecheX86.F2.Prove.F9.ClCheck.Gaps

/-- The cut at `cl_parse`'s entry (`ClCheck.cuts` at `clParseC`). -/
def cutsP (code ro : Program) (k0 k1 : Nat) (J : CallArgs → SepProp) (x : CallArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts Cut where
  lab | .entry => "cl_parse"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        (clParseC code ro k0 k1 J).args x s ∧ (clParseC code ro k0 k1 J).acc x s ∧ Kraken.X64.Stack.EntryAligned s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (callPre code ro k0 k1 x ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

end ConLecheX86.F2.Walk.Parse

namespace ConLecheX86.F2.Walk.Parse

end ConLecheX86.F2.Walk.Parse
