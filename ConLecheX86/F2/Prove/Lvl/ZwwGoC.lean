import ConLecheX86.F2.Prove.Lvl.ZwwCode
import ConLecheX86.F2.Prove.Lvl.ZeronessMeets
import ConLecheX86.M1.LinkHC
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Prove.Lvl.Zeroness (split8 split24 any_of tagNe zo_param zo_max inter_nv inter_iz_nv inter_iz_iz)
open ConLecheX86.F2.Prove.Lvl.Zeroness (lnode kids_units)

namespace ConLecheX86.F2.Prove.Lvl.Zww

open ConLecheX86.Prove.Lvl.Zww (hasZ allZ nn_max nn_succ hasZ_param hasZ_max allZ_zero allZ_succ allZ_param allZ_max hasW allW zeroWhereZero_eq view_of_decodeL)

variable [XHost]

/-! ## Ends of a walk -/

/-- A give-up at `cl_exhausted` with `r14`, `r15`, DF and the kept fields as at the call. -/
theorem w_exh {P : Args → Prop} {r : Args → Nat} {n : Nat} {x : Args} {R : SepProp} {ra : Int64}
    {t s : MachineData} {m : DataMem}
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hk : Kept t s)
    (hm : m ⊨ anyHeap ∗ R) :
    (walkBelow P r n).Outcome 0 x R ra t ⟨{ s with dmem := m }, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hk⟩, hm⟩

/-- The return of a walk (`addq $8, %rsp; popq %rbp; popq %rbx; ret`) from the loop's frame at `r` (the entry's
`rsp - 24`). -/
theorem w_ret {P : Args → Prop} {r : Args → Nat} {n : Nat} {x : Args} {R : SepProp} {ra : Int64}
    {t st : MachineData} (r0 : BitVec 64)
    (hr : t.regs.rsp.toBitVec = r0 + 24#64) (hrsp : st.regs.rsp.toBitVec = r0 + 32#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = BitVec.ofNat 64 (r x)) (hlo : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hm : st.dmem ⊨ ((r0 + 24#64) ↦₆₄ ra.toBitVec) ∗ ((r0 + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((r0 + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ memRegion r0 8 ∗
        (((X86WP.Heap.pointsToWords32 x.B x.us) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ memRegion x.lo (r0.toNat - x.lo.toNat)) ∗ R)) :
    (walkBelow P r n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨by rw [hrsp, hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, hres⟩
  simp only [walkBelow, walkC, Cells, MachineData.noMem]
  rw [memRegion_zero, split24 (by lia), hr]
  have e1 : r0 + 24#64 - 8#64 = r0 + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r0 + 24#64 - 16#64 = r0 + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r0 + 24#64 - 24#64 = r0 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3]
  xsep hm

/-! ## The cut table of a walk -/

inductive Cut | entry | loop

/-- At the loop head (`rsp` = the entry's `rsp - 24`): the cursor `h` in `rbx` with its level `lh`, `v` in `rbp`,
and the invariant `I lh`. -/
def LoopRegs (P : Args → Prop) (I : Args → Level → Prop) (n : Nat) (x : Args) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.df = false ∧ Kept t s ∧ s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧ Stat x ∧ P x ∧ x.u < n ∧
  RdOK x.B (4 * x.us.length) ∧ RdOK (x.S + 56#64) 8 ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  RdOK (s.regs.rsp.toBitVec - 8#64) 40 ∧ WrOK (s.regs.rsp.toBitVec - 8#64) 40 ∧
  x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat ∧ s.regs.rbp.toBitVec.toNat = x.v ∧
  ∃ (h : Nat) (lh : Level), s.regs.rbx.toBitVec.toNat = h ∧ h ≤ x.u ∧ x.st.decodeL h = some lh ∧ I x lh

def cuts (lab labL : String) (P : Args → Prop) (r : Args → Nat) (I : Args → Level → Prop) (n : Nat) (x : Args)
    (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => lab | .loop => labL
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (walkBelow P r n).args x s ∧ (walkBelow P r n).acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec
    | .loop => fun s => LoopRegs P I n x t s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((walkBelow P r n).pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        memRegion s.regs.rsp.toBitVec 8 ∗ (Cells x s.regs.rsp.toBitVec ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64 + 1
    | .loop => fun s => s.regs.rbx.toBitVec.toNat

/-! ## The walk with the list -/

/-- `all`'s loop invariant: the cursor's level gives the same answer. -/
def AllI (x : Args) (lh : Level) : Prop := allW x.m x.l = allW x.m lh

/-- At the search the cursor's level is a parameter. -/
def SeekI (x : Args) (lh : Level) : Prop := AllI x lh ∧ ∃ q, lh = .param q

omit [XHost] in
theorem allW_eq {m : Level} {ps : List Name} (h : Level.zeronessOf m = .ifAllZero ps) (l : Level) :
    allW m l = allZ ps l := by
  simp only [allW, h]

/-- The list's memory at the head of the search: the counter `i` (`ecx`) is at most the count. -/
def SCells (x : Args) (L : BitVec 64) (i : Nat) : SepProp :=
  ∃∗ ks : List (BitVec 32), ⌜KList x.st x.m ks ∧ i ≤ (ks.getD 0 0#32).toNat⌝ ∗ X86WP.Heap.pointsToWords32 L ks

/-- A statement about a run opens the list that stands first in the memory. -/
theorem wpS_openL {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {φ : List (BitVec 32) → Prop} {C : List (BitVec 32) → SepProp} {F : SepProp}
    (h : ∀ ks, φ ks → wpS p Q E s (SepProp.Satisfies (C ks ∗ F))) :
    wpS p Q E s (SepProp.Satisfies ((∃∗ ks, ⌜φ ks⌝ ∗ C ks) ∗ F)) := by
  intro m ⟨hh, hp, hk⟩
  rw [sepExists_sepConj] at hp
  obtain ⟨ks, hp⟩ := hp
  dsimp only at hp
  rw [sepConj_assoc, pure_sepConj] at hp
  exact h ks hp.1 m ⟨hh, hp.2, hk⟩

/-- A give-up of the walk with the list. -/
theorem go_exh {n : Nat} {x : Args} {R : SepProp} {ra : Int64} {t s : MachineData} {m : DataMem}
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hk : Kept t s)
    (hm : m ⊨ anyHeap ∗ R) :
    (goBelow n).Outcome 0 x R ra t ⟨{ s with dmem := m }, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hk⟩, hm⟩

/-- The return of the walk with the list from the loop's frame at `r0` (the entry's `rsp - 24`). -/
theorem go_ret {n : Nat} {x : Args} {R : SepProp} {ra : Int64}
    {t st : MachineData} (r0 : BitVec 64)
    (hr : t.regs.rsp.toBitVec = r0 + 24#64) (hrsp : st.regs.rsp.toBitVec = r0 + 32#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = BitVec.ofNat 64 (allR x)) (hlo : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hm : st.dmem ⊨ LCells x t.regs.r12.toBitVec ∗ ((r0 + 24#64) ↦₆₄ ra.toBitVec) ∗
        ((r0 + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r0 + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ memRegion r0 8 ∗
        (((X86WP.Heap.pointsToWords32 x.B x.us) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗
          memRegion x.lo (r0.toNat - x.lo.toNat)) ∗ R)) :
    (goBelow n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨by rw [hrsp, hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, hres⟩
  simp only [goBelow, goC, Cells, MachineData.noMem]
  rw [memRegion_zero, split24 (by lia), hr]
  have e1 : r0 + 24#64 - 8#64 = r0 + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r0 + 24#64 - 16#64 = r0 + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r0 + 24#64 - 24#64 = r0 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3]
  xsep hm

inductive GCut | entry | loop | seek

/-- The register facts of the walk's inner cuts: `LoopRegs` and the access facts of the list. -/
def GoRegs (I : Args → Level → Prop) (n : Nat) (x : Args) (t s : MachineData) : Prop :=
  LoopRegs AllP I n x t s ∧ RdOK t.regs.r12.toBitVec 262144 ∧ WrOK t.regs.r12.toBitVec 262144

/-- The frame of the walk's inner cuts, the list left out. -/
def GoFrame (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (r : BitVec 64) : SepProp :=
  ((r + 24#64) ↦₆₄ ra.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    memRegion r 8 ∗ (Cells x r ∗ R)

def gcuts (n : Nat) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts GCut where
  lab | .entry => "lvl_zww_all_go" | .loop => "lvl_zww_all_go__loop" | .seek => "lvl_zww_all_go__seek"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (goBelow n).args x s ∧ (goBelow n).acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec
    | .loop => fun s => GoRegs AllI n x t s
    | .seek => fun s => GoRegs SeekI n x t s ∧ s.regs.rcx.toBitVec.toNat < 65536
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((goBelow n).pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies (LCells x t.regs.r12.toBitVec ∗ GoFrame x R ra t s.regs.rsp.toBitVec)
    | .seek => fun s => SepProp.Satisfies (SCells x t.regs.r12.toBitVec s.regs.rcx.toBitVec.toNat ∗
        GoFrame x R ra t s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 ^ 64 + 65538
    | .loop => fun s => s.regs.rbx.toBitVec.toNat + 65537
    | .seek => fun s => s.regs.rcx.toBitVec.toNat

end ConLecheX86.F2.Prove.Lvl.Zww
