import ConLecheX86.Prove.F11.G4T.ClassesCtorsLemmas
import ConLecheX86.Prove.F11.G4Callees
import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Mech.CallRoom
import Kraken.X64.Parser
import ConLecheX86.Pilot.WordArrays

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4T.ClassesCtors

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4T.Code.IbClassesCtors (code code_eq_text)
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO)

variable [XHost] (T : TierI)

/-! ## Helpers -/

omit [XHost] in
theorem cls_mr8 (x : BitVec 64) (k : Nat) (hk : 8 + k ≤ 2 ^ 64) :
    memRegion x (8 + k) = memRegion x 8 ∗ memRegion (x + 8#64) k :=
  memRegion_split x 8 k hk

/-- An existential of the memory assertion, opened (MajorNfs's `wpS_sat_ex`, part N). -/
theorem cls_wpS_sat_ex {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {X : α → SepProp} (he : P ⊢ ∃∗ x, X x)
    (h : ∀ x, wpS p Q E s (SepProp.Satisfies (X x))) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, ⟨x, hx⟩, hk⟩ := SepProp.Satisfies.mono he hm
  exact h x m ⟨hh, hx, hk⟩

/-- A pure fact of the memory assertion, taken out (MajorNfs's `wpS_sat_pure`, part N). -/
theorem cls_wpS_sat_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ ⌜φ⌝ ∗ P')
    (h : φ → wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono he hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- The pure facts of `CcCellsOpen`. -/
def clsOpenFacts (x : Cc) (c : Nat) (M : TargetMajor) (tm as : List (BitVec 64)) : Prop :=
  (RdOK x.rda 16 ∧ RdOK x.SA (24 * x.rd.slots.length)) ∧
    (TmOK M tm ∧ RdOK (x.msa + BitVec.ofNat 64 (64 * c)) 64) ∧ (as.length = M.nfs.length ∧ RdOK (tmNfs tm) (8 * as.length))

/-- The cells of `CcCellsOpen`, its pure facts apart. -/
def clsOpenBody (x : Cc) (c : Nat) (M : TargetMajor) (tm as : List (BitVec 64)) : SepProp :=
  ShapeRO x.pa x.hdr x.mws ∗ HsRO x.ft x.formerTys ∗ RdRO x.rda x.rd x.ncls x.SA x.RC x.Ps ∗
    minorPayloadsRO x.rd.slots x.Ps ∗ msROc x.E x.msa (x.ms.take c) ∗
    ((x.msa + BitVec.ofNat 64 (64 * c)) ↦₆₄ᵣ* tm) ∗ HsRO (tmDs tm) M.ds ∗ HsRO (tmPfvs tm) M.pfvs ∗
    CsRO (tmCtors tm) M.ctors (LocOf x.E M) ∗ (tmNfs tm ↦₆₄ᵣ* as) ∗ nfsCellsRO as M.nfs ∗
    msROc x.E (x.msa + BitVec.ofNat 64 (64 * (c + 1))) (x.ms.drop (c + 1))

/-- `CcCellsOpen` as its pure facts and its cells. -/
theorem cls_open_eq (x : Cc) (c : Nat) (M : TargetMajor) (tm as : List (BitVec 64)) :
    CcCellsOpen x c M tm as = ⌜clsOpenFacts x c M tm as⌝ ∗ clsOpenBody x c M tm as := by
  have e1 : ∀ (W D P C NN : SepProp) (φ ψ : Prop),
      (⌜φ⌝ ∗ W ∗ D ∗ P ∗ C ∗ (⌜ψ⌝ ∗ NN)) = ⌜φ ∧ ψ⌝ ∗ (W ∗ D ∗ P ∗ C ∗ NN) := by
    intro W D P C NN φ ψ
    rw [sepConj_pure_left_comm C, sepConj_pure_left_comm P, sepConj_pure_left_comm D, sepConj_pure_left_comm W,
      pure_sepConj_pure_assoc]
  have e2 : ∀ (S1 S2 S3 S4 S5 X S6 : SepProp) (φ ψ : Prop),
      (⌜φ⌝ ∗ S1 ∗ S2 ∗ S3 ∗ S4 ∗ S5 ∗ (⌜ψ⌝ ∗ X) ∗ S6) = ⌜φ ∧ ψ⌝ ∗ (S1 ∗ S2 ∗ S3 ∗ S4 ∗ S5 ∗ X ∗ S6) := by
    intro S1 S2 S3 S4 S5 X S6 φ ψ
    rw [sepConj_assoc (⌜ψ⌝), sepConj_pure_left_comm S5, sepConj_pure_left_comm S4, sepConj_pure_left_comm S3,
      sepConj_pure_left_comm S2, sepConj_pure_left_comm S1, pure_sepConj_pure_assoc]
  unfold CcCellsOpen clsOpenBody clsOpenFacts
  rw [e1, e2]
  simp only [sepConj_assoc]

theorem cls_callEntry_r14 (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

/-- A give-up's memory: the frame `R` beside anything (MajorNfs's `end_any'`, part N). -/
theorem cls_end_any {m : Mem 64} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem cls_callEntry_rdi' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

end ConLecheX86.Prove.F11.G4T.ClassesCtors
