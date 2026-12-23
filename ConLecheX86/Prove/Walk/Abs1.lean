import ConLecheX86.Prove.Walk.AbsModel
import ConLecheX86.Prove.Walk.AbsC
import Kraken.X64.Parser
import X86WP.Core
import AsmRead
import ConLecheX86.Prove.Walk.LiftGoEnds
import X86WP.Mech.Conseq
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.Walk.Abs1

open ConLecheX86.Prove.Walk

/-! ## The model: `abstract1` is `abstractRange` with `k = 1` -/

/-! ## The machine: the cut table (one cut) -/

variable [XHost]

/-- The one cut of `abs1`: its entry. -/
inductive Abs1Cut
  | entry

/-- The registers at the entry cut, as at the entry `t`. -/
def abs1Regs (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx

/-! ## The stack -/

omit [XHost] in
/-- The reservation `dd + 32` below `r`: the pad word of `subq $8`, the callee's return cell, the callee's
`dd + 16` bytes. -/
theorem abs1_split (r : BitVec 64) {dd : Nat} (hd : dd + 32 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dd + 32)) (dd + 32) =
      memRegion (r - 8#64) 8 ∗
        (memRegion (r - 16#64) 8 ∗ memRegion (r - 16#64 - BitVec.ofNat 64 (dd + 16)) (dd + 16)) := by
  rw [region_top_split (n := 8) (by omega) hd, show r - BitVec.ofNat 64 8 = r - 8#64 from rfl,
    show dd + 32 - 8 = dd + 24 by omega,
    region_top_split (r := r - 8#64) (d := dd + 24) (n := 8) (by omega) (by omega),
    show r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 by bv_omega, show dd + 24 - 8 = dd + 16 by omega]

/-- A callee's stack `n` bytes below the entry's (`e + n ≤ D`). -/
theorem abs1_stk {D n e : Nat} {r : BitVec 64} (h : StackAt D r) (he : e + n ≤ D) :
    StackAt e (r - BitVec.ofNat 64 n) := by
  have hr := r.isLt
  have key : ∀ j, j < e + 8 → ((r - BitVec.ofNat 64 D).toNat + (D - n - e + j)) % 2 ^ 64 =
      ((r - BitVec.ofNat 64 n - BitVec.ofNat 64 e).toNat + j) % 2 ^ 64 := by
    intro j _
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := h.1 (D - n - e + j) (by omega); rwa [key j hj] at this
  · have := h.2 (D - n - e + j) (by omega); rwa [key j hj] at this

/-! ## The two ways out -/

/-! ## Opening the callee's post inside `wpS` -/

omit [XHost] in
theorem abs1_sat_openE {α : Type} {A B F : SepProp} {P : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, P a) ∗ F)) : ∃ a, m ⊨ A ∗ B ∗ (P a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists B, sepConj_sepExists A] at hh
  obtain ⟨a, hh⟩ := hh
  exact ⟨a, h, hh, hk⟩

theorem abs1_openE {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ B ∗ (P a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, P a) ∗ F))) :=
  fun m hm => let ⟨a, hm'⟩ := abs1_sat_openE hm; h a m hm'

omit [XHost] in
theorem abs1_sat_pure {φ : Prop} {A B C F : SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F)) : φ ∧ m ⊨ A ∗ B ∗ (C ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

theorem abs1_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) :=
  fun m hm => let ⟨hφ, hm'⟩ := abs1_sat_pure hm; h hφ m hm'

/-! ## The region and the contract -/

end ConLecheX86.Prove.Walk.Abs1
