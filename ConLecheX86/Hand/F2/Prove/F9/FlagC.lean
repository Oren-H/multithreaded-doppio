import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

namespace ConLecheX86.F2.Prove.F9.Arms
open_if_ns ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9 ConLecheX86.Prove

variable [XHost] (A : ArmsIR)

/-- **`check_constant_val(rdi n, rsi L, rdx t, rcx f)`**: `ccvCR` with bit 3 of the flags: every level name of the type is declared. -/
def ccvCK : Contract (AArgsR A CcvArgs) :=
  amCR A
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.cv.name ∧
        t.regs.rsi.toBitVec = x.a.L ∧ t.regs.rdx.toBitVec.toNat = x.a.cv.type ∧
        (∃ k : Bool, t.regs.rcx.toBitVec.toNat = x.a.aO.toNat + 2 * x.a.aR.toNat + 4 * x.a.aS.toNat + 8 * k.toNat ∧
          (k = true → A.K.allLPDefinedH (stOR A x.σ) x.a.cv.lps x.a.cv.type = some true)) ∧
        A.LpsL x.S x.B x.d x.a.L x.a.cv.lps ∧ CVLiveR A x.σ x.a.cv ∧ ((A.C.store x.σ.core).decNs x.a.cv.lps).isSome
      res := resU, need := ccvNeed }
    (fun x => liftC A.C (checkConstantValAtR A.C A.K (fvxR A x) x.a.cv x.a.aO x.a.aR x.a.aS) x.σ)

/-- `value_check`'s own unguarded stack: four pushes and a pad (40 bytes), the call's return slot. -/
def vcKNeed : Nat := 48 + calleeNeed

/-- **`value_check(rdi L, rsi t, rdx v, rcx f)`**: `vcCR` with one argument more: `f` = 8 says that every level name of the value is declared, 0
says nothing. -/
def vcK : Contract (AArgsR A VcArgs) :=
  amCR A
    { regs := fun x t => t.regs.rdi.toBitVec = x.a.L ∧
        t.regs.rsi.toBitVec.toNat = x.a.cv.type ∧ t.regs.rdx.toBitVec.toNat = x.a.v ∧
        (∃ k : Bool, t.regs.rcx.toBitVec.toNat = 8 * k.toNat ∧ (k = true → A.K.allLPDefinedH (stOR A x.σ) x.a.cv.lps x.a.v = some true)) ∧
        A.LpsL x.S x.B x.d x.a.L x.a.cv.lps ∧ LiveER A x.σ x.a.cv.type ∧ LiveER A x.σ x.a.v
      res := resU, need := vcKNeed }
    (fun x => valueMR A.C A.K x.a.cv x.a.v x.σ)

omit [XHost] in
/-- The cursor is the upper half of `rdi`. -/
theorem rdi_high {v : BitVec 64} {k c : Nat} (h : v = BitVec.ofNat 64 (k + 2 ^ 32 * c)) (hk : k < 2 ^ 32) (hc : c < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (v >>> 32))).toNat = c := by
  have h1 : v.toNat = k + 2 ^ 32 * c := by rw [h, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (k + 2 ^ 32 * c) / 2 ^ 32 = c := by omega
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, h1, Nat.shiftRight_eq_div_pow, h2, Nat.mod_eq_of_lt hc]
  exact Nat.mod_eq_of_lt (Nat.lt_trans hc (by decide))

omit [XHost] in
theorem sat_open1c {α : Type} {P Q F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64}
    (hm : m ⊨ P ∗ Q ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ P ∗ Q ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

/-- Opening a callee's post with one existential. -/
theorem wpS_open1c {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → wpS p Q E s (Satisfies (P ∗ P' ∗ (C a ∗ F)))) :
    wpS p Q E s (Satisfies (P ∗ P' ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F))) :=
  fun m hm => let ⟨a, hφ, hm'⟩ := sat_open1c hm; h a hφ m hm'

end ConLecheX86.F2.Prove.F9.Arms
