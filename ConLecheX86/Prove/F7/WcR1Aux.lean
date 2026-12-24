import ConLecheX86.Prove.F7.WhnfCoreLemmas

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLeche

namespace ConLecheX86.Prove.F7.WhnfCore
namespace R1Aux

open ConLecheX86.Prove.F7

/-! ## Satisfaction of an existential -/

theorem run_seq {β : Type} {a : RM Unit} {b : RM β} {σ σ1 : RState} (h : a σ = .ok ((), σ1)) :
    (do a; b) σ = b σ1 := by
  simp [bind, StateT.bind, h, Except.bind]

theorem sat_sepExists {α : Sort _} {P : α → SepProp} {m : Mem 64} : (m ⊨ ∃∗ x, P x) ↔ ∃ x, m ⊨ P x := by
  constructor
  · rintro ⟨h, ⟨x, hx⟩, hm⟩; exact ⟨x, h, hx, hm⟩
  · rintro ⟨x, h, hx, hm⟩; exact ⟨h, ⟨x, hx⟩, hm⟩

theorem sat_pure_sepConj {φ : Prop} {P : SepProp} {m : Mem 64} : (m ⊨ ⌜φ⌝ ∗ P) ↔ φ ∧ m ⊨ P := by
  rw [pure_sepConj]
  constructor
  · rintro ⟨h, ⟨hφ, hp⟩, hm⟩; exact ⟨hφ, h, hp, hm⟩
  · rintro ⟨hφ, h, hp, hm⟩; exact ⟨h, ⟨hφ, hp⟩, hm⟩

/-- Opening the existential of the memory assertion. -/
theorem wpS_sepExists [XHost] {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ x, wpS p Q E s (SepProp.Satisfies (P x))) :
    wpS p Q E s (SepProp.Satisfies (∃∗ x, P x)) :=
  wpS_conseq (M' := fun m => ∃ x, m ⊨ P x) (fun _ hm => sat_sepExists.1 hm) (wpS_exists h)

/-! ## The frame's cells -/

theorem split4 (a : BitVec 64) (n m : Nat) (hm : m = 4 + n) (h : 4 + n ≤ 2 ^ 64) :
    memRegion a m = memRegion a 4 ∗ memRegion (a + 4#64) n := by
  subst hm; exact memRegion_split a 4 n h

theorem split8 (a : BitVec 64) (n m : Nat) (hm : m = 8 + n) (h : 8 + n ≤ 2 ^ 64) :
    memRegion a m = memRegion a 8 ∗ memRegion (a + 8#64) n := by
  subst hm; exact memRegion_split a 8 n h

/-- The frame's 120 bytes at `b` as fifteen cells. -/
theorem frame15 (b : BitVec 64) :
    memRegion b 120 = memRegion b 8 ∗ memRegion (b + 8#64) 8 ∗ memRegion (b + 16#64) 8 ∗
      memRegion (b + 24#64) 8 ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 40#64) 8 ∗ memRegion (b + 48#64) 8 ∗
      memRegion (b + 56#64) 8 ∗ memRegion (b + 64#64) 8 ∗ memRegion (b + 72#64) 8 ∗ memRegion (b + 80#64) 8 ∗
      memRegion (b + 88#64) 8 ∗ memRegion (b + 96#64) 8 ∗ memRegion (b + 104#64) 8 ∗
      memRegion (b + 112#64) 8 := by
  rw [split8 _ 112 120 rfl (by decide), split8 _ 104 112 rfl (by decide), split8 _ 96 104 rfl (by decide),
    split8 _ 88 96 rfl (by decide), split8 _ 80 88 rfl (by decide), split8 _ 72 80 rfl (by decide),
    split8 _ 64 72 rfl (by decide), split8 _ 56 64 rfl (by decide), split8 _ 48 56 rfl (by decide),
    split8 _ 40 48 rfl (by decide), split8 _ 32 40 rfl (by decide), split8 _ 24 32 rfl (by decide),
    split8 _ 16 24 rfl (by decide), split8 _ 8 16 rfl (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

/-- **The stack area below `b + 120`** (the entry's `rsp`, `b = fb t`): the frame's fifteen cells and the area below
`b`. -/
theorem area_frame {lo b : BitVec 64} (hlo : lo.toNat ≤ b.toNat) (hb : b.toNat + 120 < 2 ^ 64) :
    memRegion lo ((b + 120#64).toNat - lo.toNat) = memRegion b 8 ∗ memRegion (b + 8#64) 8 ∗
      memRegion (b + 16#64) 8 ∗ memRegion (b + 24#64) 8 ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 40#64) 8 ∗
      memRegion (b + 48#64) 8 ∗ memRegion (b + 56#64) 8 ∗ memRegion (b + 64#64) 8 ∗ memRegion (b + 72#64) 8 ∗
      memRegion (b + 80#64) 8 ∗ memRegion (b + 88#64) 8 ∗ memRegion (b + 96#64) 8 ∗
      memRegion (b + 104#64) 8 ∗ memRegion (b + 112#64) 8 ∗ memRegion lo (b.toNat - lo.toNat) := by
  have h120 : (b + 120#64).toNat = b.toNat + 120 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 120) (by lia), h120,
    show b + 120#64 - BitVec.ofNat 64 120 = b by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show b.toNat + 120 - 120 - lo.toNat = b.toNat - lo.toNat
      by lia, frame15]
  simp only [sepConj_assoc]

/-- `t.rsp` from the frame's base. -/
theorem rsp_of_fb (t : MachineData) : t.regs.rsp.toBitVec = fb t + 120#64 := by
  unfold fb; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem fb_toNat {t : MachineData} (h : 120 ≤ t.regs.rsp.toBitVec.toNat) :
    (fb t).toNat = t.regs.rsp.toBitVec.toNat - 120 := by
  unfold fb; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

/-- The saved words relative to the frame's base `b = fb t`. -/
theorem saved_rel (ra : Int64) (t : MachineData) :
    Saved ra t = (((fb t) + 120#64) ↦₆₄ ra.toBitVec) ∗ (((fb t) + 112#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      (((fb t) + 104#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (((fb t) + 96#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      (((fb t) + 88#64) ↦₆₄ t.regs.r13.toBitVec) := by
  unfold Saved
  rw [show t.regs.rsp.toBitVec = fb t + 120#64 from rsp_of_fb t]
  rw [show fb t + 120#64 - 8#64 = fb t + 112#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show fb t + 120#64 - 16#64 = fb t + 104#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show fb t + 120#64 - 24#64 = fb t + 96#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show fb t + 120#64 - 32#64 = fb t + 88#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

theorem pk_toNat {t : MachineData} {P : List Handle} (h : 16 * P.length + 120 ≤ t.regs.rsp.toBitVec.toNat) :
    (pk t P).toNat = t.regs.rsp.toBitVec.toNat - 120 - 16 * P.length := by
  have hP : 16 * P.length < 2 ^ 64 := by have := t.regs.rsp.toBitVec.isLt; lia
  unfold pk fb
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hP]
  lia

/-- The stack area below a freed key slot `[a, a + 16)`: the slot (its u32 cell's 4 bytes and 12 more) and the area
below `a`. -/
theorem area16 {lo a : BitVec 64} (hlo : lo.toNat ≤ a.toNat) (ha : a.toNat + 16 < 2 ^ 64) :
    memRegion lo ((a + 16#64).toNat - lo.toNat) =
      memRegion a 4 ∗ memRegion (a + 4#64) 12 ∗ memRegion lo (a.toNat - lo.toNat) := by
  have h16 : (a + 16#64).toNat = a.toNat + 16 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 16) (by lia), h16, show a + 16#64 - BitVec.ofNat 64 16 = a by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show a.toNat + 16 - 16 - lo.toNat = a.toNat - lo.toNat by lia,
    split4 a 12 16 rfl (by decide), sepConj_assoc]

theorem pk_eq_sub (t : MachineData) (P : List Handle) :
    pk t P = t.regs.rsp.toBitVec - BitVec.ofNat 64 (120 + 16 * P.length) := by
  unfold pk fb
  rw [BitVec.sub_sub]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

section Cuts

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

end Cuts

end R1Aux
end ConLecheX86.Prove.F7.WhnfCore
