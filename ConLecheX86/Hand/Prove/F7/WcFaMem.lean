import ConLecheX86.F2.Prove.F7.WhnfBase2
import ConLecheX86.F2.Prove.F7.WhnfCoreLemmas
import ConLecheX86.Prove.F7.WcR1EAux

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.Hand.Prove.F7.WcFast

open ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.WhnfCore
open ConLecheX86.Prove.F7 (HFD TowerCell cStackSlack fuelTop)
open ConLecheX86.Prove.F7.WhnfCore (Needs)

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

/-- The memory on the walk: the fuel word counted down twice, the return cell, the limit word, the arena's units,
the rest of the store's and the environment's cells, the tower cell, the stack below the return cell, the caller's
frame `R`. The words at the registers of the entry `t`. -/
def FaMem (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  ((t.regs.r14.toBitVec + 64#64) ↦₆₄ (BitVec.ofNat 64 y.φ - 2#64)) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ((t.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗ X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec y.x.img.us ∗
    Whnf.KRest (KView.withEnv W) y.S y.B y.x ∗ TowerCell y.S y.e ∗
    memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ R

/-- An exit whose memory assertion is an existential: an exit for every witness. -/
theorem exitS_sepExists {α : Sort _} {T : MachineState → Prop} {a : Int64} {s : MachineData} {P : α → SepProp}
    (h : ∀ l, ExitS (fun a s' => Runs a s' T) a s (SepProp.Satisfies (P l))) :
    ExitS (fun a s' => Runs a s' T) a s (SepProp.Satisfies (∃∗ l, P l)) := fun m hm => by
  obtain ⟨l, hl⟩ := ConLecheX86.Prove.F7.WhnfCore.R1Aux.sat_sepExists.1 hm
  exact h l m hl

/-- The access of `n ≤ 4` bytes at unit `i + c / 4` of the arena, `c(%a,%i,4)`, stays in the arena. -/
theorem unit_acc {a i : BitVec 64} {l c n : Nat} (h : RdOK a (4 * l)) (hi : i.toNat < 2 ^ 32)
    (hb : i.toNat + c / 4 < l) (hc : c % 4 = 0) (hc' : c < 2 ^ 32) (hn : n ≤ 4) :
    RdOK (a + i * 4#64 + BitVec.ofNat 64 c) n := by
  refine h.within ?_
  rw [show a + i * 4#64 + BitVec.ofNat 64 c - a = i * 4#64 + BitVec.ofNat 64 c by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul]; lia

omit [XHost] in
/-- The fuel word counted down twice. -/
theorem fuel_sub2 {φ : Nat} (h2 : 2 ≤ φ) (h : φ < 2 ^ 64) :
    BitVec.ofNat 64 (φ - 2) = BitVec.ofNat 64 φ - 2#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- The fuel word is at least 2 when counting it down by two borrows nothing. -/
theorem fuel_ge2 {φ : Nat} (h : (BitVec.ofNat 64 φ).ult 2#64 = false) (h2 : φ < 2 ^ 64) : 2 ≤ φ := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
  lia

end ConLecheX86.Hand.Prove.F7.WcFast
