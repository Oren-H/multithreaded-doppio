import ConLecheX86.Prove.Kept.Front
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

namespace ConLecheX86.F2.Prove.Kept.KrFarX

open ConLecheX86.Prove.Kept

/-- **What the walk needs of a table**: its keys have the path of a node, it has whole groups, no key is 0 (the walk behind the first group looks at the key alone), it has an
empty place. -/
structure FarOK (X : XImg) : Prop where
  ord : ∃ c, X.ord = some c
  lg_pos : 4 ≤ X.lg
  lg_le : X.lg ≤ 31
  len : X.slots.length = X.n
  key : ∀ i, i < X.n → X.slot i ≠ 0#64 → lo32 (X.slot i) ≠ 0
  free : X.Free

/-- The X-map has all of it. -/
theorem _root_.ConLecheX86.Prove.Kept.XOK.far {X : XImg} (h : XOK X) : FarOK X := ⟨⟨_, h.ord⟩, h.lg_pos, h.lg_le, h.len, h.key, h.free⟩

/-- The registers that a caller finds again, beside those that every call keeps. -/
structure KeptR (t s : MachineData) : Prop where
  rcx : s.regs.rcx = t.regs.rcx
  rdx : s.regs.rdx = t.regs.rdx
  rsi : s.regs.rsi = t.regs.rsi
  rdi : s.regs.rdi = t.regs.rdi
  r8 : s.regs.r8 = t.regs.r8
  r9 : s.regs.r9 = t.regs.r9
  r10 : s.regs.r10 = t.regs.r10
  r11 : s.regs.r11 = t.regs.r11

/-- A call: the table, the node. -/
structure FarArgs where
  X : XImg
  h : Nat

/-- The mask's word, the address's word, the table. -/
def FarCells (oB oM S : BitVec 64) (X : XImg) : SepProp :=
  ((S + oM) ↦₆₄ BitVec.ofNat 64 ((X.n - 1) * 8)) ∗ ((S + oB) ↦₆₄ X.mbase) ∗ (X.mbase ↦₆₄* X.slots)

/-- **The room of a leaf that calls it**, 72 bytes below its return address `r`: eight that it takes itself, the return address, the 56 of the callee. -/
theorem room_far (r : BitVec 64) :
    memRegion (r - 72#64) 72 = memRegion (r - 72#64) 56 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  rw [show (72 : Nat) = 56 + 16 from rfl, memRegion_split _ 56 16 (by decide), show r - 72#64 + BitVec.ofNat 64 56 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split (r - 16#64) 8 8 (by decide), show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

variable [XHost]

/-- **The contract of `kr_far_t1m`, `kr_far_t2m`, `kr_far_x`**: the first group holds other nodes alone; the answer is the place where the walk stops. -/
def farC (oB oM : BitVec 64) : Contract FarArgs where
  pre x t := FarCells oB oM t.regs.r14.toBitVec x.X
  args x t := t.regs.rdi.toBitVec.toNat = x.h ∧ x.h < 2 ^ 32 ∧ FarOK x.X ∧ x.X.Behind x.h
  post x t s := ⌜s.regs.rax.toBitVec.toNat = 8 * x.X.stop x.h ∧ KeptR t s⌝ ∗ FarCells oB oM t.regs.r14.toBitVec x.X
  acc x t := RdOK t.regs.r14.toBitVec 4096 ∧ RdOK x.X.mbase (8 * x.X.slots.length)

/-- What the callee's answer says is a fact of the state behind the call. -/
theorem wpS_far {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A B C F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) : wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) := by
  intro m ⟨hh, hp, hk⟩
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- `kr_far_x`: the X-map. -/
abbrev farXC : Contract FarArgs := farC 880#64 560#64

end ConLecheX86.F2.Prove.Kept.KrFarX
