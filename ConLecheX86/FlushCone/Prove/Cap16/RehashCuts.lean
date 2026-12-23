import ConLecheX86.FlushCone.Prove.Cap16.RehashInv
import ConLecheX86.FlushCone.Prove.Cap16.RehashZero
import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86Text.Checker3C16
import ConLecheX86.FlushCone.Prove.Cap16.PartRehash
import ConLecheX86.Prove.Cap16.ZeroSide.Words
import ConLecheX86.Prove.Store.GenVarLemmas

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Store.GenVar

namespace ConLecheX86.Prove.Cap16

variable [XHost]

section Words
omit [XHost]

/-- A string or a level list keeps its key part right after its header; a big literal keeps it after its NAT
header, three words in (`genOff`). -/
theorem genOff_zero_of_tag {v : Node} (h : tagOf v = 21 ∨ tagOf v = 28) : genOff v = 0 := by
  cases v with
  | e e => cases e <;> first | rfl | (simp only [tagOf] at h <;> omega)
  | l l => cases l <;> simp only [tagOf] at h <;> omega
  | ls us => rfl
  | n n => cases n <;> simp only [tagOf] at h <;> omega
  | s y => rfl
  | bs y => rfl

end Words

/-- A node with an application key IS an application node. -/
theorem app_of_keyApp {v : Node} {k : BitVec 64} (h : keyApp v = some k) :
    ∃ f a, v = .e (.app f a) := by
  cases v with
  | e e => cases e <;> first | exact ⟨_, _, rfl⟩ | (exfalso; simp only [keyApp] at h; cases h)
  | l l => exfalso; simp only [keyApp] at h; cases h
  | ls us => exfalso; simp only [keyApp] at h; cases h
  | n n => exfalso; simp only [keyApp] at h; cases h
  | s y => exfalso; simp only [keyApp] at h; cases h
  | bs y => exfalso; simp only [keyApp] at h; cases h

/-- A node with a lambda key IS a lambda node. -/
theorem lam_of_keyLam {v : Node} {k : BitVec 64} (h : keyLam v = some k) :
    ∃ f a, v = .e (.lam f a) := by
  cases v with
  | e e => cases e <;> first | exact ⟨_, _, rfl⟩ | (exfalso; simp only [keyLam] at h; cases h)
  | l l => exfalso; simp only [keyLam] at h; cases h
  | ls us => exfalso; simp only [keyLam] at h; cases h
  | n n => exfalso; simp only [keyLam] at h; cases h
  | s y => exfalso; simp only [keyLam] at h; cases h
  | bs y => exfalso; simp only [keyLam] at h; cases h

/-- A node with a pi key IS a pi node. -/
theorem pi_of_keyPi {v : Node} {k : BitVec 64} (h : keyPi v = some k) :
    ∃ f a, v = .e (.forallE f a) := by
  cases v with
  | e e => cases e <;> first | exact ⟨_, _, rfl⟩ | (exfalso; simp only [keyPi] at h; cases h)
  | l l => exfalso; simp only [keyPi] at h; cases h
  | ls us => exfalso; simp only [keyPi] at h; cases h
  | n n => exfalso; simp only [keyPi] at h; cases h
  | s y => exfalso; simp only [keyPi] at h; cases h
  | bs y => exfalso; simp only [keyPi] at h; cases h

/-- A fixed node is one of T_GEN's. -/
theorem inGen_of_fixed {v : Node} (h : genFixed v = true) : inGen v = true := by
  simp only [inGen, h, Bool.true_or]

/-- A chunk node is one of T_GEN's. -/
theorem inGen_of_var {v : Node} (h : genVar v = true) : inGen v = true := by
  simp only [inGen, h, Bool.or_true]

/-! ## The measure's rooms -/

/-- The room of one scan step. -/
def MW : Nat := 2 ^ 60
/-- The hash's offset inside a scan step, above every probe count. -/
def MH : Nat := 2 ^ 59
def MF : Nat := MH + 2 ^ 33
/-- The entry's measure, above every scan measure (`P < 2 ^ 32`, so `P * MW < 2 ^ 92`). -/
def ME : Nat := 2 ^ 96

/-! ## The cuts -/

/-- What holds at `cap_rehash__fix`, where a FIXED node's hash is computed: the key word in `rdx`,
the tag byte in `rcx`, the node's size in `rsi`. The text computes `HC * ((HC * rdx) ^^^ ws[h+1] ^^^ rcx)`,
which is `genH64 v` once `rdx = genW3 v`, `rcx = tagOf v` and `ws[h+1] = genW1 v` (`PayloadOK.fixW`). -/
structure FixRegs (v : Node) (sz : Nat) (s : MachineData) : Prop where
  rdx : s.regs.rdx.toBitVec = genW3 v
  rcx : s.regs.rcx.toBitVec.toNat = tagOf v
  rsi : s.regs.rsi.toBitVec.toNat = sz
  fixed : genFixed v = true

/-- What holds at `cap_rehash__gen`, where the hash is turned into T_GEN's first slot: the whole
64-bit hash in `rax`, the slot word's low half in `rdx`, the node's size in `rsi`. -/
structure GenRegs (v : Node) (sz : Nat) (s : MachineData) : Prop where
  rax : s.regs.rax.toBitVec = genH64 v
  rdx : s.regs.rdx.toBitVec.toNat = hash32 v
  rsi : s.regs.rsi.toBitVec.toNat = sz
  /-- The node is one of T_GEN's (`inGen = genFixed || genVar`): both arms that reach the slot computation say
  so, `cap_rehash__fix` by `genFixed` and the chunk hash by `genVar`. -/
  inGen : inGen v = true

structure GenProbe (g : GenImg) (v : Node) (h sz d : Nat) (s : MachineData) : Prop where
  rax : s.regs.rax.toBitVec.toNat = 8 * g.walk (g.home v) d
  r11 : s.regs.r11.toBitVec = g.base
  rdx : s.regs.rdx.toBitVec.toNat = hash32 v
  rsi : s.regs.rsi.toBitVec.toNat = sz
  lt : d < g.n
  /-- The node is one of T_GEN's. -/
  inGen : inGen v = true
  miss : ∀ e, e < d → g.slot (g.walk (g.home v) e) ≠ 0#64

section Measure
omit [XHost]

/-- A step's room, written out once: the measure of the step at `h` is the room of every cut inside it plus
the room of every step after it. -/
theorem step_room {P h : Nat} (hlt : h < P) : ∃ k, P - h - 1 = k ∧ (P - h) * MW = k * MW + MW := by
  obtain ⟨k, hk⟩ : ∃ k, P - h = k + 1 := ⟨P - h - 1, by omega⟩
  exact ⟨k, by omega, by rw [hk, Nat.add_mul, Nat.one_mul]⟩

/-- The slot computation is below the arm it is reached from. -/
theorem gen_lt_arm {P h : Nat} : (P - h - 1) * MW + (MH - 1) < (P - h - 1) * MW + MF := by
  have h2 : MH - 1 < MF := by unfold MF MH; omega
  omega

/-- **Any room inside a step is below the step's measure.** The general form of `probe_lt_step`,
`hash_lt_step` and `arm_lt_step`, used by the dispatch's six cuts. -/
theorem room_lt_step {P h c : Nat} (hc : c < MW) (hlt : h < P) :
    (P - h - 1) * MW + c < (P - h) * MW := by
  obtain ⟨k, hk, hr⟩ := step_room (P := P) (h := h) hlt
  rw [hk, hr]
  omega

/-- Inside one step, the smaller room is the smaller measure. -/
theorem room_lt {P h c₁ c₂ : Nat} (h12 : c₁ < c₂) :
    (P - h - 1) * MW + c₁ < (P - h - 1) * MW + c₂ := by omega

/-- The dispatch's rooms fit in a step. -/
theorem dispatch_room : MF + 5 < MW := by unfold MF MH MW; omega

/-- The first scan step is below the entry. -/
theorem step_lt_entry {P h : Nat} (hP : P ≤ 2 ^ 32) : (P - h) * MW < ME := by
  have h2 : P - h ≤ 2 ^ 32 := by omega
  have h3 : (P - h) * MW ≤ 2 ^ 32 * MW := Nat.mul_le_mul_right MW h2
  unfold MW ME at *
  omega

end Measure

end ConLecheX86.Prove.Cap16
