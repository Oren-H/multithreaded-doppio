import X86WP.Loop.Tactic
import Kraken.X64.Parser
import X86WP.Heap.FldSimp
import ConLecheX86.Prove.Env.View

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt RdOK WrOK)

namespace ConLecheX86.Prove.Env.LitRes

/-! ## What the code computes -/

/-- The handle in H slot `i`. -/
def hsl (hs : List (BitVec 32)) (i : Nat) : Nat := (hs.getD i 0#32).toNat

/-- The fifteen slots, in the text's order: con-leche's `litName`, then `Char.ofNat`. -/
def litSlots : List Nat := [3, 4, 5, 94, 95, 96, 97, 98, 99, 18, 19, 20, 16, 100, 22]

/-- `n` is one of the fifteen names. -/
def isLit (hs : List (BitVec 32)) (n : Nat) : Bool := litSlots.any fun i => hsl hs i == n

/-- The name in slot `i` has a nonzero name word. -/
def dcl (ws : List (BitVec 64)) (hs : List (BitVec 32)) (i : Nat) : Bool := nw ws (hsl hs i) != 0

/-- The three names of a `Nat` literal are declared. -/
def natB (ws : List (BitVec 64)) (hs : List (BitVec 32)) : Bool := dcl ws hs 3 && dcl ws hs 4 && dcl ws hs 5

/-- Those and the nine further names of a byte array literal are declared. -/
def byteB (ws : List (BitVec 64)) (hs : List (BitVec 32)) : Bool :=
  natB ws hs && dcl ws hs 94 && dcl ws hs 95 && dcl ws hs 96 && dcl ws hs 97 && dcl ws hs 98 && dcl ws hs 99 &&
    dcl ws hs 18 && dcl ws hs 19 && dcl ws hs 20

/-- Those and the three further names of a string literal are declared. -/
def strB (ws : List (BitVec 64)) (hs : List (BitVec 32)) : Bool :=
  byteB ws hs && dcl ws hs 16 && dcl ws hs 100 && dcl ws hs 22

/-- The byte the code stores: bit 0 a `Nat` literal's flag, bit 1 a string literal's, bit 2 a byte array literal's. -/
def litByte (ws : List (BitVec 64)) (hs : List (BitVec 32)) : Nat :=
  (natB ws hs).toNat + 2 * (strB ws hs).toNat + 4 * (byteB ws hs).toNat

/-- **The word at `S + 704` after the call.** -/
def litWord (lr : BitVec 64) (ws : List (BitVec 64)) (hs : List (BitVec 32)) (n : Nat) : BitVec 64 :=
  if isLit hs n then putW lr 0 .W8 (BitVec.ofNat 8 (litByte ws hs)) else lr

/-! ## Lemmas on the compares -/

theorem sw_toNat {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (hn : n < 2 ^ 32) : (r.setWidth 32).toNat = n := by
  rw [BitVec.toNat_setWidth, hr]; exact Nat.mod_eq_of_lt hn

theorem hsl_of_sw {r : BitVec 64} {n : Nat} {hs : List (BitVec 32)} {i : Nat} (hr : r.toNat = n) (hn : n < 2 ^ 32)
    (h : r.setWidth 32 = hs.getD i 0#32) : hsl hs i = n := by
  unfold hsl; rw [← h]; exact sw_toNat hr hn

theorem hsl_ne_of_sw {r : BitVec 64} {n : Nat} {hs : List (BitVec 32)} {i : Nat} (hr : r.toNat = n)
    (hn : n < 2 ^ 32) (h : (r.setWidth 32 == hs.getD i 0#32) = false) : (hsl hs i == n) = false := by
  unfold hsl
  rw [beq_eq_false_iff_ne] at h ⊢
  intro he; apply h
  apply BitVec.eq_of_toNat_eq
  rw [sw_toNat hr hn, he]

theorem isLit_of_sw {r : BitVec 64} {n : Nat} {hs : List (BitVec 32)} {i : Nat} (hr : r.toNat = n)
    (hn : n < 2 ^ 32) (h : r.setWidth 32 = hs.getD i 0#32) (hi : i ∈ litSlots) : isLit hs n = true := by
  unfold isLit
  rw [List.any_eq_true]
  exact ⟨i, hi, by rw [hsl_of_sw hr hn h]; exact beq_self_eq_true n⟩

/-! ## Lemmas on the name-word tests and the byte -/
theorem sw64_toNat (b : BitVec 32) : (BitVec.setWidth 64 b).toNat = b.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))

theorem sw8_eq {r : BitVec 64} {b : Nat} (h : r.toNat % 2 ^ 8 = b) : BitVec.setWidth 8 r = BitVec.ofNat 8 b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, ← h, Nat.mod_mod]

/-! ## The contract -/

/-- The registers the code keeps besides System V's: `rax rsi rdi r8 r9 r10 r11`. -/
def Keeps (t s : MachineData) : Prop :=
  s.regs.rax = t.regs.rax ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r8 = t.regs.r8 ∧
    s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11

variable [XHost]

/-- A return of a leaf whose memory post is a given assertion: the contract's outcome. -/
theorem leaf_ret {α : Type} {c : Contract α} {x : α} {R P : SepProp} {ra : Int64} {t st : MachineData}
    (hpost : c.post x t.noMem st.noMem = P)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : c.res x t.noMem st.noMem)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗ (P ∗ R)) :
    c.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  rw [hpost, BitVec.sub_zero]
  exact SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

theorem isLit_false {hs : List (BitVec 32)} {n : Nat}
    (h : ∀ i ∈ litSlots, (hsl hs i == n) = false) : isLit hs n = false := by
  unfold isLit
  rw [List.any_eq_false]
  exact fun i hi => by simp [h i hi]

inductive Cut | entry | set | store

/-- The registers at every cut: System V's, DF, `Kept`, the kept registers, `r14`/`r15`. -/
def Base (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ Keeps t s

end ConLecheX86.Prove.Env.LitRes
