import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd)

namespace ConLecheX86.F2.Prove.F9.Arms
open_if_ns ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9 ConLecheX86.Prove

/-- The record of a definition, a theorem or an opaque constant with the checked value `cv` and the value `v`. -/
def ValRec (r : DeclH) (cv : CValH) (v : Handle) : Prop := (∃ h, r = .defnDecl cv v h) ∨ r = .thmDecl cv v ∨ r = .opaqueDecl cv v

structure PassA where
  b : Bool
  r : DeclH
  cv : CValH
  v : Handle
  L : BitVec 64

def ownB (w0 : BitVec 64) : Bool := decide (ConLecheX86.Prove.F1.Decl.ownBit w0 = 1)

theorem ownB_word {w0 : BitVec 64} {n : Nat} (h : ConLecheX86.Prove.F1.Decl.FirstW w0 n) (hn : n < 2 ^ 62) : w0 >>> 62 = BitVec.ofNat 64 (ownB w0).toNat := by
  have h1 := h.shr hn
  have h2 := ConLecheX86.Prove.F1.Decl.ownBit_le w0
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h1, BitVec.toNat_ofNat, ownB]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with e | e <;> rw [e] <;> rfl

theorem hintCode_lt3 (h : ReducibilityHint) : ConLecheX86.Prove.F1.Decl.hintCode h < 3 := by cases h <;> simp [ConLecheX86.Prove.F1.Decl.hintCode]

variable [XHost] (A : ArmsIR)

/-- **What `eax` says**: `8`: the level names of both roots are declared; else it is `0`. -/
def resPass (a : PassA) (σ : DS A.C) (s : MachineData) : Prop :=
  (s.regs.rax.toBitVec = 8#64 ∧ A.K.allLPDefinedH (stOR A σ) a.cv.lps a.cv.type = some true ∧ A.K.allLPDefinedH (stOR A σ) a.cv.lps a.v = some true) ∨ s.regs.rax.toBitVec = 0#64

/-- **`names_pass(rdi names, esi cursor, edx type, ecx value, r8 names bit)`** over the arms' cells: with the bit both roots name declared levels alone. -/
def namesPassCR : Contract (AArgsR A PassA) where
  pre x t := ACellsR A x.S x.B x.d x.σ x.g ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧
    (t.regs.rdi.toBitVec = x.a.L ∧ t.regs.rsi.toBitVec.toNat = x.σ.cur ∧ t.regs.rdx.toBitVec.toNat = x.a.cv.type ∧ t.regs.rcx.toBitVec.toNat = x.a.v ∧
      A.LpsL x.S x.B x.d x.a.L x.a.cv.lps ∧ ValRec x.a.r x.a.cv x.a.v ∧ A.RL x.σ x.g x.a.r ∧ A.CurOK x.σ x.g ∧
      t.regs.r8.toBitVec = BitVec.ofNat 64 x.a.b.toNat ∧
      (x.a.b = true → A.K.allLPDefinedH (stOR A x.σ) x.a.cv.lps x.a.cv.type = some true ∧ A.K.allLPDefinedH (stOR A x.σ) x.a.cv.lps x.a.v = some true)) ∧
    A.LoOK x.g x.lo ∧ x.lo.toNat + calleeNeed ≤ t.regs.rsp.toBitVec.toNat
  post x t s := ∃∗ p : DS A.C × A.G, ⌜p.1 = markM A.C x.a.cv x.a.v x.σ ∧ resPass A x.a p.1 s ∧ A.Grows x.σ x.g p.1 p.2 ∧ A.CurOK p.1 p.2⌝ ∗
    (ACellsR A x.S x.B x.d p.1 p.2 ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
  ends _ t a s := GiveUpAt t a s
  acc x t := (A.Acc x.S x.B ∧ DeclRd x.S x.d) ∧ StackArea x.lo t.regs.rsp.toBitVec

end ConLecheX86.F2.Prove.F9.Arms
