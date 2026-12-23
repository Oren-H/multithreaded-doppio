import ConLecheX86.Prove.Kept.XGetC
import ConLecheX86.Prove.Kept.LmGetC
import ConLecheX86.Prove.Kept.Tail
import ConLecheX86.Prove.Kept.View
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86Text.F8Tower1

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Kept.TypeGet

/-- The ghost values of a call: the arena words, the X-map image, the tower, the key, the overlay count
`S_OVL_N` (the word at `S + 536`), and the T15 image (with the generation `lm_get` reads at `S + 528`). -/
structure Args where
  ws : List (BitVec 64)
  xt : XImg
  e : Bool
  h : Nat
  n : Nat
  l : LImg

/-- **`kr_type_get`'s answer**: in the eager tower `kr_x_get`'s at KX_INFER (`XGet.ans`, which itself falls back
to T15 inside an overlay); in the plain tower the low half of word 2 when it is nonzero, else `0` outside an
overlay and T15's at memo id 6 inside one. -/
def res (x : Args) : Nat :=
  if x.e then XGet.ans ⟨x.xt, true, 3, x.h, x.n, x.l⟩
  else if lo32 (x.ws.getD (x.h + 2) 0#64) ≠ 0 then lo32 (x.ws.getD (x.h + 2) 0#64)
  else if x.n = 0 then 0 else x.l.get 6 x.h

/-- The cells of a call: the arena, the X-map's cells and the tower flag, the `S_OVL_N` word, T15's cells and the
generation cell. -/
def Cells (S B : BitVec 64) (x : Args) : SepProp :=
  (B ↦₆₄* x.ws) ∗ (XCells S x.xt ∗ TowerCell S x.e) ∗ ((S + 536#64) ↦₆₄ BitVec.ofNat 64 x.n) ∗
    (LCells S x.l ∗ ((S + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen))

variable [XHost]

/-- The contract of `kr_type_get`. -/
def typeGetC : Contract Args where
  pre x t := Cells t.regs.r14.toBitVec t.regs.r15.toBitVec x
  args x t := t.regs.rdi.toBitVec.toNat = x.h ∧ x.h + 2 < x.ws.length ∧ x.ws.length ≤ 2 ^ 32 ∧ XOK x.xt ∧
    x.n < 2 ^ 64 ∧ LOK x.l
  post x t s := ⌜s.regs.rax.toBitVec.toNat = res x⌝ ∗ Cells t.regs.r14.toBitVec t.regs.r15.toBitVec x
  acc x t := RdOK t.regs.r14.toBitVec 4096 ∧ RdOK t.regs.r15.toBitVec (8 * x.ws.length) ∧
    RdOK x.xt.mbase (8 * x.xt.slots.length) ∧ RdOK x.xt.rbase (8 * x.xt.recs.length) ∧
    RdOK x.l.base (8 * x.l.ws.length)

/-! ## The answer on each path -/

/-! ## Words -/

omit [XHost] in
theorem n_eq {N : Nat} (h : BitVec.ofNat 64 N = 0#64) (hN : N < 2 ^ 64) : N = 0 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN] at this
  exact this

omit [XHost] in
theorem n_ne {N : Nat} (h : (BitVec.ofNat 64 N == 0#64) = false) : N ≠ 0 := by
  intro h0; rw [h0] at h; exact absurd h (by decide)

/-! ## The region -/

end ConLecheX86.Prove.Kept.TypeGet

namespace ConLecheX86.Prove.Kept.TypeGet

variable [XHost]

end ConLecheX86.Prove.Kept.TypeGet
