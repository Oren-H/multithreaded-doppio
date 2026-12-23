import ConLecheX86.F2.Prove.Walk.AbsC
import ConLecheX86.F2.Prove.Walk.AbsModel
import ConLecheX86.F2.Prove.Walk.AbsCode
import ConLecheX86.Prove.Walk.AbsGoC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

/-- **What a live slot of kind 2 holds** at the store `st`, for the call's `d`, `k`: the memo-free walk from `st`
returns the slot's result for the visit the key encodes, and leaves `st` as it is. -/
def AbsP (d k : Nat) (st : Store) (key : BitVec 64) (res : BitVec 32) : Prop :=
  ∀ e c, e < 2 ^ 32 → c < 2 ^ 31 → key = absKey e c → StableR d k st e c res.toNat

/-- The entry's test `cmpq $2147483647, %rcx; jae ..` not taken: the cursor is below the bound. -/
theorem absLim_ult {a : BitVec 64} (h : a.ult 2147483647#64 = true) : a.toNat < absLim := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h
  unfold absLim; omega

/-- A binder's test `leaq 1(%rbp), %rsi; cmpq $2147483647, %rsi; jae ..` not taken: `c + 1 < absLim`. -/
theorem absLim_succ {r : BitVec 64} {c : Nat} (hr : r.toNat = c) (hc : c < absLim)
    (h : BitVec.ult (r + 1#64) 2147483647#64 = true) : c + 1 < absLim := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat] at h
  unfold absLim at *
  omega

/-- The ghost values of a call of `abs_go`. -/
structure AbsArgs (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  d : Nat
  k : Nat
  ws : List (BitVec 64)
  wbase : BitVec 64
  gen : BitVec 32
  lim : BitVec 64

variable [XHost]

/-- **The contract of `abs_go`** at the reservation `dd`, the makers' reservation `m`. -/
def absGoC (V : Tables2) (m dd : Nat) : Contract (AbsArgs V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    LiftCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧
    t.regs.r13.toBitVec.toNat = x.d + x.k * 2 ^ 32 ∧ x.d < 2 ^ 32 ∧ x.k < 2 ^ 32 ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
    t.regs.rsi.toBitVec.toNat < absLim ∧ fvCut x.st t.regs.rdi.toBitVec.toNat = false ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧
    MemoOK (AbsP x.d x.k x.st) absWalkKind x.gen x.ws ∧ StampsLe x.gen x.ws ∧
    48 + m ≤ x.lim.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + m ≤ dd + x.lim.toNat)
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ws' : List (BitVec 64),
    ⌜awr x.d x.k t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.st = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ MemoOK (AbsP x.d x.k st') absWalkKind x.gen ws' ∧ StampsLe x.gen ws' ∧
      ∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws x.gen ws'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      LiftCells t.regs.r14.toBitVec x.lim x.gen x.wbase ws')
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK x.wbase (8 * aWords)

end ConLecheX86.F2.Prove.Walk
