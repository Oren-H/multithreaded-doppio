import ConLecheX86.F2.Prove.Walk.MemoKept
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.Prove.Walk.LiftGoC
import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.F2.Prove.Walk.LiftCode
import ConLecheX86.Prove.Store.Tables
import ConLecheX86.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.M3a.RM
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

/-! ## The memo of lift (kind 3) -/

/-- **What a live slot of kind 3 holds** at the store `st`, for the call's `amount`: the memo-free walk from `st`
returns the slot's result for the visit the key encodes, and leaves `st` as it is. -/
def LiftP (amount : Nat) (st : Store) (key : BitVec 64) (res : BitVec 32) : Prop :=
  ∀ e c, e < 2 ^ 32 → c < 2 ^ 16 → key = liftKey e c → Stable amount st e c res.toNat

/-- `LiftP` survives a growth of the store. -/
theorem LiftP.mono {amount : Nat} {st st' : Store} (hwf : st.WF) (hx : Ext st st') (hwf' : st'.WF)
    {key : BitVec 64} {res : BitVec 32} (h : LiftP amount st key res) : LiftP amount st' key res :=
  fun e c he hc hk => (h e c he hc hk).mono hwf hx hwf'

/-- The other tables' predicate gives the names' declaration words (st_mk_proj's need). -/
def VDecl (V : Tables2) : Prop := ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us

/-! ## `lift_go` -/

/-- The ghost values of a call of `lift_go`. -/
structure LiftArgs (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  amount : Nat
  ws : List (BitVec 64)
  wbase : BitVec 64
  gen : BitVec 32
  lim : BitVec 64

variable [XHost]

/-- **The contract of `lift_go`** at the reservation `dd`, the makers' reservation `m`. -/
def liftGoC (V : Tables2) (m dd : Nat) : Contract (LiftArgs V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    LiftCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧
    t.regs.r13.toBitVec.toNat = x.amount ∧ x.amount < 2 ^ 32 ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
    t.regs.rsi.toBitVec.toNat < satLbr ∧ lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat = false ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧
    MemoOK (LiftP x.amount x.st) liftKind x.gen x.ws ∧ StampsLe x.gen x.ws ∧
    48 + m ≤ x.lim.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + m ≤ dd + x.lim.toNat)
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ws' : List (BitVec 64),
    ⌜lw x.amount t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.st = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ MemoOK (LiftP x.amount st') liftKind x.gen ws' ∧ StampsLe x.gen ws' ∧
      ∀ k, k < 16 → k ≠ liftKind → LiveKept k x.gen x.ws x.gen ws'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      LiftCells t.regs.r14.toBitVec x.lim x.gen x.wbase ws')
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK x.wbase (8 * aWords)

/-! ## `lift_loose` -/

/-- The ghost values of a call of `lift_loose`. -/
structure LooseArgs (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  ws : List (BitVec 64)
  wbase : BitVec 64
  gen : BitVec 32
  lim : BitVec 64

/-- **The contract of `lift_loose`** (`rdi` = e, `rsi` = amount, `rdx` = c, all 64-bit) at the reservation
`dd + 16` (`dd` is `lift_go`'s). -/
def liftLooseC (V : Tables2) (m dd : Nat) : Contract (LooseArgs V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    LiftCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.gen x.ws ∧
    48 + m ≤ x.lim.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 32 + m ≤ dd + x.lim.toNat)
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32,
    ∃∗ ws' : List (BitVec 64),
    ⌜liftLBWF2 memoAlways x.st t.regs.rsi.toBitVec.toNat t.regs.rdi.toBitVec.toNat t.regs.rdx.toBitVec.toNat =
        some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧
      ∀ k, k < 16 → k ≠ liftKind → LiveFrom k x.gen x.ws gen' ws'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      LiftCells t.regs.r14.toBitVec x.lim gen' x.wbase ws')
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK x.wbase (8 * aWords)

end ConLecheX86.F2.Prove.Walk
