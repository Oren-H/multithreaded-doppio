import ConLecheX86.F2.Prove.Walk.LiftGoC
import ConLecheX86.F2.Prove.Walk.LiftGoEC
import ConLecheX86.F2.Prove.Walk.KeyRule
import ConLecheX86.F2.Prove.Walk.KeyLook
import ConLecheX86.F2.Prove.Walk.BwClear
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

/-! ## The memo -/

def LiftNP (amount : Nat) (st : Store) (e c : Nat) (r : BitVec 32) : Prop := Stable amount st e c r.toNat

theorem LiftNP.mono {amount : Nat} {st st' : Store} (hwf : st.WF) (hx : Ext st st') (hwf' : st'.WF) {e c : Nat} {r : BitVec 32} (h : LiftNP amount st e c r) : LiftNP amount st' e c r :=
  Stable.mono h hwf hx hwf'

def LnMemo (amount : Nat) (st : Store) (c c' : Wn.NumSt) : Prop :=
  Wn.Key.Memo (Wn.Key.Says (2 ^ 32) 65535 c.num (LiftNP amount st)) c.num c' ∧ c'.old = c.old ∧ c'.wk.mark = c.wk.mark

theorem LnMemo.mono {amount : Nat} {st st' : Store} {c c' : Wn.NumSt} (h : LnMemo amount st c c') (hwf : st.WF) (hx : Ext st st') (hwf' : st'.WF) : LnMemo amount st' c c' :=
  ⟨Wn.Key.Memo.mono h.1 (Wn.Key.Says.mono fun _ _ _ hp => LiftNP.mono hwf hx hwf' hp), h.2⟩

theorem LnMemo.trans {amount : Nat} {st st' : Store} {c c1 c2 : Wn.NumSt} (h : LnMemo amount st c c1) (h' : LnMemo amount st' c1 c2) : LnMemo amount st' c c2 := by
  obtain ⟨h1, h2, h3⟩ := h'
  rw [h.1.num] at h1
  exact ⟨h1, h2.trans h.2.1, h3.trans h.2.2⟩

theorem LnMemo.self {amount : Nat} {st : Store} {c c' : Wn.NumSt} (h : LnMemo amount st c c') : LnMemo amount st c' c' := by
  refine ⟨?_, rfl, rfl⟩
  have h1 := h.1
  rw [h1.num]; exact h1

theorem LnMemo.put {amount : Nat} {st : Store} {c c' : Wn.NumSt} (h : LnMemo amount st c c') {i : Wn.Place} (hi : Wn.IsPlace i) {e d : Nat} (he : e < 2 ^ 32) (hd : d ≤ 65535) {r : BitVec 32}
    (hr : LiftNP amount st e d r) : LnMemo amount st c (Wn.Key.putK c' i (Wn.keyP e d c.num) r) :=
  ⟨Wn.Key.Memo.put h.1 hi (Wn.keyP_of he hd h.1.pos h.1.lt) (Wn.Key.Says.mkP he hd h.1.pos h.1.lt hr), (Wn.Key.putK_old ..).trans h.2.1, (Wn.Key.putK_mark ..).trans h.2.2⟩

def LnOld (S : BitVec 64) (gen : BitVec 32) (wbase : BitVec 64) (ws : List (BitVec 64)) : SepProp := ((S + 532#64) ↦₃₂ gen) ∗ ((S + 928#64) ↦₆₄ wbase) ∗ (wbase ↦₆₄* ws)

def LnCells [XHost] (S lim : BitVec 64) (c : Wn.NumSt) : SepProp := ((S + 56#64) ↦₆₄ lim) ∗ Wn.NumCells S c

structure LnArgs (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  amount : Nat
  nst : Wn.NumSt
  pl : Wn.Place
  lim : BitVec 64

structure LnEArgs where
  st : Store
  img : StoreImg2
  amount : Nat
  nst : Wn.NumSt
  pl : Wn.Place
  lim : BitVec 64

structure LnTArgs (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  nst : Wn.NumSt
  lim : BitVec 64
  gen : BitVec 32
  wbase : BitVec 64
  ws : List (BitVec 64)

variable [XHost]

def lnGoC (V : Tables2) (m dd : Nat) : Contract (LnArgs V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗ LnCells t.regs.r14.toBitVec x.lim x.nst
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧
    t.regs.r13.toBitVec.toNat = x.amount ∧ x.amount < 2 ^ 32 ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
    t.regs.rsi.toBitVec.toNat < satLbr ∧ lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat = false ∧
    Wn.IsPlace x.pl ∧ LnMemo x.amount x.st x.nst x.nst ∧
    48 + m ≤ x.lim.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + m ≤ dd + x.lim.toNat)
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ nst' : Wn.NumSt,
    ⌜lw x.amount t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.st = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧ LnMemo x.amount st' x.nst nst'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗ LnCells t.regs.r14.toBitVec x.lim nst')
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ Wn.NumAcc t.regs.r14.toBitVec

def lnGoEC (dd : Nat) : Contract LnEArgs where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ LnCells t.regs.r14.toBitVec x.lim x.nst
  args x t := StoreImgOK2 x.st x.img ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
    Wn.IsPlace x.pl ∧ LnMemo x.amount x.st x.nst x.nst ∧
    64 ≤ x.lim.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 64 ≤ dd + x.lim.toNat) ∧ 32 ≤ dd
  post x t s := ∃∗ nst' : Wn.NumSt,
    ⌜s.regs.rax.toBitVec = t.regs.rdi.toBitVec ∧
      Stable x.amount x.st t.regs.rdi.toBitVec.toNat satLbr t.regs.rdi.toBitVec.toNat ∧ LnMemo x.amount x.st x.nst nst'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ LnCells t.regs.r14.toBitVec x.lim nst')
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ Wn.NumAcc t.regs.r14.toBitVec

def lnC (V : Tables2) (m dd : Nat) : Contract (LnTArgs V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗ LnCells t.regs.r14.toBitVec x.lim x.nst ∗
    (LnOld t.regs.r14.toBitVec x.gen x.wbase x.ws ∗ memRegion (t.regs.r14.toBitVec + 3920#64) 8)
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧ Wn.NumOK x.nst ∧
    48 + m ≤ x.lim.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 32 + m ≤ dd + x.lim.toNat) ∧
    64 ≤ t.regs.rsp.toBitVec.toNat ∧ 80 ≤ dd + 16 ∧ x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.gen x.ws
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ nst' : Wn.NumSt, ∃∗ gen' : BitVec 32, ∃∗ ws' : List (BitVec 64),
    ⌜liftLBWF2 memoAlways x.st t.regs.rsi.toBitVec.toNat t.regs.rdi.toBitVec.toNat t.regs.rdx.toBitVec.toNat = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧ Wn.NumOK nst' ∧
      (nst'.wk.mark = x.nst.wk.mark ∨ nst'.wk.mark = x.nst.wk.mark - 1#64) ∧ ws'.length = aWords ∧ StampsLe gen' ws'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗ LnCells t.regs.r14.toBitVec x.lim nst' ∗
      (LnOld t.regs.r14.toBitVec gen' x.wbase ws' ∗ memRegion (t.regs.r14.toBitVec + 3920#64) 8))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ Wn.NumAcc t.regs.r14.toBitVec ∧ WrOK x.wbase (8 * aWords)

end ConLecheX86.F2.Prove.Walk
