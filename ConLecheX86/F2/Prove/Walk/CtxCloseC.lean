import ConLecheX86.F2.Prove.Walk.CtxGoC
import ConLecheX86.F2.Prove.Walk.AbsC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

/-- The ghost values of a call of `ctx_close`: `vs` the nest, `low` what the cut's word held, `cw` the open context's entries, four units each. -/
structure CloseArgs (V : Tables2) extends LooseArgs V where
  vs : List Handle
  low : BitVec 32
  cw : List (BitVec 32)
  opened : List Handle
  lows : List Nat
  pw : PW
  c48 : BitVec 64

variable [XHost]

/-- **The open context serves the closing of the nest `vs` from the depth `d` on.** -/
structure CloseOK (st : Store) (us cw : List (BitVec 32)) (S : BitVec 64) (d : Nat) (vs opened : List Handle) (lows : List Nat) (top : BitVec 64) : Prop where
  len : cw.length = 4 * ctxN
  rd : RdOK (S + 277872640#64) (4 * (4 * ctxN))
  /-- the text adds the two numbers in 64 bits -/
  bnd : d + vs.length < 2 ^ 64
  places : ∀ (w idx ty : Nat), st.viewE? w = some (.fvar idx ty) → PlaceOK us cw d vs w idx
  low : 0 < vs.length → d + vs.length ≤ ctxN → ∀ w ∈ vs, (cw.getD (4 * (d + vs.length - 1) + 3) 0#32).toNat ≤ w
  ctab : ConLecheX86.F2.Prove.Ctx.CtxTab st opened lows top cw
  cpl : ConLecheX86.F2.Prove.Ctx.CtxPlaces opened us
  /-- the nest is open -/
  opn : 0 < vs.length → d < ctxN → min (d + vs.length) ctxN ≤ opened.length

structure PwIn (st : Store) (opened : List Handle) (pw : PW) : Prop where
  tab : ConLecheX86.F2.Prove.Ctx.PlaceTab st opened pw.ser pw.sers pw.tab
  num : Wn.NumOK pw.nst

/-- **The contract of `ctx_close`** at the reservation `dd + 16` (`dd` is `ctx_go`'s), the makers' reservation `m`. -/
def ctxCloseC (V : Tables2) (m dd : Nat) : Contract (CloseArgs V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    CxCellsB t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws x.low x.cw x.pw ∗ ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ x.c48)
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
    t.regs.rdx.toBitVec.toNat = x.vs.length ∧ CloseOK x.st x.img.us x.cw t.regs.r14.toBitVec t.regs.rsi.toBitVec.toNat x.vs x.opened x.lows x.pw.top ∧
    PwIn x.st x.opened x.pw ∧ Wn.NumGeom t.regs.r14.toBitVec ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.gen x.ws ∧
    48 + m ≤ x.lim.toNat ∧ 32 ≤ m ∧ 16 ≤ t.regs.rsp.toBitVec.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 32 + m ≤ dd + x.lim.toNat)
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32,
    ∃∗ ws' : List (BitVec 64), ∃∗ low' : BitVec 32, ∃∗ pw' : PW, ∃∗ c' : BitVec 64,
    ⌜closeWF2 t.regs.rsi.toBitVec.toNat x.vs t.regs.rdi.toBitVec.toNat 0 x.st = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧
      (∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws gen' ws') ∧ pw'.top = x.pw.top ∧ (pw'.nst.wk.mark = x.pw.nst.wk.mark ∨ pw'.nst.wk.mark = 3#64) ∧ PwIn st' x.opened pw'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      CxCellsB t.regs.r14.toBitVec x.lim gen' x.wbase ws' low' x.cw pw' ∗ ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ c'))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK x.wbase (8 * aWords) ∧ ConLecheX86.F2.Prove.Ctx.PlaceAcc t.regs.r14.toBitVec ∧ WrOK (t.regs.r14.toBitVec + Wn.oWn) (8 * Wn.wnWords) ∧
    ConLecheX86.Hand.Kept.WkTab.WkAcc t.regs.r14.toBitVec

end ConLecheX86.F2.Prove.Walk
