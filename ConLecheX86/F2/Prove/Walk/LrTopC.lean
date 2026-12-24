import ConLecheX86.F2.Prove.Walk.LrC
import ConLecheX86.F2.Prove.Walk.LrTopF
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.Hand.Lx.Contracts
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F5c (LvOK)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecOK)
open ConLecheX86.Hand.Lx (NaOK LxOK LxCells LxAcc lxWordsN)

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

structure TopArgs (V : Tables2) extends Range.Args V where
  L : Handle
  cn : Handle
  usn : Handle
  e : EnvImg
  o : Nat
  c : CInfoH
  us : List Handle
  lxb : BitVec 64
  lxws : List (BitVec 64)
  /-- the installed constants' level names, by the name's handle -/
  nmOf : Handle → Option (List Handle)

/-- The level names. -/
def TopArgs.ks {V : Tables2} (x : TopArgs V) : List Handle := x.c.cv.lps

def TopArgs.ph {V : Tables2} (x : TopArgs V) : Bool := decide (x.e.n ≠ 0)

/-- What holds of the ghost values. -/
structure TopPre {V : Tables2} (x : TopArgs V) : Prop where
  ok : StoreImgOK2 x.st x.img
  vok : V.ok x.st x.img x.vi
  args : ArgsDec x.st x.args x.As
  closed : ∀ (j : Nat) (w : Handle), x.args[j]? = some w → lbrCut x.st w 0 = true
  view : x.st.viewE? x.L = some (.const x.cn x.usn)
  link : ConLecheX86.F2.Prove.Env.nw x.img.us x.cn = x.o
  o0 : x.o ≠ 0
  us0 : x.usn ≠ 0
  rec_ : CRecOK x.e.ews x.e.et x.o x.c
  et : x.e.et ≤ x.e.ews.length
  eb : 0 < x.e.eb.toNat ∧ x.e.eb.toNat + 8 * x.e.ews.length ≤ 2 ^ 64
  en : x.e.n < 2 ^ 64
  lvls : x.st.viewLs? x.usn = some x.us
  lv : LvOK x.ks x.us x.st = true
  len : x.us.length = x.ks.length
  wlen : x.ws.length = aWords
  wbase : x.wbase.toNat + 8 * aWords ≤ 2 ^ 64
  stamps : StampsLe x.gen x.ws
  lx : LxOK x.st x.lxb x.lxws
  lxb : x.lxb.toNat + 8 * lxWordsN ≤ 2 ^ 64
  na : NaOK x.nmOf x.lxb x.lxws
  name : x.e.n = 0 → x.nmOf x.cn = some x.ks

/-- The memory of a call. -/
def TopMem {V : Tables2} (x : TopArgs V) (B S top : BitVec 64) (img : StoreImg2) (vi : V.Img) (tp kk : BitVec 64) (gen : BitVec 32)
    (ws : List (BitVec 64)) (c48 : BitVec 64) (lxws : List (BitVec 64)) : SepProp :=
  (StoreCells2 B S img ∗ V.cells S vi ∗ Range.Cells S top x.toArgs tp kk gen ws c48) ∗ (LxCells S x.lxb lxws ∗ EnvCells S x.e)

/-- The makers' reservation in a call of `inst_rev_range_c` from `inst_lr`. -/
abbrev topRd : Nat := 16

/-- The bytes that `inst_lr` uses before a guard is read: its frame, and a call of `inst_rev_range_c`. -/
abbrev topFl : Nat := 232

variable [XHost]

/-- **The contract of `inst_lr`**, the makers' reservation `dm`, the reservation `dd`; `fl` bytes are used before a guard is read. -/
noncomputable def topC (V : Tables2) (fl dm dd : Nat) : Contract (TopArgs V) where
  pre x t := TopMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsi.toBitVec x.img x.vi x.top0 x.k0 x.gen x.ws x.c0 x.lxws
  args x t := TopPre x ∧ t.regs.rcx.toBitVec.toNat = x.L ∧ t.regs.rdx.toBitVec.toNat = x.vs.length ∧ 4 * x.vs.length ≤ t.regs.rsi.toBitVec.toNat ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ x.st.decodeE t.regs.rdi.toBitVec.toNat = some x.E ∧
    (lbrCut x.st t.regs.rdi.toBitVec.toNat 0 = false → 0 < x.vs.length) ∧
    fl ≤ dd ∧ dd ≤ t.regs.rsp.toBitVec.toNat ∧ t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ tp : BitVec 64, ∃∗ kk : BitVec 64, ∃∗ gen' : BitVec 32,
    ∃∗ ws' : List (BitVec 64), ∃∗ c' : BitVec 64, ∃∗ lxws' : List (BitVec 64),
    ⌜topF x.ph x.ks x.us x.args t.regs.rdi.toBitVec.toNat x.st = some (s.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧
      V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧ Ext x.st st' ∧ ws'.length = aWords ∧ StampsLe gen' ws' ∧ LxOK st' x.lxb lxws' ∧ NaOK x.nmOf x.lxb lxws'⌝ ∗
    TopMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsi.toBitVec img' vi' tp kk gen' ws' c' lxws'
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ WrOK x.wbase (8 * aWords) ∧
    RdOK (t.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) ∧ LxAcc t.regs.r14.toBitVec x.lxb ∧ EnvAcc x.e

end ConLecheX86.F2.Prove.Walk.Lr
