import ConLecheX86Text.F2
import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.M3a.LevelInst
import ConLecheX86.M3a.RM
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F5c.ILPTab
import ConLecheX86.F2.Models.AliasIlp

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)

namespace ConLecheX86.F2.Prove.F5c
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5c

/-! ## The u32 lists (names `ks`, levels `vs`) -/

def ULoc.Holds (us : List (BitVec 32)) (top : Nat) (xws : List (BitVec 64)) (n : Nat) (L : List Handle) :
    ULoc → Prop
  | .arena q => q + n ≤ top ∧ ∀ i, i < n → (us.getD (q + i) 0).toNat = L.getD i 0
  | .ext q => q + n ≤ 2 * xws.length ∧ ∀ i, i < n → u32Of xws (q + i) = L.getD i 0
  | .ro a ws q => q + n ≤ 2 * ws.length ∧ a.toNat + 8 * ws.length ≤ 2 ^ 64 ∧
      ∀ i, i < n → u32Of ws (q + i) = L.getD i 0
  | .buf a cs => n ≤ cs.length ∧ a.toNat + 4 * cs.length ≤ 2 ^ 64 ∧ ∀ i, i < n → (cs.getD i 0).toNat = L.getD i 0

def LPLists.OK (L : LPLists) (st : Store) (img : StoreImg2) (n : Nat) : Prop :=
  n = min L.ksL.length L.vsL.length ∧ ULoc.Holds img.us img.top L.xws n L.ksL L.ks ∧
    ULoc.Holds img.us img.top L.xws n L.vsL L.vs ∧ (∀ v ∈ L.vsL.take n, (st.decodeL v).isSome) ∧
    L.xb.toNat + 8 * L.xws.length ≤ 2 ^ 64

/-! ## The stack area (the knot family's form) -/

/-! ## `lvl_subst`: the form this walk passes its lists in -/

/-- The ghost values of a call of `lvl_subst`. -/
structure SubstArgs (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  L : LPLists
  /-- `S_STACK_LIMIT` (`S + 56`), read by `lvl_subst_go`'s guard, and the stack area's lowest byte. -/
  lim : BitVec 64
  lo : BitVec 64

variable [XHost]

def lvlSubstC (V : Tables2) : Contract (SubstArgs V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗ StackCells x.lo t.regs.rsp.toBitVec
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ LPLists.OK x.L x.st x.img t.regs.rdx.toBitVec.toNat ∧
    x.L.Regs t.regs.rdx.toBitVec.toNat t ∧ (x.st.decodeL t.regs.rcx.toBitVec.toNat).isSome ∧
    StackFit x.lo x.lim t.regs.rsp.toBitVec 32
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
    ⌜substLWF2 x.st x.L.ksL x.L.vsL t.regs.rcx.toBitVec.toNat = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ StoreStep2 x.st st' x.img img'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗ StackCells x.lo t.regs.rsp.toBitVec)
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    x.L.acc ∧ StackArea x.lo t.regs.rsp.toBitVec

/-! ## The walk memo of kind 14 -/

/-! ## The contracts -/

/-- The ghost values of a call of the walk or of the entry. -/
structure LPArgs (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  L : LPLists
  /-- the number of pairs `n` (`rdx` at the entry; `r12` in the walk) -/
  n : Nat
  /-- the T14 area (all 16 kinds), its base `S_WALK_BASE`, the generation `S_WALK_GEN` -/
  ws : List (BitVec 64)
  wbase : BitVec 64
  gen : BitVec 32
  /-- `S_STACK_LIMIT` and the stack area's lowest byte -/
  lim : BitVec 64
  lo : BitVec 64

/-- The memory of a call at the state block `S`, arena `B`, stack pointer `r`, with the image `img`, `vi`, the
generation `gen` and the area `ws`. -/
def LPMem {V : Tables2} (x : LPArgs V) (B S r : BitVec 64) (img : StoreImg2) (vi : V.Img) (gen : BitVec 32)
    (ws : List (BitVec 64)) : SepProp :=
  StoreCells2 B S img ∗ V.cells S vi ∗ x.L.cells ∗ LimitCell S x.lim ∗ WalkCells S gen x.wbase ws ∗
    StackCells x.lo r

/-- What both contracts are handed besides the registers. -/
def LPPre {V : Tables2} (x : LPArgs V) : Prop :=
  StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ LPLists.OK x.L x.st x.img x.n ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.gen x.ws

/-- The access facts of a call. -/
def LPAcc {V : Tables2} (x : LPArgs V) (t : MachineData) : Prop :=
  StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ x.L.acc ∧
    WrOK x.wbase (8 * aWords) ∧ StackArea x.lo t.regs.rsp.toBitVec

def ilpGoC (V : Tables2) : Contract (LPArgs V) where
  pre x t := LPMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.img x.vi x.gen x.ws
  args x t := LPPre x ∧ LPTabDec x.st (lpTabOf x.gen x.ws) ∧
    t.regs.rbx.toBitVec = x.L.ks.addr t.regs.r15.toBitVec x.L.xb ∧
    t.regs.rbp.toBitVec = x.L.vs.addr t.regs.r15.toBitVec x.L.xb ∧ t.regs.r12.toBitVec.toNat = x.n ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (∃ E, x.st.decodeE t.regs.rdi.toBitVec.toNat = some E) ∧
    x.st.hasLP t.regs.rdi.toBitVec.toNat = true ∧ StackFit x.lo x.lim t.regs.rsp.toBitVec 0
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ws' : List (BitVec 64),
    ⌜instLPGoTF2 x.L.ksL x.L.vsL t.regs.rdi.toBitVec.toNat { st := x.st, tab := lpTabOf x.gen x.ws } =
        some (s.regs.rax.toBitVec.toNat, { st := st', tab := lpTabOf x.gen ws' }) ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ StoreStep2 x.st st' x.img img' ∧
      ws'.length = aWords ∧ StampsLe x.gen ws' ∧ LPTabDec st' (lpTabOf x.gen ws')⌝ ∗
    LPMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi' x.gen ws'
  ends _ t a s := GiveUpAt t a s
  acc x t := LPAcc x t

/-- **The contract of `inst_lparams`** (`rdi = ks`, `rsi = vs`, `rdx = n`, `rcx = e` an expression handle,
zero-extended): `rax` = `instLPWT memoAlways st ksL vsL e`; the store grows by the walk's interns; the generation
and the T14 area change (a new generation, `walk_wrap` at the carry), no slot above the generation. -/
def ilpC (V : Tables2) : Contract (LPArgs V) where
  pre x t := LPMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.img x.vi x.gen x.ws
  args x t := LPPre x ∧ x.L.Regs x.n t ∧ t.regs.rcx.toBitVec.toNat < 2 ^ 32 ∧
    (∃ E, x.st.decodeE t.regs.rcx.toBitVec.toNat = some E) ∧ StackFit x.lo x.lim t.regs.rsp.toBitVec 32
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32,
    ∃∗ ws' : List (BitVec 64),
    ⌜instLPWTF2 memoAlways x.st x.L.ksL x.L.vsL t.regs.rcx.toBitVec.toNat = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ StoreStep2 x.st st' x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws'⌝ ∗
    LPMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi' gen' ws'
  ends _ t a s := GiveUpAt t a s
  acc x t := LPAcc x t

end ConLecheX86.F2.Prove.F5c
