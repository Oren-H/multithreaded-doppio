import AsmRead
import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.M3a.LevelInst
import ConLecheX86.M3a.RM

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F7 (StoreStep cStackSlack LimitCell)

namespace ConLecheX86.Prove.F5c

/-! ## The u32 lists (names `ks`, levels `vs`) -/

/-- The u32 number `m` of a word list (two per word, the low half first): the form `FieldsOK` gives an L_LIST's
payload in. -/
def u32Of (ws : List (BitVec 64)) (m : Nat) : Nat := (ws.getD (m / 2) 0#64).toNat / 2 ^ (32 * (m % 2)) % 2 ^ 32

inductive ULoc where
  | arena (q : Nat)
  | ext (q : Nat)
  | ro (a : BitVec 64) (ws : List (BitVec 64)) (q : Nat)
  | buf (a : BitVec 64) (cs : List (BitVec 32))

/-- The address of a list's first cell. -/
def ULoc.addr (B xb : BitVec 64) : ULoc → BitVec 64
  | .arena q => B + BitVec.ofNat 64 (4 * q)
  | .ext q => xb + BitVec.ofNat 64 (4 * q)
  | .ro a _ q => a + BitVec.ofNat 64 (4 * q)
  | .buf a _ => a

/-- The first `n` cells of the list at `l` hold the first `n` of `L`: in the arena below its top `top` (so no
maker changes them), or in the extra word list `xws`. -/
def ULoc.Holds (ws : List (BitVec 64)) (top : Nat) (xws : List (BitVec 64)) (n : Nat) (L : List Handle) :
    ULoc → Prop
  | .arena q => q + n ≤ 2 * top ∧ ∀ i, i < n → u32Of ws (q + i) = L.getD i 0
  | .ext q => q + n ≤ 2 * xws.length ∧ ∀ i, i < n → u32Of xws (q + i) = L.getD i 0
  | .ro a ws q => q + n ≤ 2 * ws.length ∧ a.toNat + 8 * ws.length ≤ 2 ^ 64 ∧
      ∀ i, i < n → u32Of ws (q + i) = L.getD i 0
  | .buf a cs => n ≤ cs.length ∧ a.toNat + 4 * cs.length ≤ 2 ^ 64 ∧ ∀ i, i < n → (cs.getD i 0).toNat = L.getD i 0

/-- A list's own cells, read-only: its word list's, or a buffer's (none for a list in the arena or the extra word
list). -/
def ULoc.cells : ULoc → SepProp
  | .ro a ws _ => a ↦₆₄ᵣ* ws
  | .buf a cs => ConLecheX86.Prove.F9.pointsToWords32RO a cs
  | _ => emp

/-- The same cells owned (read-write), as a caller that owns them holds them: they lend as `ULoc.cells`. -/
def ULoc.own : ULoc → SepProp
  | .ro a ws _ => a ↦₆₄* ws
  | .buf a cs => ConLecheX86.Prove.Store.pointsToWords32 a cs
  | _ => emp

/-- A list's own cells may be read. -/
def ULoc.acc [XHost] : ULoc → Prop
  | .ro a ws _ => RdOK a (8 * ws.length)
  | .buf a cs => RdOK a (4 * cs.length)
  | _ => True

structure LPLists where
  xb : BitVec 64
  xws : List (BitVec 64)
  ks : ULoc
  vs : ULoc
  ksL : List Handle
  vsL : List Handle

/-- What the lists must be at a call with `n` pairs (`rdx`) from the store `st` and the image `img`: `n` is the
shorter list's length; the first `n` of each are in memory; every level of `vsL` that is read decodes. -/
def LPLists.OK (L : LPLists) (st : Store) (img : StoreImg) (n : Nat) : Prop :=
  n = min L.ksL.length L.vsL.length ∧ L.ks.Holds img.ws img.top L.xws n L.ksL ∧
    L.vs.Holds img.ws img.top L.xws n L.vsL ∧ (∀ v ∈ L.vsL.take n, (st.decodeL v).isSome) ∧
    L.xb.toNat + 8 * L.xws.length ≤ 2 ^ 64

/-- The extra word list's cells and the lists' own cells, all read-only. -/
def LPLists.cells (L : LPLists) : SepProp := (L.xb ↦₆₄ᵣ* L.xws) ∗ L.ks.cells ∗ L.vs.cells

/-- The extra word list and the buffers may be read. -/
def LPLists.acc [XHost] (L : LPLists) : Prop := RdOK L.xb (8 * L.xws.length) ∧ L.ks.acc ∧ L.vs.acc

/-- The registers of the lists: `rdi = ks`, `rsi = vs`, `rdx = n`. -/
def LPLists.Regs (L : LPLists) (n : Nat) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = L.ks.addr t.regs.r15.toBitVec L.xb ∧
    t.regs.rsi.toBitVec = L.vs.addr t.regs.r15.toBitVec L.xb ∧ t.regs.rdx.toBitVec.toNat = n

/-! ## The stack area (the knot family's form) -/

/-- The stack area of an entry at `r`: its bytes from `lo` (any values). -/
def StackCells (lo r : BitVec 64) : SepProp := memRegion lo (r.toNat - lo.toNat)

/-- What a call's stack must be: `C_STACK_SLACK` bytes of the area lie below the limit word; an unguarded entry's
`need` bytes lie above `lo`. -/
def StackFit (lo lim r : BitVec 64) (need : Nat) : Prop :=
  lo.toNat + cStackSlack ≤ lim.toNat ∧ lo.toNat + need ≤ r.toNat

/-! ## `lvl_subst`: the form this walk passes its lists in -/

/-- The ghost values of a call of `lvl_subst`. -/
structure SubstArgs (V : Tables) where
  st : Store
  img : StoreImg
  vi : V.Img
  L : LPLists
  /-- `S_STACK_LIMIT` (`S + 56`), read by `lvl_subst_go`'s guard, and the stack area's lowest byte. -/
  lim : BitVec 64
  lo : BitVec 64

variable [XHost]

def lvlSubstC (V : Tables) : Contract (SubstArgs V) where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗ StackCells x.lo t.regs.rsp.toBitVec
  args x t := StoreImgOK x.st x.img ∧ V.ok x.st x.img x.vi ∧ x.L.OK x.st x.img t.regs.rdx.toBitVec.toNat ∧
    x.L.Regs t.regs.rdx.toBitVec.toNat t ∧ (x.st.decodeL t.regs.rcx.toBitVec.toNat).isSome ∧
    StackFit x.lo x.lim t.regs.rsp.toBitVec 32
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg, ∃∗ vi' : V.Img,
    ⌜substLW x.st x.L.ksL x.L.vsL t.regs.rcx.toBitVec.toNat = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ StoreStep x.st st' x.img img'⌝ ∗
    (StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗ StackCells x.lo t.regs.rsp.toBitVec)
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    x.L.acc ∧ StackArea x.lo t.regs.rsp.toBitVec

/-! ## The walk memo of kind 14 -/

abbrev kILP : Nat := 14

/-! ## The contracts -/

/-- The ghost values of a call of the walk or of the entry. -/
structure LPArgs (V : Tables) where
  st : Store
  img : StoreImg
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

/-- The state words the walk reads besides the limit: `S_WALK_GEN` (532, u32), `S_WALK_BASE` (928), and the
T14 area. -/
def WalkCells (S : BitVec 64) (gen : BitVec 32) (wbase : BitVec 64) (ws : List (BitVec 64)) : SepProp :=
  ((S + 532#64) ↦₃₂ gen) ∗ ((S + 928#64) ↦₆₄ wbase) ∗ (wbase ↦₆₄* ws)

/-- The memory of a call at the state block `S`, arena `B`, stack pointer `r`, with the image `img`, `vi`, the
generation `gen` and the area `ws`. -/
def LPMem {V : Tables} (x : LPArgs V) (B S r : BitVec 64) (img : StoreImg) (vi : V.Img) (gen : BitVec 32)
    (ws : List (BitVec 64)) : SepProp :=
  StoreCells B S img ∗ V.cells S vi ∗ x.L.cells ∗ LimitCell S x.lim ∗ WalkCells S gen x.wbase ws ∗
    StackCells x.lo r

/-- What both contracts are handed besides the registers. -/
def LPPre {V : Tables} (x : LPArgs V) : Prop :=
  StoreImgOK x.st x.img ∧ V.ok x.st x.img x.vi ∧ x.L.OK x.st x.img x.n ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.gen x.ws

/-- The access facts of a call. -/
def LPAcc {V : Tables} (x : LPArgs V) (t : MachineData) : Prop :=
  StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ x.L.acc ∧
    WrOK x.wbase (8 * aWords) ∧ StackArea x.lo t.regs.rsp.toBitVec

/-- **The contract of `inst_lparams`** (`rdi = ks`, `rsi = vs`, `rdx = n`, `rcx = e` an expression handle,
zero-extended): `rax` = `instLPW memoAlways st ksL vsL e`; the store grows by the walk's interns; the generation
and the T14 area change (a new generation, `walk_wrap` at the carry), no slot above the generation. -/
def ilpC (V : Tables) : Contract (LPArgs V) where
  pre x t := LPMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.img x.vi x.gen x.ws
  args x t := LPPre x ∧ x.L.Regs x.n t ∧ t.regs.rcx.toBitVec.toNat < 2 ^ 32 ∧
    (∃ E, x.st.decodeE t.regs.rcx.toBitVec.toNat = some E) ∧ StackFit x.lo x.lim t.regs.rsp.toBitVec 32
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32,
    ∃∗ ws' : List (BitVec 64),
    ⌜instLPW memoAlways x.st x.L.ksL x.L.vsL t.regs.rcx.toBitVec.toNat = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ StoreStep x.st st' x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws'⌝ ∗
    LPMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi' gen' ws'
  ends _ t a s := GiveUpAt t a s
  acc x t := LPAcc x t

end ConLecheX86.Prove.F5c
