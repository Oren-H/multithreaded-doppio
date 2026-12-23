import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.Kept.CtGet
import ConLecheX86.F2.Prove.Kept.CtPut
import ConLecheX86.Prove.F5c.CtAtC
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc FuelCell)
open ConLecheX86.F2.Prove.Env (EnvRep envFindC)
open ConLecheX86.F2.Prove.Kept (ctyRead cvalRead halfGetC)
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs NameOK)

namespace ConLecheX86.F2.Prove.F5c.CtAt
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5c

/-- The ghost values of a call of `const_ty_at` / `const_val_at`. -/
structure CtArgs (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  /-- the environment view and its image -/
  env : EnvV
  e : EnvImg
  /-- `S_FUEL` -/
  f : Nat
  /-- `S_LIT_RES` (S + 704), read by `kr_fresh` -/
  lit : BitVec 64
  /-- the T14 area, its base, the generation (inst_lparams' memo) -/
  ws : List (BitVec 64)
  wbase : BitVec 64
  gen : BitVec 32
  /-- `S_STACK_LIMIT` and the stack area's lowest byte -/
  lim : BitVec 64
  lo : BitVec 64
  /-- the const node and its fields -/
  k : Nat
  n : Nat
  us : Nat

/-- The memory of a call at `B` (`r15`), `S` (`r14`), stack pointer `r`. -/
def CtMem {V : Tables2} (x : CtArgs V) (B S r : BitVec 64) (img : StoreImg2) (vi : V.Img) (f : Nat) (gen : BitVec 32)
    (ws : List (BitVec 64)) : SepProp :=
  StoreCells2 B S img ∗ V.cells S vi ∗ EnvCells S x.e ∗ FuelCell S f ∗ ((S + 704#64) ↦₆₄ x.lit) ∗
    LimitCell S x.lim ∗ WalkCells S gen x.wbase ws ∗ StackCells x.lo r

/-- What both contracts are handed besides `rdi = k` and the stack. -/
def CtPre {V : Tables2} (x : CtArgs V) : Prop :=
  StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ EnvRep x.st x.env x.img x.e ∧
    x.st.viewE? x.k = some (.const x.n x.us) ∧ (x.st.decodeE x.k).isSome ∧ x.f < 2 ^ 64 ∧
    x.lit.getLsbD 0 = x.st.natRes ∧ (x.lit.getLsbD 1, x.lit.getLsbD 2) = x.st.strRes ∧ (x.env.ovl = [] → NameOK x.st x.env x.img.us) ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.gen x.ws

variable [XHost] in
/-- The access facts of a call. -/
def CtAcc {V : Tables2} (x : CtArgs V) (t : MachineData) : Prop :=
  StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ EnvAcc x.e ∧
    WrOK x.wbase (8 * aWords) ∧ StackArea x.lo t.regs.rsp.toBitVec

/-- The put's ghost: `kr_fresh`'s values at the store `st1` with image `img1`, the key `k`, the value `r`. -/
def putArgs {V : Tables2} (x : CtArgs V) (st1 : Store) (img1 : StoreImg2) (r : Nat) : ConLecheX86.F2.Prove.Kept.CtPut.Args :=
  ⟨⟨st1, img1, x.env, BitVec.ofNat 64 x.e.n, x.lit, x.lim, x.lo, x.k⟩, x.k, r⟩

def CtPost {V : Tables2} (o : Nat) (read : List (BitVec 32) → Nat → Nat) (pick : CInfoH → Option Handle)
    (x : CtArgs V) (S : BitVec 64) (rax : Nat) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (ws' : List (BitVec 64))
    (gen' : BitVec 32) (f' : Nat) : Prop :=
  f' ≤ x.f ∧ ws'.length = aWords ∧ StampsLe gen' ws' ∧
  (if read x.img.us x.k ≠ 0 then
    rax = read x.img.us x.k ∧ st' = x.st ∧ img' = x.img ∧ vi' = x.vi
  else
    ∃ (c : CInfoH) (tm : Handle) (usL : List Handle) (st1 : Store) (img1 : StoreImg2),
      x.env.findV x.st x.n = some c ∧ pick c = some tm ∧ x.st.viewLs? x.us = some usL ∧
      instLPWTF2 memoAlways x.st c.cv.lps usL tm = some (rax, st1) ∧ 0 < rax ∧ rax < 2 ^ 32 ∧
      StoreImgOK2 st1 img1 ∧ V.ok st1 img1 vi' ∧ V.acc S vi' ∧ StoreStep2 x.st st1 x.img img1 ∧
      ConLecheX86.F2.Prove.Kept.CtPut.Post o (putArgs x st1 img1 rax) st' img')

variable [XHost]

end ConLecheX86.F2.Prove.F5c.CtAt
