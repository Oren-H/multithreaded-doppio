import ConLecheX86.Prove.F7.KCallX
import ConLecheX86.Prove.F7.EnvKView
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.M3a.IotaOps
import ConLecheX86.M3a.SubstL

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.Prove.F7

/-! ## u32 lists at an address -/

/-- The u32 number `m` of a word list (two per word, the low half first). -/
def u32W (ws : List (BitVec 64)) (m : Nat) : Nat := (ws.getD (m / 2) 0#64).toNat / 2 ^ (32 * (m % 2)) % 2 ^ 32

/-- The word list of the environment area whose list base is `base`. -/
def areaWs (e : EnvImg) (base : BitVec 64) : List (BitVec 64) := if base = e.eb then e.ews else e.rws

/-- **Where a u32 list handed to a walk lies**: u32 cells `q, q+1, ..` of the arena (from `B`), of an environment
area (from its list base `base`), or a caller's buffer at `a` holding the cells `cs` (read only). -/
inductive KLoc where
  | arena (q : Nat)
  | env (base : BitVec 64) (q : Nat)
  | buf (a : BitVec 64) (cs : List (BitVec 32))

/-- The address of the list's first cell (`B` = `r15`). -/
def KLoc.addr (B : BitVec 64) : KLoc → BitVec 64
  | .arena q => B + BitVec.ofNat 64 (4 * q)
  | .env base q => base + BitVec.ofNat 64 (4 * q)
  | .buf a _ => a

/-- The first `n` cells at the place hold the first `n` of `L`: in the arena below its top (no maker changes them),
in an environment area (read only inside the knot), or in the buffer. -/
def KLoc.Holds (img : StoreImg) (e : EnvImg) (n : Nat) (L : List Handle) : KLoc → Prop
  | .arena q => q + n ≤ 2 * img.top ∧ ∀ i, i < n → u32W img.ws (q + i) = L.getD i 0
  | .env base q => (base = e.eb ∨ base = e.rb) ∧ q + n ≤ 2 * (areaWs e base).length ∧
      ∀ i, i < n → u32W (areaWs e base) (q + i) = L.getD i 0
  | .buf a cs => n ≤ cs.length ∧ a.toNat + 4 * cs.length ≤ 2 ^ 64 ∧
      ∀ i, i < n → (cs.getD i 0).toNat = L.getD i 0

/-- The caller's cells of a list: the buffer's (none for a list in the image). -/
def KLoc.cells : KLoc → SepProp
  | .buf a cs => ConLecheX86.Prove.Store.pointsToWords32 a cs
  | _ => emp

section Acc

variable [XHost]

/-- The access facts of the caller's cells: the buffer is read. -/
def KLoc.acc : KLoc → Prop
  | .buf a cs => RdOK a (4 * cs.length)
  | _ => True

end Acc

/-! ## `inst_lparams` and `lvl_subst`: two lists and a handle -/

/-- `inst_lparams(rdi ks, rsi vs, rdx n, rcx e)` / `lvl_subst(rdi ks, rsi vs, rdx n, rcx u)`: the names `ksL` at `ks`,
the levels `vsL` at `vs`, the handle `h` (an expression for `inst_lparams`, a level for `lvl_subst`). -/
structure ILA where
  ks : KLoc
  vs : KLoc
  ksL : List Handle
  vsL : List Handle
  h : Handle

/-- The number of pairs the walk reads: the shorter list's length. -/
def ILA.n (x : ILA) : Nat := min x.ksL.length x.vsL.length

/-- The registers of both walks; every level the walk reads decodes. -/
def ILA.regsL (σ : RState) (x : ILA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.ks.addr t.regs.r15.toBitVec ∧ t.regs.rsi.toBitVec = x.vs.addr t.regs.r15.toBitVec ∧
    t.regs.rdx.toBitVec.toNat = x.n ∧ t.regs.rcx.toBitVec.toNat = x.h ∧
    ∀ v ∈ x.vsL.take x.n, (σ.store.decodeL v).isSome

/-- `inst_lparams`'s registers: as `regsL`, and `h` is an expression node that decodes. -/
def ILA.regsE (σ : RState) (x : ILA) (t : MachineData) : Prop :=
  ILA.regsL σ x t ∧ (σ.store.decodeE x.h).isSome

/-- `lvl_subst`'s registers: as `regsL`, and `h` is a level node that decodes. -/
def ILA.regsU (σ : RState) (x : ILA) (t : MachineData) : Prop :=
  ILA.regsL σ x t ∧ (σ.store.decodeL x.h).isSome

/-- The caller's cells of the two lists. -/
def ILA.xcells (x : ILA) : SepProp := x.ks.cells ∗ x.vs.cells

/-- Their access facts. -/
def ILA.xacc [XHost] (x : ILA) : Prop := x.ks.acc ∧ x.vs.acc

/-- The caller's facts about the image: both lists lie where the registers say. -/
def ILA.xi [XHost] (W : KView) (x : ILA) (xi : KImg (KView.withEnv W)) : Prop :=
  x.ks.Holds xi.img xi.env x.n x.ksL ∧ x.vs.Holds xi.img xi.env x.n x.vsL

def resLv (v : Handle) (σ' : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v ∧ (σ'.store.viewL? v).isSome

/-! ## `inst_rev_range_m`: a handle, a range of u32 cells, a depth -/

/-- `inst_rev_range_m(rdi e, rsi top, rdx k, rcx d)`: the `k` cells `cs` at `top - 4k` (memory order). -/
structure RangeA where
  e : Handle
  top : BitVec 64
  cs : List (BitVec 32)
  d : Nat

/-- The argument handles (memory order). -/
def RangeA.args (x : RangeA) : Array Handle := (x.cs.map BitVec.toNat).toArray

/-- Its registers: every argument handle and `e` decode. -/
def RangeA.regs (σ : RState) (x : RangeA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.e ∧ t.regs.rsi.toBitVec = x.top ∧ t.regs.rdx.toBitVec.toNat = x.cs.length ∧
    t.regs.rcx.toBitVec.toNat = x.d ∧ 4 * x.cs.length ≤ x.top.toNat ∧ (σ.store.decodeE x.e).isSome ∧
    ∀ v ∈ x.cs, (σ.store.decodeE v.toNat).isSome

/-- The caller's cells: the range, read only. -/
def RangeA.xcells (x : RangeA) : SepProp :=
  ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.cs.length)) x.cs

/-- Their access fact. -/
def RangeA.xacc [XHost] (x : RangeA) : Prop :=
  RdOK (x.top - BitVec.ofNat 64 (4 * x.cs.length)) (4 * x.cs.length)

/-! ## The forms -/

section Forms

variable [XHost] (W : KView)

/-- **`inst_lparams` in the knot form** (`fuelTop`; need `nd`): `Red.instLPH ksL vsL e`. -/
def instLPK (nd : Nat) : Contract (KArgs (KView.withEnv W) ILA) :=
  rmCX (KView.withEnv W)
    { regs := ILA.regsE, res := resH, xcells := ILA.xcells, xacc := ILA.xacc, need := nd } (ILA.xi W)
    (fun x _ _ => Red.instLPH x.ksL x.vsL x.h) fuelTop

/-- **`lvl_subst` in the knot form** (`fuelTop`; need `nd`): `Red.substLH ksL vsL u`. -/
def lvlSubstK (nd : Nat) : Contract (KArgs (KView.withEnv W) ILA) :=
  rmCX (KView.withEnv W)
    { regs := ILA.regsU, res := resLv, xcells := ILA.xcells, xacc := ILA.xacc, need := nd } (ILA.xi W)
    (fun x _ _ => Red.substLH x.ksL x.vsL x.h) fuelTop

end Forms

section RangeForm

variable [XHost] (V : KView)

def instRevRangeK (nd : Nat) : Contract (KArgs V RangeA) :=
  rmC V { regs := RangeA.regs, res := resH, xcells := RangeA.xcells, xacc := RangeA.xacc, need := nd }
    (fun x _ _ => Red.instRevRange x.e x.args 0 x.cs.length x.d) fuelTop

end RangeForm

end ConLecheX86.Prove.F7
