import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.Prove.Env.Contracts
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.F11.TierKeep

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvRep EnvAcc CRecAt ListAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.Prove.F11.Leaf

structure EnvLink [XHost] (V : KView) where
  img : V.Env → EnvImg
  cells : ∀ S B (e : V.Env), V.envCells S B e = EnvCells S (img e)
  ok : ∀ fe st im (e : V.Env), V.envOK fe st im e → EnvRep st fe im (img e)
  acc : ∀ S B (e : V.Env), V.envAcc S B e → EnvAcc (img e)

/-- The W_IB room above `fl`: its top anywhere in `[fl, lim]`, the bytes `[fl, top)` any. -/
def IbFrom (S base lim fl : BitVec 64) : SepProp :=
  ∃∗ top : BitVec 64, ⌜IbRoomOK base top lim ∧ fl.toNat ≤ top.toNat⌝ ∗
    (IbRoom S base top lim ∗ memRegion fl (top.toNat - fl.toNat))

/-- Its access facts: the three state words, the bytes `[fl, lim)` writable. -/
def IbFromAcc [XHost] (S lim fl : BitVec 64) : Prop :=
  RdOK (S + 936#64) 8 ∧ WrOK (S + 944#64) 8 ∧ RdOK (S + 952#64) 8 ∧ WrOK fl (lim.toNat - fl.toNat)

section Fam

variable [XHost] (T : TierI)

/-- Where the names `ks` of an `inst_lparams` call lie: in read-only memory handed over by the caller, or inside the environment image (a CREC's list: `EnvListAt`). -/
inductive KsLoc where
  | ro (A : BitVec 64)
  | env (A : BitVec 64)

/-- The list's address (its count word). -/
def KsLoc.addr : KsLoc → BitVec 64
  | .ro A => A
  | .env A => A

/-- The counted list `ks` lies at `A` in the environment image `e`: word `p` of ENV below its top, or word `p` of
the overlay's record area below its top. -/
def EnvListAt (e : EnvImg) (A : BitVec 64) (ks : List Handle) : Prop :=
  ∃ p, (A = e.eb + BitVec.ofNat 64 (8 * p) ∧ ListAt e.ews e.et p ks) ∨
    (A = e.rb + BitVec.ofNat 64 (8 * p) ∧ ListAt e.rws e.rt p ks)

/-- The ghost arguments of `inst_lparams(rdi ks, rsi vs, rdx n, rcx e)`. -/
structure ILA where
  ks : List Handle
  us : Handle
  vs : List Handle
  e : Handle
  loc : KsLoc

/-- Its ghost arguments: the IND CREC's common data and caps, the W_IB room's state block, base, limit, floor. -/
structure FTA where
  cv : CValH
  caps : IndCapsH
  S : BitVec 64
  rb : BitVec 64
  rl : BitVec 64
  fl : BitVec 64

def ftSig (nd : Nat) : KSig FTA Handle where
  regs σ x _ := LiveE σ.store x.cv.type
  res := resH
  xcells x := IbFrom x.S x.rb x.rl x.fl
  xacc x := IbFromAcc x.S x.rl x.fl
  need := nd

/-- A list of u32 cells at `A`, read-only (`ro`) or owned. -/
def ListCells (ro : Bool) (A : BitVec 64) (vs : List (BitVec 32)) : SepProp :=
  if ro then A ↦₃₂ᵣ* vs else X86WP.Heap.pointsToWords32 A vs

/-- The ghost of a call of `ib_family_key_checks`: the check mode, the depth, the key's level list, its parameters
`ds` (u32 cells `dsw` at `dsA`, read-only when `dsRO`), the family names `cs` (cells `csw` at `csA`, read-only when
`csRO`). -/
structure FkA where
  mode : ConLeche.CheckMode
  d : Nat
  us : Handle
  dsRO : Bool
  dsA : BitVec 64
  dsw : List (BitVec 32)
  csRO : Bool
  csA : BitVec 64
  csw : List (BitVec 32)

/-- The registers (`rdi` d, `rsi` us, `rdx` ds, `rcx` nds, `r8` cs, `r9` ncs; counts as 64-bit numbers, handles
zero-extended) and what the function asks of the model state: every parameter a live expression node, `us` a level
list node, every family name a NAME node. -/
def FkA.regs (σ : RState) (x : FkA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.d ∧ t.regs.rsi.toBitVec.toNat = x.us ∧ t.regs.rdx.toBitVec = x.dsA ∧
    t.regs.rcx.toBitVec.toNat = x.dsw.length ∧ t.regs.r8.toBitVec = x.csA ∧ t.regs.r9.toBitVec.toNat = x.csw.length ∧
    (∀ v ∈ x.dsw, LiveE σ.store v.toNat) ∧ (σ.store.viewLs? x.us).isSome ∧
    ∀ c ∈ x.csw, ∃ v, σ.store.node? c.toNat = some (.n v)

/-- The signature of `ib_family_key_checks` (`need` = `nd`). -/
def fkcSig (nd : Nat) : ISig FkA Unit where
  regs := FkA.regs
  res _ _ _ := True
  xcells x := ListCells x.dsRO x.dsA x.dsw ∗ ListCells x.csRO x.csA x.csw
  xacc x := RdOK x.dsA (4 * x.dsw.length) ∧ RdOK x.csA (4 * x.csw.length)
  need := nd

end Fam

end ConLecheX86.Prove.F11.Leaf
