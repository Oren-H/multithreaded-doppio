import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.FamForm

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvRep EnvAcc CRecAt ListAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F11.Leaf
open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Leaf

structure EnvLink [XHost] (V : ConLecheX86.F2.Prove.F7.KView) where
  img : V.Env → EnvImg
  cells : ∀ S B (e : V.Env), V.envCells S B e = EnvCells S (img e)
  ok : ∀ fe st im (e : V.Env), V.envOK fe st im e → ConLecheX86.F2.Prove.Env.EnvRep st fe im (img e)
  acc : ∀ S B (e : V.Env), V.envAcc S B e → EnvAcc (img e)

section Fam

variable [XHost] (T : TierI)

/-- **`st_mk_sort(rdi u)`**: M4b's `internSortE u` (`internE (.sort u)`), `u` a live level node. -/
def mkSortK (nd : Nat) : Contract (KArgs T.V N1) :=
  rmC T.V { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.v ∧ LiveL σ.store x.v, res := resH, need := nd }
    (fun x _ _ => @internSortEF2 RState T.I x.v) fuelTop

/-- Its signature. Second form: `rsi` is the arena address of the level list's first u32 cell,
unit `us + 4` (`FieldsOK2`, `.ls`): `r15 + 4 * us + 16`. -/
def ilpSig (nd : Nat) : KSig ConLecheX86.Prove.F11.Leaf.ILA Handle where
  regs σ x t := t.regs.rdi.toBitVec = x.loc.addr + 4#64 ∧
    t.regs.rsi.toBitVec = t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * x.us + 16) ∧
    σ.store.viewLs? x.us = some x.vs ∧ t.regs.rdx.toBitVec.toNat = min x.ks.length x.vs.length ∧
    t.regs.rcx.toBitVec.toNat = x.e ∧ LiveE σ.store x.e
  res := resH
  xcells x := match x.loc with
    | .ro A => LpsRO A x.ks
    | .env _ => emp
  need := nd

def ilpXA (L : EnvLink T.V) (a : KArgs T.V ConLecheX86.Prove.F11.Leaf.ILA) (_ : MachineData) : Prop :=
  match a.a.loc with
  | .ro A => A.toNat + 4 * (a.a.ks.length + 1) ≤ 2 ^ 64
  | .env A => ConLecheX86.Prove.F11.Leaf.EnvListAt (L.img a.x.env) A a.a.ks

def instLPXK (L : EnvLink T.V) (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.Leaf.ILA) :=
  xa (rmC T.V (ilpSig nd)
    (fun x _ _ => @runStoreW RState T.I _ (instLPWTF2 (fun _ _ => true) · x.ks x.vs x.e)) fuelTop) (ilpXA T L)

/-- The entry condition: the plain tower, the room at the call's state block, `(rdi, rsi)` an IND CREC of `cv`,
`caps` in the environment image, as `env_find` leaves it. -/
def ftXA (L : EnvLink T.V) (a : KArgs T.V ConLecheX86.Prove.F11.Leaf.FTA) (t : MachineData) : Prop :=
  a.e = false ∧ a.a.S = a.S ∧
    CRecAt (L.img a.x.env) (.indInfo a.a.cv a.a.caps) t.regs.rdi.toBitVec t.regs.rsi.toBitVec

/-- **`ib_family_telescope(rdi C, rsi base) → rax`** in the knot form at `fuelTop`: M4b's
`familyTelescope mode fe cv caps` at the tier's context. -/
def famTeleXK (mode : ConLeche.CheckMode) (L : EnvLink T.V) (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.Leaf.FTA) :=
  xa (rmC T.V (ConLecheX86.Prove.F11.Leaf.ftSig nd) (fun x fe _ => @familyTelescopeF2 RState T.I mode fe x.cv x.caps) fuelTop) (ftXA T L)

def fkcC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Leaf.FkA) :=
  ibKW T (ConLecheX86.Prove.F11.Leaf.fkcSig nd) (fun x fe =>
    @familyKeyChecksF2 RState T.I x.mode fe x.d x.us (x.dsw.map BitVec.toNat) (x.csw.map BitVec.toNat)) (fun _ => True)

end Fam

end ConLecheX86.F2.Prove.F11.Leaf
