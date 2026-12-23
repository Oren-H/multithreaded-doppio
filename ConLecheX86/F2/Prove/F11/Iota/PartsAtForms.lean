import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.M4b.IotaRead
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.PA
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PA

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Leaf (xa LiveL resLs u32s)
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)
open ConLecheX86.Prove.Env (EnvImg)

/-! ## Lists inside the environment's image -/

/-- The u32 cells `hs` at `A` inside the image: `A` is u32 cell `q` of ENV (below its top) or of the overlay's record
area (below its top). -/
def EnvU32At (e : EnvImg) (A : BitVec 64) (hs : List Handle) : Prop :=
  ∃ q, (A = e.eb + BitVec.ofNat 64 (4 * q) ∧ q + hs.length ≤ 2 * e.et ∧
      ∀ i (hi : i < hs.length), ConLecheX86.Prove.Env.u32At e.ews 0 (q + i) = hs[i]) ∨
    (A = e.rb + BitVec.ofNat 64 (4 * q) ∧ q + hs.length ≤ 2 * e.rt ∧
      ∀ i (hi : i < hs.length), ConLecheX86.Prove.Env.u32At e.rws 0 (q + i) = hs[i])

/-- Where a list argument lies: owned memory the caller hands over (and gets back), or the environment's image. -/
inductive ULoc where
  | own
  | env

section Callees

variable [XHost] (T : TierI) (L : EnvLink T.V)

/-! ## F11-form callees that keep the image (`ibKW`) -/

/-- `ib_alloc(rdi n)`'s argument. -/
structure AlA where
  n : Nat

/-- **`ib_alloc(rdi n)` in `ibKW`**. -/
def allocKW (nd : Nat) : Contract (IArgs T AlA) :=
  ibKW T { regs := fun _ x t => t.regs.rdi.toBitVec.toNat = x.n,
           res := fun _ _ _ => True, need := nd,
           out := fun x _ s rt rt' => ⌜s.regs.rax.toBitVec = rt ∧ rt'.toNat = rt.toNat + round8 x.n⌝ ∗
             memRegion rt (round8 x.n) }
    (fun _ _ => pure ()) (fun _ => True)

/-- `ib_strip_pis(rdi n, rsi e)`'s arguments. -/
structure SpA where
  n : Nat
  e : Handle

/-- **`ib_strip_pis(rdi n, rsi e)` in `ibKW`**: M4b's `stripPis n e`; `rax`
the body or 0; on `some (tys, b)` the domains as a W_IB list at the old top `rdx = rt` (`G0.IbOut`'s shape: the list,
then the pad to a word), the body and the domains live. -/
def stripPisKW (nd : Nat) : Contract (IArgs T SpA) :=
  ibKW T { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.n ∧ t.regs.rsi.toBitVec.toNat = x.e ∧
             LiveE σ.store x.e,
           res := fun v σ' s => s.regs.rax.toBitVec.toNat = G0.bodyOr0 v ∧
             (match v with
              | none => True
              | some (tys, b) => LiveE σ'.store b ∧ ∀ d ∈ tys, LiveE σ'.store d),
           need := nd,
           out := fun x v s rt rt' => match v with
             | none => ⌜rt' = rt⌝
             | some (tys, _) => ⌜tys.length = x.n ∧ s.regs.rdx.toBitVec = rt ∧
                 rt'.toNat = rt.toNat + round8 (4 * tys.length)⌝ ∗
                 (IbList rt (u32s tys) ∗
                   memRegion (rt + BitVec.ofNat 64 (4 * tys.length)) (round8 (4 * tys.length) - 4 * tys.length)) }
    (fun x _ => @stripPis RState T.I x.n x.e) (fun _ => True)

/-! ## Knot-form callees with the list's location -/

/-- `st_mk_llist(rdi p, rsi n)`'s arguments: the u32 levels at `p` and where they lie. -/
structure LlA where
  p : BitVec 64
  hs : List Handle
  loc : ULoc

def mkLListXK (nd : Nat) : Contract (KArgs T.V LlA) :=
  xa (rmC T.V { regs := fun σ x t => t.regs.rdi.toBitVec = x.p ∧ t.regs.rsi.toBitVec.toNat = x.hs.length ∧
                  (∀ h ∈ x.hs, (σ.store.decodeL h).isSome),
                res := resLs,
                xcells := fun x => match x.loc with
                  | .own => IbList x.p (u32s x.hs)
                  | .env => emp,
                xacc := fun x => match x.loc with
                  | .own => RdOK x.p (4 * x.hs.length)
                  | .env => True,
                need := nd }
        (fun x _ _ => @internLsNodeMkF2 RState T.I x.hs) fuelTop)
    (fun a _ => match a.a.loc with
      | .own => True
      | .env => EnvU32At (L.img a.x.env) a.a.p a.a.hs)

structure IlfA where
  e : Handle
  top : BitVec 64
  vs : List Handle
  d : Nat
  loc : ULoc

def instLiftXK (nd : Nat) : Contract (KArgs T.V IlfA) :=
  xa (rmC T.V { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.e ∧ t.regs.rsi.toBitVec = x.top ∧
                  t.regs.rdx.toBitVec.toNat = x.vs.length ∧ t.regs.rcx.toBitVec.toNat = x.d ∧ LiveE σ.store x.e ∧
                  (∀ h ∈ x.vs, LiveE σ.store h) ∧ 4 * x.vs.length ≤ x.top.toNat ∧ x.d < 2 ^ 32,
                res := resH,
                xcells := fun x => match x.loc with
                  | .own => IbList (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (u32s x.vs)
                  | .env => emp,
                xacc := fun x => match x.loc with
                  | .own => RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length)
                  | .env => True,
                need := nd }
        (fun x _ _ => @instantiateLiftFastF2 RState T.I coreWalkFuel x.e x.vs.toArray x.d) fuelTop)
    (fun a _ => match a.a.loc with
      | .own => True
      | .env => EnvU32At (L.img a.x.env) (a.a.top - BitVec.ofNat 64 (4 * a.a.vs.length)) a.a.vs)

/-! ## The contract with the liveness -/

abbrev iotaPartsAtLL (nd : Nat) : Contract (IArgs T PA) := ConLecheX86.F2.Prove.F11.Iota.iotaPartsAtL T L nd

end Callees

end ConLecheX86.F2.Prove.F11.Iota.PA
