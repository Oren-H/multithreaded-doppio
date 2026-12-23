import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.Prove.F11.KCallO
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.Prove.F11.NestState
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.M4b.BlockTail
import ConLecheX86.M4b.BlockInstall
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
import ConLecheX86.Prove.F11.G2.Forms

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11.Leaf

namespace ConLecheX86.F2.Prove.F11.G2
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2

/-! ## The SHAPE view -/

/-! ## The callees in the F11 form `ibC` -/

section IbCallees

variable [XHost] (T : TierI)

def allocIC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G2.AlA) :=
  ibEC T { regs := fun _ x t => t.regs.rdi.toBitVec.toNat = x.n,
           res := fun _ _ _ => True, need := nd,
           out := fun x _ s rt rt' => ⌜s.regs.rax.toBitVec = rt ∧ rt'.toNat = rt.toNat + round8 x.n⌝ ∗
             memRegion rt (round8 x.n) }
    (fun _ _ => pure ()) (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

end IbCallees

section KCallees

variable [XHost] (T : TierI)

/-- **`ib_flags_at(rdi p, rsi i)`**: pure; the answer
`((p.flagsAt i).hasEta, p.boundedProp)`: `eax` bit 12 (`CIF_ETA`) and `edx` bit 1 (only the bits the callers here
read). `x.i < 2 ^ 32`: the text starts with `movl %esi, %esi`. -/
def flagsAtG (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.G2.FlA) :=
  rmC T.V { regs := fun _ x t => t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec.toNat = x.i ∧ FA x.R x.pa x.p ∧
              x.i < 2 ^ 32,
            res := fun v _ s => (s.regs.rax.toBitVec.getLsbD 12 = v.1 ∧ s.regs.rdx.toBitVec.getLsbD 1 = v.2),
            xcells := fun x => ROCells x.R, xacc := fun x => ROAcc x.R, need := nd }
    (fun x _ _ => pure ((x.p.flagsAt x.i).hasEta, x.p.boundedProp)) fuelTop

/-- **`ib_former_shape(rdi ty) → rax s | 0, edx z`**: M4b's `formerZ cv`; `edx = 0` iff the
answer is never zero (only that bit is read here). -/
def formerShapeG (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.G2.FzA) :=
  rmC T.V { regs := fun σ x t => (t.regs.rdi.toBitVec.setWidth 32).toNat = x.cv.type ∧ LiveE σ.store x.cv.type,
            res := fun v _ s => (s.regs.rdx.toBitVec.setWidth 32 = 0#32 ↔ v.isNever = true), need := nd }
    (fun x _ _ => @formerZ RState T.I x.cv) fuelTop

/-- **`ib_mentions_any(rdi p, rsi n, rdx e) → eax`**: M4b's `mentionsAnyConst names e`. -/
def mentionsAnyG (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.G2.MaA) :=
  rmC T.V { regs := fun σ x t => t.regs.rdi.toBitVec = x.p ∧ t.regs.rsi.toBitVec.toNat = x.names.length ∧
              t.regs.rdx.toBitVec.toNat = x.e ∧ LiveE σ.store x.e ∧ x.names.length < 2 ^ 32 ∧
              ∀ h ∈ x.names, h < 2 ^ 32,
            res := resB, xcells := fun x => IbList x.p (u32s x.names),
            xacc := fun x => RdOK x.p (4 * x.names.length), need := nd }
    (fun x _ _ => @mentionsAnyConst RState T.I x.names x.e) fuelTop

/-- **`spine_fill(rdi e, rsi buf, rdx k)`**: the `k` arguments of `e`'s spine written as u32 at
`buf`; `k` = their count (the caller's `spine_len`); the store unchanged. The buffer is consumed (contents any) and
handed back filled. The buffer does not wrap past `2 ^ 64`. -/
def spineFillG (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.G2.SfA) :=
  rmCO T.V { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.e ∧ t.regs.rsi.toBitVec = x.buf ∧
               t.regs.rdx.toBitVec.toNat = x.args.length ∧ LiveE σ.store x.e ∧
               @getAppArgs RState T.I coreWalkFuel x.e σ = .ok (x.args, σ) ∧ x.buf.toNat + 4 * x.args.length ≤ 2 ^ 64,
             res := fun _ _ _ => True, need := nd,
             inc := fun x => memRegion x.buf (4 * x.args.length),
             incAcc := fun x => WrOK x.buf (4 * x.args.length),
             outc := fun x _ _ => IbList x.buf (u32s x.args) }
    (fun _ _ _ => pure ()) fuelTop

end KCallees

section XC

variable (T : TierI) [XHost]

/-- **`ibC` with a fact on the new image** `xpost a v s x'` (the ghost, the answer, the return state, the image). -/
def ibXC {α β : Type} (sig : ISig α β) (m : α → EnvV → RM β)
    (xpost : IArgs T α → β → MachineData → KImg T.V → Prop) : Contract (IArgs T α) :=
  { ibC T sig m with
    post := fun a t s => ∃∗ v : β, ∃∗ σ' : RState, ∃∗ x' : KImg T.V, ∃∗ φ' : Nat, ∃∗ rt' : BitVec 64,
      ⌜(m a.a a.fe a.σ = .ok (v, σ') ∧ sig.res v σ' s ∧ KRep T.V (sig.view a.a a.fe v) x' σ' ∧ IGeom T a.x x' ∧
        KAcc T.V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img ∧ a.rt.toNat ≤ rt'.toNat ∧
        IbRoomOK a.rb rt' a.rl) ∧ xpost a v s x'⌝ ∗
      (KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗ sig.xcells a.a ∗
        sig.out a.a v s a.rt rt' ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) }

end XC

section Own

variable [XHost] (T : TierI)

def teleC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G2.TeleA) :=
  ibXC T (ConLecheX86.Prove.F11.G2.teleSig nd) (fun x fe => @checkBlockTeleF2 RState T.I x.mode fe x.p.nP (x.p.members.getD x.i default))
    (fun a _ _ _ => 3 * (a.a.p.nP + (a.a.p.members.getD a.a.i default).nIdx) < 2 ^ 32)

def agreeC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G2.AgreeA) :=
  ibC T (ConLecheX86.Prove.F11.G2.agreeSig nd) (fun x fe => @checkBlockAgreeF2 RState T.I x.mode fe x.p.nP (x.p.members.getD 0 default).cvT
    (x.ss.getD 0 0) (((x.p.members.drop 1).map (·.cvT)).zip (x.ss.drop 1)))

def capsC (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G2.CapsA) :=
  ibWC T (ConLecheX86.Prove.F11.G2.capsSig FA nd) (fun x => memRegion x.D 8 ∗ memRegion (x.D + 24#64) 40)
    (fun x _ => @blockCapsAt RState T.I x.p x.i x.isRec)

def isRecC : Contract (IArgs T ConLecheX86.Prove.F11.G2.ShA) :=
  ibC T ConLecheX86.Prove.F11.G2.isRecSig (fun x _ => @blockIsRec RState T.I x.p)

def sumC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G2.SumA) :=
  ibXC T (ConLecheX86.Prove.F11.G2.sumSig nd) (fun x fe =>
    let ms := x.p.members.getD x.i default
    let c := ms.ctors.getD x.j default
    @checkSumCtorMkF2 RState T.I x.mode fe fe ms.cvT.name x.p.lps x.p.nP ms.nIdx x.p.resSort x.isProp x.p.large
      c.1 c.2 ms.cvT)
    (fun a _ _ x' =>
      3 * (a.a.p.nP + ((a.a.p.members.getD a.a.i default).ctors.getD a.a.j default).2) < 2 ^ 32 ∧
        x'.env = a.x.env)

def ctorsC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G2.CtorsA) :=
  ibXC T (ConLecheX86.Prove.F11.G2.ctorsSig nd) (fun x fe =>
    @checkBlockCtorsF2 RState T.I x.mode fe fe { x.p with isProp := x.isProp } x.p.members)
    (fun a _ _ x' => (∀ m ∈ a.a.p.members, ∀ c ∈ m.ctors, 3 * c.2 < 2 ^ 32) ∧ x'.env = a.x.env)

def idxC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G2.ShA) :=
  ibC T (ConLecheX86.Prove.F11.G2.idxSig nd) (fun x fe => @checkBlockIdxSortsF2 RState T.I x.mode fe x.p x.p.members)

def boundC (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G2.ShA) :=
  ibC T (ConLecheX86.Prove.F11.G2.boundSig FA nd) (fun x fe => @checkBlockBoundF2 RState T.I x.mode fe x.p)

def consC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G2.ShA) :=
  ibC T (ConLecheX86.Prove.F11.G2.consSig nd) (fun x _ => @bumpLGenN RState T.I (x.p.ctorGroups.foldl (fun n cg => n + cg.2.length) 0))

/-! ## `ib_abs_ctor_sorts` -/

def allLPRG (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.G2.LpsRE) :=
  rmC T.V { regs := fun σ x t => t.regs.rdi.toBitVec = x.L ∧ t.regs.rsi.toBitVec.toNat = x.e ∧ LiveE σ.store x.e ∧
              (σ.store.decNs x.lps).isSome,
            res := resB, xcells := fun x => LpsRO x.L x.lps, need := nd }
    (fun x _ _ => @allLevelParamsDefined RState T.I x.lps x.e) fuelTop

def absC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G2.AbsA) :=
  ibC T (ConLecheX86.Prove.F11.G2.absSig nd) (fun x fe => @checkAbsCtorSortsAllF2 RState T.I x.mode fe x.ctx x.isProp x.css x.oss)

end Own

end ConLecheX86.F2.Prove.F11.G2
