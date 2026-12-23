import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.Prove.F11.NestState
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.M4b.Positivity
import ConLecheX86.M4b.Shim
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.NestN.Forms

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.NestN
open_if_ns ConLecheX86.Prove.F11.NestN
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestN

open ConLecheX86.Prove.F11.Nest (NctxFix NsCells NsAcc nsOut nsOutR KeyRO KeyPRO ProgRO OutsCells nkCode)

/-! ## The callees in the knot form -/

/-- Its registers; the term live, the names and the level list decode. -/
def ILPA.regs (σ : RState) (x : ConLecheX86.Prove.F11.NestN.ILPA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.L + 4#64 ∧ x.b.LpsL x.L x.ks ∧
    t.regs.rsi.toBitVec = t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * x.us) + 16#64 ∧
    (∃ usL, σ.store.viewLs? x.us = some usL ∧ t.regs.rdx.toBitVec.toNat = min x.ks.length usL.length) ∧
    t.regs.rcx.toBitVec.toNat = x.e ∧ LiveE σ.store x.e ∧ ∀ k ∈ x.ks, (σ.store.decodeN k).isSome

/-- A number answer in `rax`. -/
def resN (v : Nat) (_ : RState) (s : MachineData) : Prop := s.regs.rax.toBitVec.toNat = v

section Callees

variable [XHost] (T : TierI)

def instLPK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.NestN.ILPA) :=
  rmC T.V { regs := ILPA.regs, res := resH, xcells := fun x => x.b.cells,
            xacc := fun x => x.b.acc ∧ x.b.top ≤ x.b.bw.length ∧ x.b.bb.toNat + 8 * x.b.bw.length < 2 ^ 64,
            need := nd }
    (fun x _ _ => @instLPFastF2 RState T.I coreWalkFuel x.ks x.us x.e) fuelTop

/-- **`ib_walk_fuel(rdi e)`**: M4b's `whnfWalkFuel e` at `T.I`. -/
def walkFuelK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.NestN.WFA) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.NestN.WFA.regs, res := resN, need := nd } (fun x _ _ => @whnfWalkFuel RState T.I x.e) fuelTop

/-- **`ib_nest_occ`**, the names READ-ONLY: M4b's `nestOcc names lo hi e` at `T.I`, `eax`
0/1. -/
def nestOccKR (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.NestN.NOA) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.NestN.NOA.regs, res := resB, xcells := fun x => HsRO x.nA x.hs, need := nd }
    (fun x _ _ => @nestOcc RState T.I x.hs x.lo x.hi x.e) fuelTop

end Callees

/-! ## `ib_pi_doms_occ` (the helper in ib_nest_uniform.s) -/

section Own

variable [XHost] (T : TierI)

/-- `ib_pi_doms_occ`: `eax` 0/1; the names handed back; the room untouched; guarded (need 0). -/
def pdSig : ISig ConLecheX86.Prove.F11.NestN.PdA Bool where
  regs := ConLecheX86.Prove.F11.NestN.PdA.regs
  res := resB
  xcells x := HsRO x.nA x.hs
  out _ _ _ rt rt' := ⌜rt' = rt⌝

/-- **The contract of `ib_pi_doms_occ`**: M4b's `piDomsOcc names lo hi m e` at `T.I`. -/
def pdC : Contract (IArgs T ConLecheX86.Prove.F11.NestN.PdA) :=
  ibC T pdSig (fun x _ => @piDomsOcc RState T.I x.hs x.lo x.hi x.m x.e)

/-! ## `ib_nest_uniform` -/

def uniSig : ISig ConLecheX86.Prove.F11.NestN.UA Unit where
  regs := ConLecheX86.Prove.F11.NestN.UA.regs
  res _ _ _ := True
  xcells x := NctxFix x.X x.ctx x.holes ∗ CsRO x.C x.css.flatten x.b.LpsL ∗ x.b.cells
  xacc x := x.b.acc ∧ x.b.top ≤ x.b.bw.length ∧ x.b.bb.toNat + 8 * x.b.bw.length < 2 ^ 64

/-- **The contract of `ib_nest_uniform`**: M4b's `nestUniform ctx css` at `T.I`; a REJECT
of the model (`.invalid` at the first failing constructor) is the text's `cl_reject`, a give-up. -/
def uniC : Contract (IArgs T ConLecheX86.Prove.F11.NestN.UA) :=
  ibC T uniSig (fun x _ => @nestUniformF2 RState T.I x.ctx x.css)

/-! ## `ib_nest_root` -/

def rootSig : ISig ConLecheX86.Prove.F11.NestN.RtA (List (List (List NestFieldKind × Handle)) × NestState) where
  regs := ConLecheX86.Prove.F11.NestN.RtA.regs
  res v σ' _ := ∀ o ∈ v.1.flatten, LiveE σ'.store o.2
  xcells x := NctxFix x.X x.ctx x.holes ∗ CsRO x.C x.css.flatten x.b.LpsL ∗ x.b.cells
  xacc x := NsAcc x.X ∧ WrOK x.O (16 * x.css.flatten.length) ∧ x.b.acc ∧ x.b.top ≤ x.b.bw.length ∧
    x.b.bb.toNat + 8 * x.b.bw.length < 2 ^ 64
  out x v _ rt rt' := NsCells x.X v.2 ∗ OutsCells x.O v.1.flatten ∗ RoomBytes rt (rt'.toNat - rt.toNat) ∗
    ⌜Nest.NsRoomOK v.2 rt'⌝

def rootC : Contract (IArgs T ConLecheX86.Prove.F11.NestN.RtA) :=
  ibKWC T rootSig (fun x => NsCells x.X x.ns ∗ memRegion x.O (16 * x.css.flatten.length))
    (fun x fe => @nestRootF2 RState T.I x.mode fe x.ctx x.holes x.css x.ns []) (ConLecheX86.F2.Prove.F11.Nest.nestW T (·.ns))

/-! ## `ib_nest_seeds` -/

/-- `ib_nest_seeds`: the NCTX and the seeds handed back, the state written. -/
def seedsSig : ISig ConLecheX86.Prove.F11.NestN.SdA NestState where
  regs := ConLecheX86.Prove.F11.NestN.SdA.regs
  res _ _ _ := True
  xcells x := NctxFix x.X x.ctx x.holes ∗ ConLecheX86.Prove.F11.NestN.SeedsRO x.Q x.seeds
  xacc x := NsAcc x.X
  out x v _ rt rt' := nsOutR x.X v rt rt' ∗ ⌜Nest.NsRoomOK v rt'⌝

/-- **The contract of `ib_nest_seeds`**: M4b's `nestSeeds mode fe ctx seeds ns` at `T.I`. -/
def seedsC : Contract (IArgs T ConLecheX86.Prove.F11.NestN.SdA) :=
  ibWC T seedsSig (fun x => NsCells x.X x.ns)
    (fun x fe => @nestSeedsF2 RState T.I x.mode fe x.ctx x.seeds x.ns) (ConLecheX86.F2.Prove.F11.Nest.nestW T (·.ns))

end Own

end ConLecheX86.F2.Prove.F11.NestN
