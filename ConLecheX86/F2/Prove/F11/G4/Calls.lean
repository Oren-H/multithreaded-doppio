import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.F11.GenView
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.M4b.GenRec
import ConLecheX86.M4b.Positivity
import ConLecheX86.M4b.StructParts
import ConLecheX86.M4b.RecCheck
import ConLecheX86.M4b.ClassRead
import ConLecheX86.M3a.RedBase
import ConLecheX86.F2.Prove.F11.KCallees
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
import ConLecheX86.Prove.F11.G4.Calls

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4
open_if_ns ConLecheX86.Prove.F11.G4
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4

open_if_ns ConLecheX86.F2.Prove.F11

/-! ## Answers -/

/-! ## Arguments -/

section Forms

variable [XHost] (T : TierI)

/-! ## The FVMAP record, read-only -/

/-! ## Knot form: makers, walks, readers -/

def mkLZeroK (nd : Nat) : Contract (KArgs T.V Unit) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.G4.noRegs, res := ConLecheX86.Prove.F11.G4.resLv, need := nd } (fun _ _ _ => @zeroLevelF2 RState T.I) fuelTop

def mkNAnonK (nd : Nat) : Contract (KArgs T.V Unit) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.G4.noRegs, res := ConLecheX86.Prove.F11.G4.resNm, need := nd } (fun _ _ _ => @internNNodeF2 RState T.I .anonymous) fuelTop

def mkSortK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.G4.U1) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.G4.U1.regs, res := resH, need := nd } (fun x _ _ => @internSortEF2 RState T.I x.u) fuelTop

def mkPiK (nd : Nat) : Contract (KArgs T.V HH) :=
  rmC T.V { regs := HH.regs, res := resH, need := nd } (fun x _ _ => @internForallEEF2 RState T.I x.a x.b) fuelTop

def mkLListK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.G4.LlA) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.G4.LlA.regs, res := ConLecheX86.Prove.F11.G4.resLs, xcells := fun x => HsRO x.ptr x.us, need := nd }
    (fun x _ _ => @internLsNodeMkF2 RState T.I x.us) fuelTop

def mkAppNK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.G4.AnA) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.G4.AnA.regs, res := resH, xcells := fun x => HsRO (x.base + BitVec.ofNat 64 (4 * x.i)) x.cs,
            need := nd }
    (fun x _ _ => @mkAppNF2 RState T.I x.f x.cs) fuelTop

def absRangeK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.G4.ArA) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.G4.ArA.regs, res := resH, need := nd }
    (fun x _ _ => @abstractRangeFastF2 RState T.I coreWalkFuel x.e x.d x.k x.c) fuelTop

/-- `lit_shape_ok`'s answer, ANSWER-CONDITIONAL: `eax = 1` and M4b's
`litShapeOk (.axiomInfo ⟨name, lps, type⟩)` runs to `true` at the state of the call, unchanged; or `eax = 0`, and
nothing is claimed of the model. M4b's `litShapeOk` interns nodes and the code writes no store word, so on a false
answer the model's state may differ from the machine's; both callers leave through `cl_decline` on `eax = 0`. -/
def lsRes (x : ConLecheX86.Prove.F11.G4.LsA) (σ : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = 0 ∨
    (s.regs.rax.toBitVec.toNat = 1 ∧ @litShapeOkF2 RState T.I (.axiomInfo ⟨x.n, x.lps, x.ty⟩) σ = .ok (true, σ))

def litShapeK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.G4.LsA) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.G4.LsA.regs, res := lsRes T, xcells := fun x => LpsRO x.lA x.lps, need := nd }
    (fun x _ _ => pure x) fuelTop

def envFindK (nd : Nat) : Contract (KArgs T.V ConLecheX86.Prove.F11.G4.NmA) :=
  rmC T.V { regs := ConLecheX86.Prove.F11.G4.NmA.regs, res := ConLecheX86.Prove.F11.G4.resFound, need := nd }
    (fun x fe _ => @EnvV.find? RState T.I fe x.n) fuelTop

/-! ## ibC: F11 functions -/

def instPisWithIC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G4.IpA) :=
  ibC T { regs := ConLecheX86.Prove.F11.G4.IpA.regs, res := resOH, xcells := fun x => HsRO x.pA x.args, need := nd }
    (fun x _ => @instPisWithF2 RState T.I x.args x.e)

def closeTeleIC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G4.CtA) :=
  ibC T { regs := ConLecheX86.Prove.F11.G4.CtA.regs, res := resH, xcells := fun x => HsRO x.lA x.bs, need := nd }
    (fun x _ => @closeTelescopeF2 RState T.I x.bs x.i x.body)

def paramLevelsIC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G4.PlA) :=
  ibC T { regs := ConLecheX86.Prove.F11.G4.PlA.regs, res := ConLecheX86.Prove.F11.G4.resLs, xcells := fun x => LpsRO x.lA x.lps, need := nd }
    (fun x _ => @paramLevelsMkF2 RState T.I x.lps)

def stripLamsIC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G4.SlA) :=
  ibC T { regs := ConLecheX86.Prove.F11.G4.SlA.regs, res := ConLecheX86.Prove.F11.G4.resStrip, need := nd,
          out := fun x v s rt rt' => match v with
            | none => memRegion rt (rt'.toNat - rt.toNat)
            | some (ds, _) => ⌜ds.length = x.n⌝ ∗ RoomWith rt rt' s.regs.rdx.toBitVec (4 * ds.length)
                (IbList s.regs.rdx.toBitVec (ds.map (BitVec.ofNat 32))) }
    (fun x _ => @stripLams RState T.I x.n x.e)

def nameNodupIC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G4.NnA) :=
  ibC T { regs := ConLecheX86.Prove.F11.G4.NnA.regs, res := resB, xcells := fun x => HsRO x.pA x.names, need := nd }
    (fun x _ => pure (nameNodup x.names))

def mentionsAnyIC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G4.MaA) :=
  ibC T { regs := ConLecheX86.Prove.F11.G4.MaA.regs, res := resB, xcells := fun x => HsRO x.pA x.names, need := nd }
    (fun x _ => @mentionsAnyConst RState T.I x.names x.e)

def fvarRangeIC (nd : Nat) : Contract (IArgs T E1) :=
  ibC T { regs := E1.regs, res := ConLecheX86.Prove.F11.G4.resNat, need := nd } (fun x _ => @fvarB RState T.I coreWalkFuel x.e)

def replaceFVarsIC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G4.RfA) :=
  ibC T { regs := ConLecheX86.Prove.F11.G4.RfA.regs, res := resH, xcells := fun x => ConLecheX86.Prove.F11.G4.FvmRO x.mA x.mws x.f, need := nd }
    (fun x _ => @replaceFVarsF2 RState T.I x.f x.e)

/-! ## ibWC: a callee that writes its argument cells -/

def spineFillIC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G4.SfA) :=
  ibWC T { regs := ConLecheX86.Prove.F11.G4.SfA.regs, res := ConLecheX86.Prove.F11.G4.resNone, xacc := fun x => WrOK x.buf (4 * x.k), need := nd,
           out := fun x v _ rt rt' => ⌜v.length = x.k⌝ ∗
             (IbList x.buf (v.map (BitVec.ofNat 32)) ∗ memRegion rt (rt'.toNat - rt.toNat)) }
    (fun x => memRegion x.buf (4 * x.k)) (fun x _ => @getAppArgs RState T.I coreWalkFuel x.e)

end Forms

end ConLecheX86.F2.Prove.F11.G4
