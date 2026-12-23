import ConLecheX86.F2.Prove.F11.InstPisWith
import X86WP.Heap.Store
import ConLecheX86.Prove.F11.CrestIpwOwn
import ConLecheX86.F2.Roots.ViewE2
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Crest
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Crest

open_if_ns ConLecheX86.Prove.F11.InstPis
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.InstPis

variable [XHost]

variable (T : TierI)

/-- **The contract of `ib_inst_pis_with` with the list owned**: M4b's `instPisWith as e` at the tier's context, the
list's cells handed over owned and back unchanged. -/
def ipwOC (nd : Nat) : Contract (IArgs T IPA) :=
  ibC T (ConLecheX86.Prove.F11.Crest.ipSigO nd) (fun x _ => @instPisWithF2 RState T.I x.as x.e)

namespace IpwO

/-! ## The cuts (C's, with the list owned) -/

structure G where
  i : Nat
  t : Handle
  σ : RState
  x : KImg T.V
  φ : Nat
  vs : List (BitVec 32)

inductive Cut (T : TierI) | entry | loop (g : G T)

def LoopRegs (nd : Nat) (a : IArgs T IPA) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rbx.toBitVec = a.a.p ∧
    s.regs.rbp.toBitVec.toNat = a.a.as.length ∧ s.regs.r12.toBitVec.toNat = g.i ∧ g.i ≤ a.a.as.length ∧
    s.regs.r13.toBitVec.toNat = g.t ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧ t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (ipwOC T nd).args a s0 ∧ (ipwOC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    g.vs = a.a.as.map (BitVec.ofNat 32) ∧ (∀ a' ∈ a.a.as, a' < 2 ^ 32) ∧ RdOK a.a.p (4 * g.vs.length) ∧
    Done T a.a.as a.a.e a.σ g.i g.t g.σ ∧ LiveE g.σ.store g.t ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img

end IpwO

end ConLecheX86.F2.Prove.F11.Crest
