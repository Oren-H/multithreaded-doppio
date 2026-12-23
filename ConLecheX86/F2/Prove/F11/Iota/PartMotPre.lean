import ConLecheX86.F2.Prove.F11.Iota.RecOfMot
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.Prove.F11.G2.Tele
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.Iota.RecOfBase
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PiChainRun
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamNestedOkCode
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F11 (IArgs ibC ibWC IGeom IAt TierI)
open ConLecheX86.Prove.F11 (ISig IbRoom IbRoomOK IbRoomAcc ibAllocC round8 IbList)
open_if_ns ConLecheX86.Prove.F11.Iota.RecOfC
open_if_ns ConLecheX86.F2.Prove.F11.Iota.RecOfC

namespace ConLecheX86.F2.Prove.F11.Iota.PartMotPre
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open ConLecheX86.F2.Prove.F11.Iota.RecOf
open_if_ns ConLecheX86.Prove.F11.Iota.RecOfM
open_if_ns ConLecheX86.F2.Prove.F11.Iota.RecOfM
open_if_ns ConLecheX86.F2.Prove.F11.Iota
open ConLecheX86.F2.Prove.F11.Iota.RecOfMot (MG MotPre)

variable [XHost] (T : TierI)

theorem motPre_of (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) (a : IArgs T IR) (t s : MachineData) (g : MG T)
    {rP mI : Nat} (hrP : IR.rP a.a.ci = rP) (hmI : IR.mI a.a.ci = mI)
    (hrsp : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64)
    (h14s : s.regs.r14 = t.regs.r14) (h15s : s.regs.r15 = t.regs.r15)
    (hdf : s.df = false) (hkept : Kept t s)
    (h14 : t.regs.r14.toBitVec = a.S) (h15 : t.regs.r15.toBitVec = a.B)
    (hargs : ∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (iotaRecOfC T L nd).args a s0 ∧
      (iotaRecOfC T L nd).acc a s0)
    (hal16 : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hrbx : s.regs.rbx.toBitVec = a.rt)
    (hr12 : s.regs.r12.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 rP))
    (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 (mI - rP))
    (hrax : s.regs.rax.toBitVec.toNat = rP + (mI - rP) - g.kb)
    (hrP32 : rP < 2 ^ 32) (hnIdx32 : mI - rP < 2 ^ 32)
    (hrep : KRep T.V a.fe g.x g.σ) (hgeo : IGeom T a.x g.x) (henv : g.x.env = a.x.env)
    (hka : KAcc T.V a.S a.B g.x) (hext : a.σ.store.Ext g.σ.store) (hphi : g.φ ≤ a.φ)
    (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img)
    (hroom3 : IbRoomOK a.rb g.rt' a.rl)
    (hM2 : (@stripPis RState T.I rP a.a.ci.cv.type : AM RState _) a.σ = .ok (some (g.pre, g.rest), g.σ1))
    (hM3 : (@stripPis RState T.I (mI - rP + 1) g.rest : AM RState _) g.σ1 =
      .ok (some (g.doms, g.body), g.σ))
    (hgaf : (@getAppFn RState T.I coreWalkFuel g.body : AM RState Handle) g.σ = .ok (g.hd, g.σ))
    (hbv : g.σ.store.viewE? g.hd = some (.bvar g.kb))
    (hpreLen : g.pre.length = rP) (hpreLive : ∀ d ∈ g.pre, LiveE g.σ1.store d)
    (hdomsLen : g.doms.length = mI - rP + 1) (hdomsLive : ∀ d ∈ g.doms, LiveE g.σ.store d)
    (hrt2eq : g.rt2.toNat = (a.rt + 56#64).toNat + round8 (4 * g.pre.length))
    (e3 : (a.rt + 56#64).toNat = a.rt.toNat + 56)
    (hrt' : g.rt'.toNat = g.rt2.toNat + round8 (4 * g.doms.length)) :
    MotPre T L nd a t s g := by
  subst hrP
  subst hmI
  refine ⟨hrsp, h14s, h15s, hdf, hkept, h14, h15, hargs, hal16, hrbx, ?_, ?_, hrax, hrP32, hnIdx32,
    hrep, hgeo, henv, hka, hext, hphi, hext_pk, hroom3, hM2, hM3, hgaf, hbv,
    hpreLen, hpreLive, hdomsLen, hdomsLive, ?_, hrt'⟩
  ·
    rw [hr12]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · rw [hr13, BitVec.toNat_ofNat]
    omega
  · rw [hrt2eq, e3]

end ConLecheX86.F2.Prove.F11.Iota.PartMotPre
