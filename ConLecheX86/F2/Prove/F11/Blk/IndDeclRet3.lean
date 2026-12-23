import ConLecheX86.F2.Prove.F11.Blk.IndDeclRet224
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.IndDeclCode
import ConLecheX86.F2.Prove.F11.Blk.IndDeclForms
import ConLecheX86.F2.Prove.F11.Blk.IndDeclT4
import ConLecheX86.F2.Prove.F11.Blk.IndDeclTail
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.Blk.InstallLendF
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockC2
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockCode
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareCode
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.ParamsOkIForm
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.RoomLend
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendW
import ConLecheX86.F2.Prove.F11.TierLendXW
import ConLecheX86.F2.Prove.F11.TierLendXWP
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.LpsEq
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2
open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Blk

variable [XHost]

section Proj
variable (T : TierI) (z : IArgs T Drv.CbA) (qa : BitVec 64) (qws : List (BitVec 64))
  (Q : List ProjTableH) (x : KImg T.V) (σ : RState) (φ : Nat) (rt : BitVec 64)

@[simp] theorem instGhost_B : (instGhost T z qa qws Q x σ φ rt).B = z.B := rfl
@[simp] theorem instGhost_fe : (instGhost T z qa qws Q x σ φ rt).fe = z.fe := rfl
@[simp] theorem instGhost_lo : (instGhost T z qa qws Q x σ φ rt).lo = z.lo := rfl
@[simp] theorem instGhost_lim : (instGhost T z qa qws Q x σ φ rt).lim = z.lim := rfl
@[simp] theorem instGhost_rb : (instGhost T z qa qws Q x σ φ rt).rb = z.rb := rfl
@[simp] theorem instGhost_rl : (instGhost T z qa qws Q x σ φ rt).rl = z.rl := rfl
@[simp] theorem instGhost_x : (instGhost T z qa qws Q x σ φ rt).x = x := rfl
@[simp] theorem instGhost_sigma : (instGhost T z qa qws Q x σ φ rt).σ = σ := rfl
@[simp] theorem instGhost_phi : (instGhost T z qa qws Q x σ φ rt).φ = φ := rfl
@[simp] theorem instGhost_rt : (instGhost T z qa qws Q x σ φ rt).rt = rt := rfl

end Proj

theorem split_at_install (T : TierI) (QV : Drv.TablesView) (z : IArgs T Drv.CbA)
    (x3 : KImg T.V) (σ3 : RState) (φ3 : Nat) (rt3 qa rsp r1 r2 : BitVec 64)
    (Qs : List ProjTableH) (TQ : List (BitVec 64) → Prop) (Own Res1 Res2 F : SepProp)
    (hOwn : Own ⊢ WRCells z.a.R)
    (hqv : QV z.a.pa z.a.p qa Qs r1 r2 ⊢
      ∃∗ qws : List (BitVec 64), ⌜TQ qws⌝ ∗ (qa ↦₆₄* qws)) :
    IAt T z x3 φ3 rt3
        ((Own ∗ SepProp.emp) ∗ (Res1 ∗ (QV z.a.pa z.a.p qa Qs r1 r2 ∗ Res2))) rsp F ⊢
      ∃∗ qws : List (BitVec 64), ⌜TQ qws⌝ ∗
        IAt T (instGhost T z qa qws Qs x3 σ3 φ3 rt3)
          (instGhost T z qa qws Qs x3 σ3 φ3 rt3).x
          (instGhost T z qa qws Qs x3 σ3 φ3 rt3).φ
          (instGhost T z qa qws Qs x3 σ3 φ3 rt3).rt
          (WRCells (instGhost T z qa qws Qs x3 σ3 φ3 rt3).a.R ∗
            inWr T (instGhost T z qa qws Qs x3 σ3 φ3 rt3))
          rsp ((Res1 ∗ Res2) ∗ F) := by
  simp only [IAt, inWr, instGhost_S, instGhost_a, instGhost_B, instGhost_lo, instGhost_lim,
    instGhost_rb, instGhost_rl, instGhost_x, instGhost_phi, instGhost_rt, SepProp.sepConj_emp]
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (sepConj_mono hOwn (sepConj_mono_right (sepConj_mono_left hqv))))))) ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine sepExists_elim fun qws => ?_
  refine Entails.sepExists_right qws ?_
  xent

end ConLecheX86.F2.Prove.F11.Blk
