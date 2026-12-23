-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.Prove.F11.Drv.PushersSpec
import ConLecheX86.Prove.F11.Drv.CheckBlockCode
import ConLecheX86.Prove.F11.Drv.CheckBlockPassCode
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F11Drv1
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.Prove.F11.RoomRegain
import ConLecheX86.M4b.Install
import ConLecheX86.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv
open_if_ns ConLecheX86.Prove.F11.Drv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv

/-! ## The model of `ib_check_block` -/

section Model

variable {σ : Type} [IndCtx σ]

noncomputable def checkBlockQ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p₀ : BlockShape) :
    AM σ (List ProjTableH) := do
  let ctorNames := p₀.allCtors.map (·.1.name)
  if !nameNodup ctorNames || !nameNodup p₀.memberNames then
    fail (.invalid "direct rec: duplicate constructor")
  else do
    let bt ← pinBoolTrueF2
    let bf ← pinBoolFalseF2
    if p₀.memberNames.contains bt || p₀.memberNames.contains bf then
      fail (.invalid "direct rec: a family at a `Bool` constructor's name")
    else do
      let ms ← reduceMembersF2 mode fe p₀.nP p₀.members
      flushCaches
      let isRec ← blockIsRec p₀
      let q ← checkBlockPassOnceF2 mode fe { p₀ with members := ms } isRec
      let Q ← unwrapOr (← blockTablesF2 p₀ p₀.projMembers)
        (.internal "direct structure: projection bodies")
      let fe₃ ← checkBlockTailF2 mode block q Q
      bumpLGenN (if fe.ovl.length < fe₃.ovl.length then 1 else 0)
      pure Q

/-- **`checkBlockDelta` is `checkBlockQ`, then the constants.** -/
theorem checkBlockDelta_eq (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p₀ : BlockShape) :
    (checkBlockDeltaF2 mode fe block p₀ : AM σ _) =
      (do let Q ← checkBlockQ mode fe block p₀; let cs ← blockConstantsF2 p₀; pure (cs, Q)) := by
  unfold checkBlockDeltaF2 checkBlockQ
  dsimp only
  split
  · funext s; rfl
  · simp only [bind_assoc]
    apply congrArg; funext bt; try simp only [bind_assoc]
    apply congrArg; funext bf
    split
    · funext s; rfl
    · simp only [bind_assoc, pure_bind]

end Model

/-! ## The pins `ib_check_block` reads -/

def BoolPinsLaw (T : TierI) : Prop :=
  ∀ fe st hs, T.V.hOK fe st hs → ∀ q ∈ ConLecheX86.Prove.F11.Drv.boolPins, q.2 < hs.length ∧ ∀ s : RState, st.Ext s.store → s.store.WF →
    (@internNameF2 RState T.I q.1) s = .ok ((hs.getD q.2 0#32).toNat, s)

section Tier

variable [XHost]

def tierE (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)) : TierI :=
  ⟨ConLecheX86.F2.Prove.F7.KView.withEnv W, K, I, hI, hN⟩

def envLinkE (W : ConLecheX86.F2.Prove.F7.KView) : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Prove.F7.KView.withEnv W) where
  img := id
  cells := fun _ _ _ => rfl
  ok := fun _ _ _ _ h => ConLecheX86.F2.Prove.F7.EnvOKW.rep h
  acc := fun _ _ _ h => h

end Tier

/-! ## The contracts -/

section Contracts

variable [XHost] (T : TierI)

abbrev ibCPS {α β : Type} (sig : ISig α β) (m : α → EnvV → RM β) : Contract (IArgs T α) :=
  ibWC T sig (fun _ => emp) m (fun a => RbPos T a ∧ RbSize T a)

def passIC (PR : ConLecheX86.Prove.F11.Drv.PassViewB) (PL : ConLecheX86.Prove.F11.Drv.PassLive) (PS : ConLecheX86.Prove.F11.Drv.PassShapeB) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Drv.PassA) :=
  ibCPS T { regs := fun σ x t => ConLecheX86.Prove.F11.Drv.PassA.regs σ x t ∧ PS σ.store x.R x.b x.block x.pa x.p,
            res := fun q σ' _ => G2.ShapeLive σ'.store q.p ∧ PL σ'.store q,
            xcells := fun x => ROCells x.R ∗ x.b.cells, xacc := fun x => ROAcc x.R ∧ x.b.acc,
            out := fun x q s rt rt' => PR x.R x.b x.block s.regs.rax.toBitVec q rt rt',
            view := fun _ _ q => q.env1, need := 64 + nd }
    (fun x fe => @checkBlockPassOnceF2 RState T.I x.mode fe x.p x.isRec)

def tailIC (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (PR : ConLecheX86.Prove.Env.EnvImg → Store → ConLecheX86.Prove.F11.Drv.PassViewB) (PL : ConLecheX86.Prove.F11.Drv.PassLive)
    (QV : ConLecheX86.Prove.F11.Drv.TablesView) (BK : ConLecheX86.Prove.F11.Drv.BlockRel) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Drv.TailA) :=
  ibEC T { regs := fun σ x t => t.regs.rdi.toBitVec = x.pp ∧ t.regs.rsi.toBitVec = x.qa ∧
             (∃ R1, x.R = R1 ++ x.R0) ∧ BK x.R0 x.b x.pa0 x.p0 x.block ∧ G2.ShapeLive σ.store x.q.p ∧
             PL σ.store x.q ∧ G2.ShapeLive σ.store x.p0 ∧ (∀ t ∈ x.Q, ∀ e ∈ t.bodies.toList, LiveE σ.store e) ∧
             x.b.top ≤ x.b.bw.length ∧ x.b.bb.toNat + 8 * x.b.bw.length < 2 ^ 64,
           res := fun _ _ _ => True,
           xcells := fun x => ROCells x.R ∗ x.b.cells ∗ PR x.Ex x.St x.R x.b x.block x.pp x.q x.r1 x.r2 ∗
             QV x.pa0 x.p0 x.qa x.Q x.q1 x.q2,
           xacc := fun x => ROAcc x.R ∧ x.b.acc ∧ RdOK x.r1 (x.r2.toNat - x.r1.toNat),
           view := fun _ _ v => v, need := 48 + nd }
    (fun x fe => @checkBlockTailF2 RState T.I x.mode x.block { x.q with env1 := fe } x.Q)
    (fun a => L.img a.x.env = a.a.Ex ∧ a.a.St.Ext a.σ.store) (fun _ _ _ _ => True)

def tablesIC (QV : ConLecheX86.Prove.F11.Drv.TablesView) (FA : ConLecheX86.Prove.F11.Drv.FlagsView) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Drv.TabA) :=
  ibC T { regs := fun σ x t => G2.ShA.regs σ x t ∧ FA x.R x.pa x.p ∧ DeclAgree x.p,
          res := fun v σ' s => (v = none → s.regs.rax.toBitVec = 0#64) ∧
            ∀ ts, v = some ts → ∀ t ∈ ts, ∀ e ∈ t.bodies.toList, LiveE σ'.store e,
          xcells := fun x => ROCells x.R ∗ x.b.cells, xacc := fun x => ROAcc x.R ∧ x.b.acc,
          out := fun x v s rt rt' => match v with
            | none => memRegion rt (rt'.toNat - rt.toNat)
            | some Q => ∃∗ r1 : BitVec 64, ∃∗ r2 : BitVec 64,
                ⌜rt.toNat ≤ r1.toNat ∧ r1.toNat ≤ r2.toNat ∧ r2.toNat ≤ rt'.toNat⌝ ∗
                (memRegion rt (r1.toNat - rt.toNat) ∗ QV x.pa x.p s.regs.rax.toBitVec Q r1 r2 ∗
                  memRegion r2 (rt'.toNat - r2.toNat)),
          need := nd }
    (fun x _ => @blockTablesF2 RState T.I x.p x.p.projMembers)

def tablesKW (QV : ConLecheX86.Prove.F11.Drv.TablesView) (FA : ConLecheX86.Prove.F11.Drv.FlagsView) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Drv.TabA) :=
  ibKW T { regs := fun σ x t => G2.ShA.regs σ x t ∧ FA x.R x.pa x.p ∧ DeclAgree x.p,
           res := fun v σ' s => (v = none → s.regs.rax.toBitVec = 0#64) ∧
             ∀ ts, v = some ts → ∀ t ∈ ts, ∀ e ∈ t.bodies.toList, LiveE σ'.store e,
           xcells := fun x => ROCells x.R ∗ x.b.cells, xacc := fun x => ROAcc x.R ∧ x.b.acc,
           out := fun x v s rt rt' => match v with
             | none => memRegion rt (rt'.toNat - rt.toNat)
             | some Q => ∃∗ r1 : BitVec 64, ∃∗ r2 : BitVec 64,
                 ⌜rt.toNat ≤ r1.toNat ∧ r1.toNat ≤ r2.toNat ∧ r2.toNat ≤ rt'.toNat⌝ ∗
                 (memRegion rt (r1.toNat - rt.toNat) ∗ QV x.pa x.p s.regs.rax.toBitVec Q r1 r2 ∗
                   memRegion r2 (rt'.toNat - r2.toNat)),
           need := nd }
    (fun x _ => @blockTablesF2 RState T.I x.p x.p.projMembers) (fun _ => True)

end Contracts

/-! ## `ib_check_block` at the concrete environment tier -/

section Block

variable [XHost] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
  (hI : I = indCtxK K I.checkConstantVal false) (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))

noncomputable def cbIC (QV : ConLecheX86.Prove.F11.Drv.TablesView) (BK : ConLecheX86.Prove.F11.Drv.BlockRel) (FA : ConLecheX86.Prove.F11.Drv.FlagsView) (PS : ConLecheX86.Prove.F11.Drv.PassShapeB) (nd : Nat) : Contract (IArgs (tierE W K I hI hN) ConLecheX86.Prove.F11.Drv.CbA) :=
  ibCPS (tierE W K I hI hN)
    { regs := ConLecheX86.Prove.F11.Drv.CbA.regs BK FA PS, res := fun Q σ' _ => ∀ tb ∈ Q, Blk.TabLive σ'.store tb,
      xcells := fun x => ROCells x.R ∗ x.b.cells, xacc := fun x => ROAcc x.R ∧ x.b.acc,
      out := fun x Q s rt rt' => ∃∗ r1 : BitVec 64, ∃∗ r2 : BitVec 64,
        ⌜rt.toNat ≤ r1.toNat ∧ r1.toNat ≤ r2.toNat ∧ r2.toNat ≤ rt'.toNat⌝ ∗
        (RoomBytes rt (r1.toNat - rt.toNat) ∗ QV x.pa x.p s.regs.rax.toBitVec Q r1 r2 ∗
          RoomBytes r2 (rt'.toNat - r2.toNat)),
      need := 64 + nd }
    (fun x fe => @checkBlockQ RState I x.mode fe x.block x.p)

/-- **`ib_check_block_tail` at the concrete environment tier** (it reads `S_OVL_N`, `S+536`, as `ib_check_block`). -/
abbrev tailEC (PR : ConLecheX86.Prove.Env.EnvImg → Store → ConLecheX86.Prove.F11.Drv.PassViewB) (PL : ConLecheX86.Prove.F11.Drv.PassLive) (QV : ConLecheX86.Prove.F11.Drv.TablesView) (BK : ConLecheX86.Prove.F11.Drv.BlockRel)
    (nd : Nat) : Contract (IArgs (tierE W K I hI hN) ConLecheX86.Prove.F11.Drv.TailA) :=
  tailIC (tierE W K I hI hN) (envLinkE W) PR PL QV BK nd

end Block

end ConLecheX86.F2.Prove.F11.Drv
