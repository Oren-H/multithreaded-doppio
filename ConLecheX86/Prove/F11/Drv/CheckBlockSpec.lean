-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.Prove.F11.Drv.PushersSpec
import ConLecheX86.Prove.F11.Drv.CheckBlockCode
import ConLecheX86.Prove.F11.Drv.CheckBlockPassCode
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F11Drv1
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.TierKeep
import ConLecheX86.Prove.F7.EnvKView
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F11.TierPos
import ConLecheX86.Prove.F11.RoomRegain
import ConLecheX86.M4b.Install
import ConLecheX86.Prove.F11.Blk.InstallForms
import ConLecheX86.Prove.F11.FamForm
import ConLecheX86.Prove.F11.Nest.EForm

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv

/-! ## The model of `ib_check_block` -/

section Model

variable {σ : Type} [IndCtx σ]

def checkBlockQ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p₀ : BlockShape) :
    AM σ (List ProjTableH) := do
  let ctorNames := p₀.allCtors.map (·.1.name)
  if !nameNodup ctorNames || !nameNodup p₀.memberNames then
    fail (.invalid "direct rec: duplicate constructor")
  else do
    let bt ← pinBoolTrue
    let bf ← pinBoolFalse
    if p₀.memberNames.contains bt || p₀.memberNames.contains bf then
      fail (.invalid "direct rec: a family at a `Bool` constructor's name")
    else do
      let ms ← reduceMembers mode fe p₀.nP p₀.members
      flushCaches
      let isRec ← blockIsRec p₀
      let q ← checkBlockPass mode fe { p₀ with members := ms } isRec
      let Q ← unwrapOr (← blockTables p₀ p₀.projMembers)
        (.internal "direct structure: projection bodies")
      let fe₃ ← checkBlockTail mode block q Q
      bumpLGenN (if fe.ovl.length < fe₃.ovl.length then 1 else 0)
      pure Q

/-- **`checkBlockDelta` is `checkBlockQ`, then the constants.** -/
theorem checkBlockDelta_eq (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p₀ : BlockShape) :
    (checkBlockDelta mode fe block p₀ : AM σ _) =
      (do let Q ← checkBlockQ mode fe block p₀; let cs ← blockConstants p₀; pure (cs, Q)) := by
  unfold checkBlockDelta checkBlockQ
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

/-- `pinBoolTrue` / `pinBoolFalse`'s names and their H-area slots (R0 `BI_N_BOOL_TRUE` 8364, `BI_N_BOOL_FALSE` 8368). -/
def boolPins : List (ConLeche.Name × Nat) := [(ConLeche.boolTrueName, 43), (ConLeche.boolFalseName, 44)]

def BoolPinsLaw (T : TierI) : Prop :=
  ∀ fe st hs, T.V.hOK fe st hs → ∀ q ∈ boolPins, q.2 < hs.length ∧ ∀ s : RState, st.Ext s.store → s.store.WF →
    (@internName RState T.I q.1) s = .ok ((hs.getD q.2 0#32).toNat, s)

section Tier

variable [XHost]

def tierE (W : KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (KView.withEnv W) S B x)) : TierI :=
  ⟨KView.withEnv W, K, I, hI, hN⟩

def envLinkE (W : KView) : Leaf.EnvLink (KView.withEnv W) where
  img := id
  cells := fun _ _ _ => rfl
  ok := fun _ _ _ _ h => EnvOKW.rep h
  acc := fun _ _ _ h => h

end Tier

/-! ## The contracts -/

section Contracts

variable [XHost] (T : TierI)

abbrev ibCPS {α β : Type} (sig : ISig α β) (m : α → EnvV → RM β) : Contract (IArgs T α) :=
  ibWC T sig (fun _ => emp) m (fun a => RbPos T a ∧ RbSize T a)

abbrev PassView := RO → Blk → BitVec 64 → BlockPass → BitVec 64 → BitVec 64 → SepProp

abbrev PassViewB := RO → Blk → List CInfoH → BitVec 64 → BlockPass → BitVec 64 → BitVec 64 → SepProp

abbrev PassLive := Store → BlockPass → Prop

abbrev PassShape := Store → RO → Blk → BitVec 64 → BlockShape → Prop

abbrev PassShapeB := Store → RO → Blk → List CInfoH → BitVec 64 → BlockShape → Prop

abbrev TablesView := BitVec 64 → BlockShape → BitVec 64 → List ProjTableH → BitVec 64 → BitVec 64 → SepProp

/-- What `ib_flags_at` reads of a SHAPE. -/
abbrev FlagsView := RO → BitVec 64 → BlockShape → Prop

/-- What the tail's callees ask of the stream's records: `BK R b pa p block`. -/
abbrev BlockRel := RO → Blk → BitVec 64 → BlockShape → List CInfoH → Prop

/-- The ghost of `ib_check_block_pass(rdi p, esi isRec)`: the SHAPE, the verdict. -/
structure PassA extends G2.ShA where
  isRec : Bool
  /-- the stream's records the block was read from -/
  block : List CInfoH

def PassA.regs (σ : RState) (x : PassA) (t : MachineData) : Prop :=
  x.toShA.regs σ t ∧ (t.regs.rsi.toBitVec.setWidth 32).toNat = x.isRec.toNat ∧ DeclAgree x.p ∧
    (∀ ms ∈ x.p.members, ∃ v, σ.store.node? ms.cvT.name = some (.n v)) ∧
    G2.ShapeAt x.R x.b x.pa x.p (ShFlags x.p) ∧ x.b.top ≤ x.b.bw.length ∧ x.b.bb.toNat + 8 * x.b.bw.length < 2 ^ 64

def passIC (PR : PassViewB) (PL : PassLive) (PS : PassShapeB) (nd : Nat) : Contract (IArgs T PassA) :=
  ibCPS T { regs := fun σ x t => PassA.regs σ x t ∧ PS σ.store x.R x.b x.block x.pa x.p,
            res := fun q σ' _ => G2.ShapeLive σ'.store q.p ∧ PL σ'.store q,
            xcells := fun x => ROCells x.R ∗ x.b.cells, xacc := fun x => ROAcc x.R ∧ x.b.acc,
            out := fun x q s rt rt' => PR x.R x.b x.block s.regs.rax.toBitVec q rt rt',
            view := fun _ _ q => q.env1, need := 64 + nd }
    (fun x fe => @checkBlockPass RState T.I x.mode fe x.p x.isRec)

/-- The ghost of `ib_check_block_tail(rdi PASS, rsi Q)`: the chunks and BLOCK, the original SHAPE `p0` at `pa0` (the
stream's records `block` are read through it), the PASS record (at `pp`, the bytes `[r1, r2)`), the tables (at
`qa`, the bytes `[q1, q2)`). -/
structure TailA where
  mode : ConLeche.CheckMode
  block : List CInfoH
  /-- the chunks the tail reads: the caller's `R0` and the records made since (the new SHAPE, its MS array) -/
  R : RO
  R0 : RO
  b : Blk
  pa0 : BitVec 64
  p0 : BlockShape
  pp : BitVec 64
  q : BlockPass
  r1 : BitVec 64
  r2 : BitVec 64
  qa : BitVec 64
  Q : List ProjTableH
  q1 : BitVec 64
  q2 : BitVec 64
  Ex : ConLecheX86.Prove.Env.EnvImg
  St : Store

def tailIC (L : Leaf.EnvLink T.V) (PR : ConLecheX86.Prove.Env.EnvImg → Store → PassViewB) (PL : PassLive)
    (QV : TablesView) (BK : BlockRel) (nd : Nat) : Contract (IArgs T TailA) :=
  ibEC T { regs := fun σ x t => t.regs.rdi.toBitVec = x.pp ∧ t.regs.rsi.toBitVec = x.qa ∧
             (∃ R1, x.R = R1 ++ x.R0) ∧ BK x.R0 x.b x.pa0 x.p0 x.block ∧ G2.ShapeLive σ.store x.q.p ∧
             PL σ.store x.q ∧ G2.ShapeLive σ.store x.p0 ∧ (∀ t ∈ x.Q, ∀ e ∈ t.bodies.toList, LiveE σ.store e) ∧
             x.b.top ≤ x.b.bw.length ∧ x.b.bb.toNat + 8 * x.b.bw.length < 2 ^ 64,
           res := fun _ _ _ => True,
           xcells := fun x => ROCells x.R ∗ x.b.cells ∗ PR x.Ex x.St x.R x.b x.block x.pp x.q x.r1 x.r2 ∗
             QV x.pa0 x.p0 x.qa x.Q x.q1 x.q2,
           xacc := fun x => ROAcc x.R ∧ x.b.acc ∧ RdOK x.r1 (x.r2.toNat - x.r1.toNat),
           view := fun _ _ v => v, need := 48 + nd }
    (fun x fe => @checkBlockTail RState T.I x.mode x.block { x.q with env1 := fe } x.Q)
    (fun a => L.img a.x.env = a.a.Ex ∧ a.a.St.Ext a.σ.store) (fun _ _ _ _ => True)

abbrev TabA := G2.ShA

def tablesIC (QV : TablesView) (FA : FlagsView) (nd : Nat) : Contract (IArgs T TabA) :=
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
    (fun x _ => @blockTables RState T.I x.p x.p.projMembers)

def tablesKW (QV : TablesView) (FA : FlagsView) (nd : Nat) : Contract (IArgs T TabA) :=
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
    (fun x _ => @blockTables RState T.I x.p x.p.projMembers) (fun _ => True)

end Contracts

/-! ## `ib_check_block` at the concrete environment tier -/

section Block

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
  (hI : I = indCtxK K I.checkConstantVal false) (hN : ∀ S B x, SepProp.NoRO (KCells (KView.withEnv W) S B x))

/-- The ghost of `ib_check_block(rdi p0)`: the stream's records, `ib_reduce_members`' ghost (the SHAPE, its header and
MS array words). -/
structure CbA where
  mode : ConLeche.CheckMode
  block : List CInfoH
  R : RO
  b : Blk
  pa : BitVec 64
  p : BlockShape
  hdr : List (BitVec 64)
  mw : List (BitVec 64)

/-- `rdi` = the SHAPE as read: `ib_reduce_members`' facts, `ib_check_inds`' (`declared` agreeing with `cvT`, the
members' names NAME nodes), and the tail's `BK`; the block's constructor count below `2^60` (SA6: the text's
`leaq 0(,%rax,4)` must not wrap, and `ib_name_nodup` asks a list shorter than `2^60`); BLOCK's top within its words and BLOCK's words not wrapping. -/
def CbA.regs (BK : BlockRel) (FA : FlagsView) (PS : PassShapeB) (σ : RState) (x : CbA) (t : MachineData) :
    Prop :=
  t.regs.rdi.toBitVec = x.pa ∧ InRO x.R x.pa x.hdr ∧ G2.ShapeHdr x.R x.b x.p x.hdr ∧
    InRO x.R (G2.shMembers x.hdr) x.mw ∧ x.mw.length = 5 * x.p.k ∧ G2.ShapeLive σ.store x.p ∧ DeclAgree x.p ∧
    (∀ ms ∈ x.p.members, ∃ v, σ.store.node? ms.cvT.name = some (.n v)) ∧ BK x.R x.b x.pa x.p x.block ∧
    FA x.R x.pa x.p ∧ ShFlags x.p x.hdr ∧ PS σ.store x.R x.b x.block x.pa x.p ∧ x.p.allCtors.length < 2 ^ 60 ∧
    x.b.top ≤ x.b.bw.length ∧ x.b.bb.toNat + 8 * x.b.bw.length < 2 ^ 64

def cbIC (QV : TablesView) (BK : BlockRel) (FA : FlagsView) (PS : PassShapeB) (nd : Nat) : Contract (IArgs (tierE W K I hI hN) CbA) :=
  ibCPS (tierE W K I hI hN)
    { regs := CbA.regs BK FA PS, res := fun Q σ' _ => ∀ tb ∈ Q, Blk.TabLive σ'.store tb,
      xcells := fun x => ROCells x.R ∗ x.b.cells, xacc := fun x => ROAcc x.R ∧ x.b.acc,
      out := fun x Q s rt rt' => ∃∗ r1 : BitVec 64, ∃∗ r2 : BitVec 64,
        ⌜rt.toNat ≤ r1.toNat ∧ r1.toNat ≤ r2.toNat ∧ r2.toNat ≤ rt'.toNat⌝ ∗
        (RoomBytes rt (r1.toNat - rt.toNat) ∗ QV x.pa x.p s.regs.rax.toBitVec Q r1 r2 ∗
          RoomBytes r2 (rt'.toNat - r2.toNat)),
      need := 64 + nd }
    (fun x fe => @checkBlockQ RState I x.mode fe x.block x.p)

/-- **`ib_check_block_tail` at the concrete environment tier** (it reads `S_OVL_N`, `S+536`, as `ib_check_block`). -/
abbrev tailEC (PR : ConLecheX86.Prove.Env.EnvImg → Store → PassViewB) (PL : PassLive) (QV : TablesView) (BK : BlockRel)
    (nd : Nat) : Contract (IArgs (tierE W K I hI hN) TailA) :=
  tailIC (tierE W K I hI hN) (envLinkE W) PR PL QV BK nd

end Block

end ConLecheX86.Prove.F11.Drv
