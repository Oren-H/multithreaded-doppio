-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.F2.Prove.F11.G4.P5Spec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G4.Code.P5GenRecTy
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F11.G4.Code.P5RecTysOk
import ConLecheX86.Prove.F11.G4.P1Lists
import ConLecheX86.Prove.F11.G4T.MajorNfs
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P5Bridge
import ConLecheX86.F2.Prove.F11.G4.P5Grt
import ConLecheX86.F2.Prove.F11.G4.P5GrtEntry
import ConLecheX86.F2.Prove.F11.G4.P5GrtModel
import ConLecheX86.F2.Prove.F11.G4.P5GrtRuns
import ConLecheX86.F2.Prove.F11.G4.P5GrtTailWIP
import ConLecheX86.F2.Prove.F11.G4.P5Lend
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.F11.G2.AbsSorts
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV
open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Model.Ind ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part144.Rto
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144

open ConLecheX86.F2.Prove.F11.G4.P5
open ConLecheX86.Prove.F11.G4.P5 (RtoA rtoSig CvgRep RsMiRp)
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4
open ConLecheX86.F2.Prove.F11.G4.P5.CodeRto (code)
open ConLecheX86.Prove.F11.G4T.MajorNfs (wpS_sat_ex wpS_sat_pure roomOK_alloc end_any' callEntry_r14'
  callEntry_rdi' callEntry_rdi)
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdCellsRO RdFits slotArrRO)

variable (T : TierI)

/-- The three lists at a cons: one recursor's check, then the rest. -/
theorem crto_cons (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (g : ClassGen) (k : Nat)
    (rc : RecShape) (rcs : List RecShape) (cv : CValH) (cvs : List CValH) (c : Nat) (cs : List Nat) :
    @classRecTysOkF2 RState I mode fe g k (rc :: rcs) (cv :: cvs) (c :: cs) = (do
      let x ← @classRecTyOkF2 RState I mode fe g k rc cv c
      let xs ← @classRecTysOkF2 RState I mode fe g k rcs cvs cs
      pure (x :: xs)) := rfl

/-- **What the loop has done after `i` recursors**: the generated constants `vs` are the first `i` answers, and
every continuation of the model from `σi` on the rest is a run of the whole model from the entry state. -/
def Done (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (g : ClassGen) (k : Nat)
    (rcs : List RecShape) (cs : List Nat) (σ0 : RState) (i : Nat) (σi : RState) (vs : List CValH) : Prop :=
  ∀ v σ', @classRecTysOkF2 RState I mode fe g k (rcs.drop i) ((rcs.drop i).map (·.cvR)) (cs.drop i) σi =
      .ok (v, σ') →
    @classRecTysOkF2 RState I mode fe g k rcs (rcs.map (·.cvR)) cs σ0 = .ok (vs ++ v, σ')

theorem Done.zero (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (g : ClassGen) (k : Nat)
    (rcs : List RecShape) (cs : List Nat) (σ0 : RState) : Done I mode fe g k rcs cs σ0 0 σ0 [] := by
  intro v σ' h; simpa using h

/-- One more recursor checked: the machine's iteration gives `classRecTyOk … = .ok (cvG, σj)`. -/
theorem Done.step {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {g : ClassGen} {k : Nat}
    {rcs : List RecShape} {cs : List Nat} {σ0 σi σj : RState} {i : Nat} {vs : List CValH} {cvG : CValH}
    (hi : i < rcs.length) (hc : i < cs.length) (hd : Done I mode fe g k rcs cs σ0 i σi vs)
    (hstep : @classRecTyOkF2 RState I mode fe g k rcs[i] ((rcs[i]).cvR) cs[i] σi = .ok (cvG, σj)) :
    Done I mode fe g k rcs cs σ0 (i + 1) σj (vs ++ [cvG]) := by
  intro v σ' h
  have er : rcs.drop i = rcs[i] :: rcs.drop (i + 1) := List.drop_eq_getElem_cons hi
  have ec : cs.drop i = cs[i] :: cs.drop (i + 1) := List.drop_eq_getElem_cons hc
  have h2 : @classRecTysOkF2 RState I mode fe g k (rcs.drop i) ((rcs.drop i).map (·.cvR)) (cs.drop i) σi =
      .ok (cvG :: v, σ') := by
    rw [er, ec, List.map_cons, crto_cons]
    show (do let p ← @classRecTyOkF2 RState I mode fe g k rcs[i] ((rcs[i]).cvR) cs[i] σi; _) = _
    rw [hstep]
    show (do let p ← @classRecTysOkF2 RState I mode fe g k (rcs.drop (i+1)) (List.map (fun rr : RecShape => rr.cvR) (rcs.drop (i+1))) (cs.drop (i+1)) σj; _) = _
    rw [h]; rfl
  have := hd _ _ h2
  rw [this, List.append_assoc]
  rfl

/-- At the end the lists are run out and the answer is the `vs` the loop wrote. -/
theorem Done.last {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {g : ClassGen} {k : Nat}
    {rcs : List RecShape} {cs : List Nat} {σ0 σn : RState} {vs : List CValH}
    (hd : Done I mode fe g k rcs cs σ0 rcs.length σn vs) :
    @classRecTysOkF2 RState I mode fe g k rcs (rcs.map (·.cvR)) cs σ0 = .ok (vs, σn) := by
  have := hd [] σn (by rw [List.drop_length]; rfl)
  simpa using this

/-! ## The frame: nine words below the return address (four registers, five slots) -/

/-- One word off the bottom of a region. -/
theorem peel8 (b : BitVec 64) (k : Nat) (hk : k + 8 ≤ 2 ^ 64) :
    memRegion b (8 + k) = memRegion b 8 ∗ memRegion (b + BitVec.ofNat 64 8) k :=
  memRegion_split b 8 k (by lia)

/-- Nine words from `b`, one region each. -/
theorem nine_words (b : BitVec 64) :
    memRegion b 72 = memRegion b 8 ∗ (memRegion (b + 8#64) 8 ∗ (memRegion (b + 16#64) 8 ∗
      (memRegion (b + 24#64) 8 ∗ (memRegion (b + 32#64) 8 ∗ (memRegion (b + 40#64) 8 ∗
        (memRegion (b + 48#64) 8 ∗ (memRegion (b + 56#64) 8 ∗ memRegion (b + 64#64) 8)))))))  := by
  rw [show (72 : Nat) = 8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 8))))))) from rfl]
  rw [peel8 _ _ (by decide), peel8 _ _ (by decide), peel8 _ _ (by decide), peel8 _ _ (by decide),
    peel8 _ _ (by decide), peel8 _ _ (by decide), peel8 _ _ (by decide), peel8 _ _ (by decide)]
  have e1 : b + BitVec.ofNat 64 8 = b + 8#64 := rfl
  have e2 : b + 8#64 + BitVec.ofNat 64 8 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 16#64 + BitVec.ofNat 64 8 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 24#64 + BitVec.ofNat 64 8 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 32#64 + BitVec.ofNat 64 8 = b + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : b + 40#64 + BitVec.ofNat 64 8 = b + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : b + 48#64 + BitVec.ofNat 64 8 = b + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : b + 56#64 + BitVec.ofNat 64 8 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, e6, e7, e8]

theorem frame9 {lo r : BitVec 64} (h : lo.toNat + 72 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 72#64) 8 ∗ (memRegion (r - 64#64) 8 ∗
      (memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
          (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 72#64).toNat - lo.toNat)))))))))  := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 72) h]
  have eb : r - BitVec.ofNat 64 72 = r - 72#64 := rfl
  have esz : r.toNat - 72 - lo.toNat = (r - 72#64).toNat - lo.toNat := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
  rw [eb, esz, nine_words]
  have e1 : r - 72#64 + 8#64 = r - 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 72#64 + 16#64 = r - 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 72#64 + 24#64 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 72#64 + 32#64 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 72#64 + 40#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 72#64 + 48#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r - 72#64 + 56#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r - 72#64 + 64#64 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  simp only [sepConj_assoc]

section Split
variable [IndCtx RState]

/-- The rest of `classConstOk` from the closedness test on. -/
noncomputable def constOkRest (mode : ConLeche.CheckMode) (fe : EnvV) (cv : CValH) : AM RState Unit := do
  unless ← looseBVarsBoundedFast coreWalkFuel 0 cv.type do
    fail (.internal "generated recursor: loose bound variable in type of")
  if ← hasFvarFast coreWalkFuel cv.type then
    fail (.internal "generated recursor: free variable in type of")
  unless ← allLevelParamsDefined cv.levelParams cv.type do
    fail (.invalid "undeclared universe parameter in type of")
  unless ← constsResolveFFastF2 fe cv.type do
    fail (← unresolvedConstsErrorF2 "type of" cv.type)
  let stype ← inferTypeCore mode fe checkFuel 0 cv.type
  let _u ← ensureSortCore mode fe checkFuel 0 stype

noncomputable def recTyRest (mode : ConLeche.CheckMode) (fe : EnvV) (cvRi cvG : CValH) : AM RState Unit := do
  constOkRest mode fe cvG
  unless ← isDefEqCore mode fe checkFuel 0 cvRi.type cvG.type do
    fail (.invalid "generated recursor: the type of  is not the generated one (official: invalid recursor)")

end Split

/-- `classConstOk` is its first three guards and then `constOkRest`. -/
theorem constOk_split (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (cv : CValH) :
    @classConstOkF2 RState I mode fe cv = (do
      if (← fe.find? cv.name).isSome then
        fail (.invalid "duplicate declaration")
      unless ← @litShapeOkF2 RState I (.axiomInfo cv) do
        fail (.notImplemented "a declaration at a literal's name with another shape ()")
      unless nameNodup cv.levelParams do
        fail (.invalid "duplicate universe parameters in")
      @constOkRest I mode fe cv) := rfl

variable [XHost]

structure Gh where
  i : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  vs : List CValH
  cw : List (BitVec 64)

structure Gf extends Gh T where
  rc : RecShape
  gty : Handle
  gtw : BitVec 64
  hw : BitVec 64

def Gf.cvG (gf : Gf T) : CValH := ⟨gf.rc.cvR.name, gf.rc.cvR.levelParams, gf.gty⟩

inductive Cut | entry | loop (g : Gh T) | fv (g : Gf T)

/-- The CVG block: `16 * nR` bytes at the room's old top, the first `|cw|` words written. -/
def CvgCells (a : IArgs T RtoA) (cw : List (BitVec 64)) : SepProp :=
  (a.rt ↦₆₄* cw) ∗ memRegion (a.rt + BitVec.ofNat 64 (8 * cw.length))
    (16 * a.a.p.recs.length - 8 * cw.length)

/-- What the function's frame holds at the loop head: the return address, the four saved registers, the three
live slots (G, p, CVG) and the two free ones. -/
def FrameCells (a : IArgs T RtoA) (ra : Int64) (t s : MachineData) (gs : SepProp) : SepProp :=
  ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    (s.regs.rsp.toBitVec ↦₆₄ a.a.G) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ a.a.pa) ∗
    ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ a.rt) ∗ gs ∗ memRegion (s.regs.rsp.toBitVec + 32#64) 8

/-- The argument records the function reads, all read-only (G with its RD, recCls, the SHAPE, the RS array,
BLOCK). -/
def ArgCells (a : IArgs T RtoA) : SepProp := (rtoSig 0).xcells a.a

def LoopRegsM (mode : ConLeche.CheckMode) (nd : Nat) (a : IArgs T RtoA) (t s : MachineData) (i : Nat) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 ∧
    s.regs.rbx.toBitVec = shRecs a.a.hdr + BitVec.ofNat 64 (48 * i) ∧
    s.regs.rbp.toBitVec.toNat = a.a.p.recs.length - i ∧ i ≤ a.a.p.recs.length ∧
    s.regs.r12.toBitVec = a.rt + BitVec.ofNat 64 (16 * i) ∧
    s.regs.r13.toBitVec = a.a.q.RC + BitVec.ofNat 64 (4 * i) ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (rtoC T mode nd).args a s0 ∧ (rtoC T mode nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8

def LoopModel (a : IArgs T RtoA) (g : Gh T) : Prop :=
  g.cw.length = 2 * g.i ∧ CvgRep g.vs a.a.rs g.cw ∧ (∀ cv ∈ g.vs, G2.CVLiveN g.σ.store cv) ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat + 16 * a.a.p.recs.length ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl

/-- The registers and the ghost at the loop head. -/
def LoopRegs (mode : ConLeche.CheckMode) (nd : Nat) (a : IArgs T RtoA) (t s : MachineData) (g : Gh T) : Prop :=
  LoopRegsM T mode nd a t s g.i ∧ LoopModel T a g ∧
    Done T.I mode a.fe a.a.g a.a.p.k a.a.p.recs a.a.q.rd.recCls a.σ g.i g.σ g.vs

def DoneF (mode : ConLeche.CheckMode) (a : IArgs T RtoA) (g : Gf T) : Prop :=
  ∀ σj, @recTyRest T.I mode a.fe (g.rc.cvR) (Gf.cvG T g) g.σ = .ok ((), σj) →
    Done T.I mode a.fe a.a.g a.a.p.k a.a.p.recs a.a.q.rd.recCls a.σ (g.i + 1) σj
      (g.vs ++ [Gf.cvG T g])

def FvRegs (mode : ConLeche.CheckMode) (nd : Nat) (a : IArgs T RtoA) (t s : MachineData) (g : Gf T) : Prop :=
  LoopRegsM T mode nd a t s g.i ∧ LoopModel T a g.toGh ∧ DoneF T mode a g ∧
    s.regs.rax.toBitVec = g.hw ∧ hdrAt g.x.img.us g.gty = g.hw ∧
    g.gtw.toNat = g.gty ∧ g.gty < 2 ^ 32 ∧
    (∃ h : g.i < a.a.p.recs.length, a.a.p.recs[g.i] = g.rc) ∧ LiveE g.σ.store g.gty ∧
    @looseBVarsBoundedFast RState T.I coreWalkFuel 0 g.gty g.σ = .ok (true, g.σ)

/-- The memory at the loop head. -/
def LoopMem (a : IArgs T RtoA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : Gh T) : SepProp :=
  FrameCells T a ra t s (memRegion (s.regs.rsp.toBitVec + 24#64) 8) ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗
    IbRoom a.S a.rb g.rt a.rl ∗ ArgCells T a ∗ CvgCells T a g.cw ∗
    memRegion (a.rt + BitVec.ofNat 64 (16 * a.a.p.recs.length))
      (g.rt.toNat - (a.rt.toNat + 16 * a.a.p.recs.length)) ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def FvMem (a : IArgs T RtoA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : Gf T) : SepProp :=
  FrameCells T a ra t s ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ g.gtw) ∗ KCells T.V a.S a.B g.x ∗
    KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗ ArgCells T a ∗ CvgCells T a g.cw ∗
    memRegion (a.rt + BitVec.ofNat 64 (16 * a.a.p.recs.length))
      (g.rt.toNat - (a.rt.toNat + 16 * a.a.p.recs.length)) ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

/-- The cut table. -/
def cuts (mode : ConLeche.CheckMode) (nd : Nat) (a : IArgs T RtoA) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_class_rec_tys_ok"
    | .loop _ => "ib_class_rec_tys_ok__loop"
    | .fv _ => "ib_class_rec_tys_ok__fv"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (rtoC T mode nd).args a s ∧ (rtoC T mode nd).acc a s
    | .loop g => fun s => LoopRegs T mode nd a t s g
    | .fv g => fun s => FvRegs T mode nd a t s g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((rtoC T mode nd).pre a t.noMem ∗ R))
    | .loop g => fun s => SepProp.Satisfies (LoopMem T a R ra t s g)
    | .fv g => fun s => SepProp.Satisfies (FvMem T a R ra t s g)
  meas
    | .entry => fun _ => 2 * a.a.p.recs.length + 2
    | .loop g => fun _ => 2 * (a.a.p.recs.length - g.i)
    | .fv g => fun _ => 2 * (a.a.p.recs.length - g.i) - 1

/-! ## Reading one word of a read-only word list -/

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (mode : ConLeche.CheckMode) (nd : Nat)
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T RtoA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T mode nd a R ra t).Region ((rtoC T mode nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, hregs, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hdi, hsi, hhl, hK, hNR, hrsc, htgt, hmirp, hlen3, hc1, hglive, hlive⟩ := id hregs
  obtain ⟨hka, hra, ⟨hrh, hrr, hrb⟩, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (nd + 144) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h72 : a.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) h72
  refine wpS_sat_pure (by
    conv =>
      lhs
      simp only [rtoC, rtoSig]
      delta ibC MachineData.noMem
      dsimp only
      simp only [GRO, GROw, RdRO, RdCellsRO, sepConj_assoc, sepConj_pure_left_comm]
    exact entails_refl _) (fun hg => ?_)
  obtain ⟨hGOK, hGrd, hslots, hfits, hrdOK, hSArd⟩ := hg
  have hhl8 : 8 < a.a.hdr.length := by rw [hhl]; decide
  have hgw4 : 4 < a.a.q.gw.length := by rw [hGOK.len]; decide
  rw [← hsp, frame9 h72]
  rw [← hsi, ← hdi]
  rw [← hsi] at hrh
  rw [← hdi] at hGrd
  xrunH hk
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hsh : a.a.hdr.getD 1 0#64 >>> 0 = a.a.hdr.getD 1 0#64 := by simp
  have hbp : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64 >>> 0))).toNat
      = a.a.p.recs.length ∧ a.a.p.recs.length < 2 ^ 32 := by
    have h1 : (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64)).toNat = a.a.p.recs.length := hNR
    have h2 := (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64)).isLt
    refine ⟨?_, by lia⟩
    rw [hsh, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia), h1]
  obtain ⟨hbpn, hnRlt⟩ := hbp
  have hdin : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64 >>> 0)) * 16#64).toNat
      = 16 * a.a.p.recs.length := by
    rw [BitVec.toNat_mul, hbpn, BitVec.toNat_ofNat]; lia
  have hr16 : round8 (16 * a.a.p.recs.length) = 16 * a.a.p.recs.length := by unfold round8; lia
  have h16bv : BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64 >>> 0)) * 16#64
      = BitVec.ofNat 64 (16 * a.a.p.recs.length) := by
    apply BitVec.eq_of_toNat_eq; rw [hdin, BitVec.toNat_ofNat]; lia
  have hr72 : (s.regs.rsp.toBitVec - 72#64).toNat = s.regs.rsp.toBitVec.toNat - 72 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hlo' : s.regs.rsp.toBitVec - 72#64 -
      BitVec.ofNat 64 ((s.regs.rsp.toBitVec - 72#64).toNat - a.lo.toNat) = a.lo := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hr72]; lia
  xcallRe hal0 with (⟨a.rb, a.rt, a.rl⟩ : AllocArgs)
  case room => exact (s.regs.rsp.toBitVec - 72#64).toNat - a.lo.toNat
  case hroom => rw [hr72]; lia
  case hD => lia
  case hmem =>
    simp only [Reg64s.get64, ibAllocC, callEntry_r14']
    rw [hlo', h14]
    xent
  case hal => show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0; rw [hr72]; lia
  case hdf => exact hdf
  case hargs => exact hroom
  case hacc => show IbRoomAcc _ _ _; rw [callEntry_r14']; rw [h14]; exact hra
  case hstk =>
    have := (harea.below (n := 80) (by lia)).guard (slack := 0) (by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
    simp only [Reg64s.get64]
    rwa [show s.regs.rsp.toBitVec - 72#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 80 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
    · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
    · exact end_any' hm' (by xent)
  case hret =>
    intro s' hres
    obtain ⟨hrax, -⟩ := hres
    have hrax' : s'.regs.rax.toBitVec = a.rt := hrax
    refine wpS_sat_pure (by
      conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hal1 => ?_)
    simp only [Reg64s.get64, F7.callEntry_r14, callEntry_rdi, callEntry_r14', callEntry_rdi', hdin,
      hr16] at hal1 ⊢
    rw [hlo', h14]
    xrunH hk
    obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
    obtain ⟨hroom16, ht16⟩ := roomOK_alloc hroom hal1.1 (by lia)
    xcut (.loop ⟨0, a.σ, a.x, a.φ, a.rt + BitVec.ofNat 64 (16 * a.a.p.recs.length), [], []⟩)
    · unfold LoopRegs LoopRegsM LoopModel
      refine ⟨⟨?_, ?_, ?_, Nat.zero_le _, ?_, ?_, h14', h15', ?_, hkept, ?_, ?_,
        ⟨s, hsp, hargs, hacc⟩, ?_⟩,
        ⟨rfl, ⟨rfl, by simp⟩, by simp, hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka,
          ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩, Nat.le_refl _, fun _ _ _ => rfl, ?_, hroom16⟩,
        ConLecheX86.F2.Prove.F11.G4.Part144.Rto.Done.zero _ _ _ _ _ _ _ _⟩
      · rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
      · simp
      · exact hbpn
      · rw [hrax']; simp
      · simp
      · first | rfl | exact hdf | simp [hdf]
      · rw [← h14']; exact h14
      · rw [← h15']; exact h15
      · rw [← hsp]; exact hal
      · rw [ht16]; lia
    · rw [hrax', hbx, hbp, h12, h13, hsi, hdi] at hm
      simp only [LoopMem, FrameCells, ArgCells, CvgCells, rtoSig, GRO, GROw, RdRO, RdCellsRO,
        List.length_nil, Nat.sub_zero, pointsToWords64_nil, ht16, Nat.sub_self, memRegion_zero]
      rw [pure_sepConj_of_true ⟨hGOK, by rw [← hdi]; exact hGrd, hslots, hfits, hrdOK, hSArd⟩]
      xnormt
      simp only [Nat.sub_zero]
      xsep hm
    · show 2 * (a.a.p.recs.length - 0) < 2 * a.a.p.recs.length + 2
      lia

theorem rto_meets_code {k : Nat} (hk : XInfixAt code k) (mode : ConLeche.CheckMode) (nd : Nat)
    (hloop : ∀ (a : IArgs T RtoA) (R : SepProp) (ra : Int64) (t : MachineData) (g : Gh T),
      (cuts T mode nd a R ra t).Region ((rtoC T mode nd).Outcome 0 a R ra t) (.loop g))
    (hfv : ∀ (a : IArgs T RtoA) (R : SepProp) (ra : Int64) (t : MachineData) (g : Gf T),
      (cuts T mode nd a R ra t).Region ((rtoC T mode nd).Outcome 0 a R ra t) (.fv g))
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) :
    (rtoC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rec_tys_ok") := by
  intro a R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T mode nd a R ra t).runs_label
    (fun | .entry => r_entry T hk mode nd hal0 a R ra t | .loop g => hloop a R ra t g
         | .fv g => hfv a R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.G4.Part144.Rto
