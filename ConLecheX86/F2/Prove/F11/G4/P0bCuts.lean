import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P0bCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P0bCuts
open_if_ns ConLecheX86.Prove.F11.G4.P0bCuts
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P0bCuts

open_if_ns ConLecheX86.Prove.F11.G4.P0b
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P0b

variable (T : TierI)

/-! ## The model's pieces (`ib_close_lams`) -/

/-- The domains of `closeLamsGo` from binder `k` on, in order: `abstractRangeFast b i k 0` for each. -/
noncomputable def domsGo (i : Nat) : Nat → List Handle → RM (List Handle)
  | _, [] => pure []
  | k, b :: bs => do
    let d ← @abstractRangeFastF2 RState T.I coreWalkFuel b i k 0
    let ds ← domsGo i (k + 1) bs
    pure (d :: ds)

/-- The lams over the body `b`, innermost (the last domain) first: `foldrM` of `internE (.lam d _)`. -/
noncomputable def lamsFold : List Handle → Handle → RM Handle
  | [], b => pure b
  | d :: ds, b => do
    let r ← lamsFold ds b
    @internEF2 RState T.I (.lam d r)

variable [XHost]

/-- `ib_close_lams`' model at the cut `dom` after `k` domains `ds`: the rest of the domains, the body, the lams. -/
noncomputable def domRest (a : IArgs T ClA) (k : Nat) (ds : List Handle) : RM Handle := do
  let ds' ← domsGo T a.a.i k (a.a.bs.drop k)
  let b ← @abstractRangeFastF2 RState T.I coreWalkFuel a.a.body a.a.i a.a.bs.length 0
  lamsFold T (ds ++ ds') b

/-- The whole model of `ib_close_lams`. -/
noncomputable abbrev clM (a : IArgs T ClA) : RM Handle := @closeLamsF2 RState T.I a.a.bs a.a.i a.a.body

/-- **Done** for `ib_close_lams`: the rest `r` from `σ` answers what the whole model answers from `a.σ`. -/
def CDone (a : IArgs T ClA) (r : RM Handle) (σ : RState) : Prop :=
  ∀ v σ', r σ = .ok (v, σ') → clM T a a.σ = .ok (v, σ')

/-! ## The cut table of `ib_close_lams` -/

/-- The ghost of a cut of `ib_close_lams`: the count `k`, the model state, the image, the fuel word, the domains
made `ds`, the words of the `d'` buffer `D` (= `a.rt`, `n` u32 cells). -/
structure CG where
  k : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  ds : List Handle
  ws : List (BitVec 32)

inductive CCut | entry | dom (g : CG T) | lams (g : CG T) (acc : Handle)

/-- The bytes of `D`: `round8 (4 n)`. -/
abbrev clR (a : IArgs T ClA) : Nat := round8 (4 * a.a.bs.length)

def CFrame (nd : Nat) (a : IArgs T ClA) (t s : MachineData) (g : CG T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧
    s.regs.rbx.toBitVec = a.a.L ∧ s.regs.rbp.toBitVec.toNat = a.a.bs.length ∧
    s.regs.r12.toBitVec.toNat = a.a.i ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (closeLamsC T nd).args a s0 ∧ (closeLamsC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat + clR T a ≤ a.rl.toNat ∧ IbRoomOK a.rb (a.rt + BitVec.ofNat 64 (clR T a)) a.rl ∧
    g.ws.length = a.a.bs.length ∧ (∀ h ∈ a.a.bs, LiveE g.σ.store h) ∧ LiveE g.σ.store a.a.body ∧
    (∀ d ∈ g.ds, LiveE g.σ.store d) ∧
    (∀ j, j < g.ds.length → j < g.ws.length ∧ (g.ws.getD j 0#32).toNat = g.ds.getD j 0)

/-- The cut `dom` (`ib_close_lams__dom`, before [17]): `r13 = k`, the first `k` domains made (`ds`, in D). -/
def DomRegs (nd : Nat) (a : IArgs T ClA) (t s : MachineData) (g : CG T) : Prop :=
  CFrame T nd a t s g ∧ s.regs.r13.toBitVec.toNat = g.k ∧ g.k ≤ a.a.bs.length ∧ g.ds.length = g.k ∧
    CDone T a (domRest T a g.k g.ds) g.σ

/-- The cut `lams` (`ib_close_lams__lams`, before [33]): all `n` domains in D, `r13 = k` lams left, `rax` the
accumulator (the closure of domains `k ..` over the body). -/
def LamsRegs (nd : Nat) (a : IArgs T ClA) (t s : MachineData) (g : CG T) (acc : Handle) : Prop :=
  CFrame T nd a t s g ∧ s.regs.r13.toBitVec.toNat = g.k ∧ g.k ≤ a.a.bs.length ∧
    g.ds.length = a.a.bs.length ∧ s.regs.rax.toBitVec.toNat = acc ∧ LiveE g.σ.store acc ∧
    CDone T a (lamsFold T (g.ds.take g.k) acc) g.σ

/-- The memory at an inner cut of `ib_close_lams`: the return address, the four saved registers, the locals
(`[rsp] t0 = a.rt`, `[rsp+8] D = a.rt`, `[rsp+16]` the body as u32, 4 bytes unused), the reduction state, the
room, D's words and its padding, the domains read-only, the stack area below, the frame. -/
def clMem (a : IArgs T ClA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : CG T) : SepProp :=
  ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 16#64) ↦₃₂ BitVec.ofNat 32 a.a.body) ∗ memRegion (s.regs.rsp.toBitVec + 20#64) 4 ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ a.rt) ∗ (s.regs.rsp.toBitVec ↦₆₄ a.rt) ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗
    IbRoom a.S a.rb (a.rt + BitVec.ofNat 64 (clR T a)) a.rl ∗
    (ConLecheX86.Prove.Store.pointsToWords32 a.rt g.ws) ∗ memRegion (a.rt + BitVec.ofNat 64 (4 * a.a.bs.length)) (clR T a - 4 * a.a.bs.length) ∗
    HsRO a.a.L a.a.bs ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

/-- **The cut table of `ib_close_lams`.** Measures: `entry` 2^64; `dom` `2 n + 2 - k`; `lams` `k`. -/
def ccuts (nd : Nat) (a : IArgs T ClA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (CCut T) where
  lab | .entry => "ib_close_lams" | .dom _ => "ib_close_lams__dom" | .lams .. => "ib_close_lams__lams"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (closeLamsC T nd).args a s ∧ (closeLamsC T nd).acc a s
    | .dom g => fun s => DomRegs T nd a t s g
    | .lams g acc => fun s => LamsRegs T nd a t s g acc
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((closeLamsC T nd).pre a t.noMem ∗ R))
    | .dom g => fun s => SepProp.Satisfies (clMem T a R ra t s g)
    | .lams g _ => fun s => SepProp.Satisfies (clMem T a R ra t s g)
  meas
    | .entry => fun _ => 2 ^ 64
    | .dom g => fun _ => 2 * a.a.bs.length + 2 - g.k
    | .lams g _ => fun _ => g.k

/-! ## The model's pieces (`ib_class_gen_rule`) -/

/-- The whole model of `ib_class_gen_rule`. -/
noncomputable abbrev grM (a : IArgs T GrA) : RM (Option Handle) :=
  @classGenRuleF2 RState T.I a.a.g a.a.q.rd.recCls a.a.cvGs a.a.rlvls a.a.c a.a.x

/-- **Done** for `ib_class_gen_rule`. -/
def GDone (a : IArgs T GrA) (r : RM (Option Handle)) (σ : RState) : Prop :=
  ∀ v σ', r σ = .ok (v, σ') → grM T a a.σ = .ok (v, σ')

/-- One prefix variable (the model's `pvars` function). -/
noncomputable def pvF (g : ClassGen) (i : Nat) : RM Handle :=
  if i < g.nP then @exprGetDF2 RState T.I g.params i else @ClassGen.slotVarF2 RState T.I g (i - g.nP)

/-- The model after `callsGo`: the slot variable applied to the fields and the calls, closed over the prefix and
the fields' binders. -/
noncomputable def grTail (a : IArgs T GrA) (s : Nat) (fvs ihs : List Handle) : RM (Option Handle) := do
  let sv ← @ClassGen.slotVarF2 RState T.I a.a.g s
  let body ← @mkAppNF2 RState T.I sv (fvs ++ ihs)
  let fbs ← fvs.mapM (@ClassGen.binder RState T.I a.a.g)
  let r ← @closeLamsF2 RState T.I (a.a.g.pre ++ fbs) 0 body
  pure (some r)

/-- The model from field `i` of `callsGo` on, the calls `done` made before. -/
noncomputable def grFromCalls (a : IArgs T GrA) (s : Nat) (fvs ws pvars : List Handle) (i : Nat) (done : List Handle) :
    RM (Option Handle) := do
  match ← @classGenRule.callsGoF2 RState T.I a.a.g a.a.q.rd.recCls a.a.cvGs a.a.rlvls a.a.x a.a.g.pre.length fvs ws
      pvars (a.a.x.nF - i) i with
  | none => pure none
  | some rest => grTail T a s fvs (done ++ rest)

/-- The model from prefix variable `i` on, the variables `pv` made before. -/
noncomputable def grFromPV (a : IArgs T GrA) (s : Nat) (fvs ws pv : List Handle) (i : Nat) : RM (Option Handle) := do
  let rest ← ((List.range a.a.g.pre.length).drop i).mapM (pvF T a.a.g)
  grFromCalls T a s fvs ws (pv ++ rest) 0 []

/-! ## The cut table of `ib_class_gen_rule` -/

/-- The ghost of a cut of `ib_class_gen_rule`: the model state, the image, the fuel word, the room's top, the 15
local words, the hit `s`, the fields `fvs` and their walked domains `ws`, the prefix variables `pv` (all of them
after `pv`), the calls made `ihs`, the loop index `i` (pv: prefix index; calls / rof: field index; cp1, cp2: `j`),
the words `w32` of the list being written (P at `pv`, H at `calls` / `rof`, A at `cp1` / `cp2`), and at `rof` the
recursive field's parts (`t`, `tele`, `xs`, `idx`, the IHP's words `iw`). -/
structure GG where
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  lw : List (BitVec 64)
  s : Nat
  fvs : List Handle
  ws : List Handle
  pv : List Handle
  ihs : List Handle
  i : Nat
  w32 : List (BitVec 32)
  t : Nat
  tele : Nat
  xs : List Handle
  idx : List Handle
  iw : List (BitVec 64)

inductive GCut | entry | hit (j : Nat) (lw : List (BitVec 64)) | pv (g : GG T) | calls (g : GG T)
  | rof (g : GG T) (r : Nat) | cp1 (g : GG T) | cp2 (g : GG T)

/-- The slots, the RD's SLOT array address and recCls (GRO's ghost). -/
abbrev gSlots (a : IArgs T GrA) : List ClassSlot := a.a.g.slots
abbrev rP (a : IArgs T GrA) : Nat := a.a.g.pre.length
abbrev nF (a : IArgs T GrA) : Nat := a.a.x.nF

/-- What holds at every inner cut of `ib_class_gen_rule`: the frame (`rsp = rsp0 - 152`, 15 local words), the four
argument registers kept (`rbx G`, `rbp x`, `r12 names`, `r13 n`), `[rsp] = rlvls` (the argument's value), the
caller's `r14 r15`, the entry facts. -/
def GFrame (nd : Nat) (a : IArgs T GrA) (t s : MachineData) (lw : List (BitVec 64)) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 152#64 ∧
    s.regs.rbx.toBitVec = a.a.G ∧ s.regs.rbp.toBitVec = a.a.xA ∧ s.regs.r12.toBitVec = a.a.namesA ∧
    s.regs.r13.toBitVec.toNat = a.a.cvGs.length ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (genRuleC T nd).args a s0 ∧ (genRuleC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    lw.length = 15 ∧ (lw.getD 0 0#64).toNat = a.a.rlvls

/-- The ghost's reduction state facts (as `StreamRecs.LoopRegs`). -/
def GState (a : IArgs T GrA) (g : GG T) : Prop :=
  KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl

/-- The hit `s` (the first slot with `hitP`), the fields and their domains made (ib_open_pis, piDoms), at `lw[1..3]`. -/
def GHit (a : IArgs T GrA) (g : GG T) : Prop :=
  g.s < (gSlots T a).length ∧ ConLecheX86.Prove.F11.G4.P0bCuts.hitP a.a.c a.a.x.cv.name ((gSlots T a).getD g.s default) = true ∧
    (∀ j, j < g.s → ConLecheX86.Prove.F11.G4.P0bCuts.hitP a.a.c a.a.x.cv.name ((gSlots T a).getD j default) = false) ∧
    g.fvs.length = nF T a ∧ g.ws.length = nF T a ∧ (∀ h ∈ g.fvs, LiveE g.σ.store h) ∧
    (∀ h ∈ g.ws, LiveE g.σ.store h) ∧ (g.lw.getD 1 0#64).toNat = g.s

def HitRegs (nd : Nat) (a : IArgs T GrA) (t s : MachineData) (j : Nat) (lw : List (BitVec 64)) : Prop :=
  GFrame T nd a t s lw ∧ s.regs.rcx.toBitVec.toNat = j ∧ j ≤ (gSlots T a).length ∧
    s.regs.r9.toBitVec = a.a.q.SA + BitVec.ofNat 64 (24 * j) ∧
    s.regs.r10.toBitVec.toNat = (gSlots T a).length ∧
    (BitVec.setWidth 32 s.regs.r11.toBitVec).toNat = a.a.x.cv.name ∧ s.regs.r8.toBitVec.toNat = a.a.c ∧
    (∀ j', j' < j → ConLecheX86.Prove.F11.G4.P0bCuts.hitP a.a.c a.a.x.cv.name ((gSlots T a).getD j' default) = false)

def PvRegs (nd : Nat) (a : IArgs T GrA) (t s : MachineData) (g : GG T) : Prop :=
  GFrame T nd a t s g.lw ∧ GState T a g ∧ GHit T a g ∧ (g.lw.getD 7 0#64).toNat = g.i ∧ g.i ≤ rP T a ∧
    g.pv.length = g.i ∧ (∀ h ∈ g.pv, LiveE g.σ.store h) ∧ g.w32.length = rP T a ∧
    P2.InRoom a.rt g.rt (g.lw.getD 4 0#64) (4 * rP T a) ∧
    (∀ j, j < g.i → (g.w32.getD j 0#32).toNat = g.pv.getD j 0) ∧
    GDone T a (grFromPV T a g.s g.fvs g.ws g.pv g.i) g.σ

def CallsRegs (nd : Nat) (a : IArgs T GrA) (t s : MachineData) (g : GG T) : Prop :=
  GFrame T nd a t s g.lw ∧ GState T a g ∧ GHit T a g ∧ (g.lw.getD 7 0#64).toNat = g.i ∧ g.i ≤ nF T a ∧
    g.pv.length = rP T a ∧ (∀ h ∈ g.pv, LiveE g.σ.store h) ∧ (g.lw.getD 6 0#64).toNat = g.ihs.length ∧
    g.ihs.length ≤ g.i ∧ (∀ h ∈ g.ihs, LiveE g.σ.store h) ∧ g.w32.length = nF T a ∧
    P2.InRoom a.rt g.rt (g.lw.getD 5 0#64) (4 * nF T a) ∧
    (∀ j, j < g.ihs.length → (g.w32.getD j 0#32).toNat = g.ihs.getD j 0) ∧
    GDone T a (grFromCalls T a g.s g.fvs g.ws g.pv g.i g.ihs) g.σ

def RofRegs (nd : Nat) (a : IArgs T GrA) (t s : MachineData) (g : GG T) (r : Nat) : Prop :=
  GFrame T nd a t s g.lw ∧ GState T a g ∧ GHit T a g ∧ (g.lw.getD 7 0#64).toNat = g.i ∧ g.i < nF T a ∧
    g.pv.length = rP T a ∧ (∀ h ∈ g.pv, LiveE g.σ.store h) ∧ (g.lw.getD 6 0#64).toNat = g.ihs.length ∧
    g.ihs.length ≤ g.i ∧ (∀ h ∈ g.ihs, LiveE g.σ.store h) ∧ g.w32.length = nF T a ∧
    P2.InRoom a.rt g.rt (g.lw.getD 5 0#64) (4 * nF T a) ∧
    (∀ j, j < g.ihs.length → (g.w32.getD j 0#32).toNat = g.ihs.getD j 0) ∧
    a.a.x.kinds.getD g.i .ordinary = .recursive g.t g.tele ∧ (g.lw.getD 13 0#64).toNat = g.t ∧
    (g.lw.getD 12 0#64).toNat = g.tele ∧ g.xs.length = g.tele ∧ (∀ h ∈ g.xs, LiveE g.σ.store h) ∧
    (∀ h ∈ g.idx, LiveE g.σ.store h) ∧ IhpOK g.xs g.idx g.iw ∧ P2.InRoom a.rt g.rt (g.lw.getD 8 0#64) 24 ∧
    s.regs.rcx.toBitVec.toNat = r ∧ s.regs.rdx.toBitVec = a.a.q.RC ∧ r ≤ a.a.cvGs.length ∧
    (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = g.t ∧
    (∀ r', r' < r → a.a.q.rd.recCls.getD r' 0 ≠ g.t) ∧
    GDone T a (do
      match classRecOf a.a.q.rd.recCls a.a.cvGs g.t with
      | none => pure none
      | some rn => do
        let f ← @exprGetDF2 RState T.I g.fvs g.i
        let fx ← @mkAppNF2 RState T.I f g.xs
        let rc ← @internEF2 RState T.I (.const rn a.a.rlvls)
        let app ← @mkAppNF2 RState T.I rc (g.pv ++ g.idx ++ [fx])
        let bs ← g.xs.mapM (@ClassGen.binder RState T.I a.a.g)
        let call ← @closeLamsF2 RState T.I bs (rP T a + nF T a) app
        grFromCalls T a g.s g.fvs g.ws g.pv (g.i + 1) (g.ihs ++ [call])) g.σ

def Cp1Regs (nd : Nat) (a : IArgs T GrA) (t s : MachineData) (g : GG T) : Prop :=
  GFrame T nd a t s g.lw ∧ GState T a g ∧ GHit T a g ∧ s.regs.rcx.toBitVec.toNat = g.i ∧ g.i ≤ rP T a ∧
    s.regs.rax.toBitVec = g.lw.getD 9 0#64 ∧ s.regs.r8.toBitVec = gPre a.a.q.gw ∧ g.w32.length = rP T a + nF T a ∧
    P2.InRoom a.rt g.rt (g.lw.getD 9 0#64) (4 * (rP T a + nF T a)) ∧
    (∀ j, j < g.i → (g.w32.getD j 0#32).toNat = a.a.g.pre.getD j 0) ∧
    (BitVec.setWidth 32 (g.lw.getD 11 0#64)).toNat = g.ihs.getD 0 0 ∧ LiveE g.σ.store (g.ihs.getD 0 0) ∧
    GDone T a (do
      let fbs ← g.fvs.mapM (@ClassGen.binder RState T.I a.a.g)
      let r ← @closeLamsF2 RState T.I (a.a.g.pre ++ fbs) 0 (g.ihs.getD 0 0)
      pure (some r)) g.σ

def Cp2Regs (nd : Nat) (a : IArgs T GrA) (t s : MachineData) (g : GG T) : Prop :=
  GFrame T nd a t s g.lw ∧ GState T a g ∧ GHit T a g ∧ s.regs.rcx.toBitVec.toNat = g.i ∧ g.i ≤ nF T a ∧
    s.regs.r8.toBitVec = g.lw.getD 9 0#64 + BitVec.ofNat 64 (4 * rP T a) ∧ s.regs.r9.toBitVec = g.lw.getD 2 0#64 ∧
    g.w32.length = rP T a + nF T a ∧ P2.InRoom a.rt g.rt (g.lw.getD 9 0#64) (4 * (rP T a + nF T a)) ∧
    (∀ j, j < rP T a → (g.w32.getD j 0#32).toNat = a.a.g.pre.getD j 0) ∧
    (∀ j, j < g.i → ∀ b, @fvarTypeD RState T.I (g.fvs.getD j 0) g.σ = .ok (b, g.σ) →
      (g.w32.getD (rP T a + j) 0#32).toNat = b) ∧
    (BitVec.setWidth 32 (g.lw.getD 11 0#64)).toNat = g.ihs.getD 0 0 ∧ LiveE g.σ.store (g.ihs.getD 0 0) ∧
    GDone T a (do
      let fbs ← g.fvs.mapM (@ClassGen.binder RState T.I a.a.g)
      let r ← @closeLamsF2 RState T.I (a.a.g.pre ++ fbs) 0 (g.ihs.getD 0 0)
      pure (some r)) g.σ

/-- The memory at an inner cut of `ib_class_gen_rule`: the frame, the reduction state, the room at `rt`, the
argument records (genRuleSig's `xcells`), the room's records in use `Rm` (the rest of `[a.rt, rt)` any), the stack
area below, the frame `R`. -/
def gMem (a : IArgs T GrA) (R : SepProp) (ra : Int64) (t s : MachineData) (lw : List (BitVec 64)) (x : KImg T.V)
    (φ : Nat) (rt : BitVec 64) (Rm : SepProp) : SepProp :=
  ConLecheX86.Prove.F11.G4.P0bCuts.gFrameMem ra t s lw ∗ KCells T.V a.S a.B x ∗ KnotWords a.S a.lim φ false ∗ IbRoom a.S a.rb rt a.rl ∗
    (genRuleSig 0).xcells a.a ∗ P2.RoomHas a.rt rt Rm ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

/-- The room's records at `pv`: fvs, ws (owned u32 lists at `lw[2]`, `lw[3]`), P's words at `lw[4]`. -/
def pvRm (g : GG T) : SepProp :=
  P1.HsOut (g.lw.getD 2 0#64) g.fvs ∗ P1.HsOut (g.lw.getD 3 0#64) g.ws ∗ (ConLecheX86.Prove.Store.pointsToWords32 (g.lw.getD 4 0#64) g.w32)

/-- The room's records at `calls`: fvs, ws, P (all `rP` variables), H's words at `lw[5]`. -/
def callsRm (g : GG T) : SepProp :=
  P1.HsOut (g.lw.getD 2 0#64) g.fvs ∗ P1.HsOut (g.lw.getD 3 0#64) g.ws ∗ P1.HsOut (g.lw.getD 4 0#64) g.pv ∗
    (ConLecheX86.Prove.Store.pointsToWords32 (g.lw.getD 5 0#64) g.w32)

/-- The room's records at `rof`: `calls`' and the IHP (its 3 words at `lw[8]`, xs, idx). -/
def rofRm (g : GG T) : SepProp :=
  callsRm T g ∗ (g.lw.getD 8 0#64 ↦₆₄* g.iw) ∗ P1.HsOut (ihpXs g.iw) g.xs ∗ P1.HsOut (ihpIdx g.iw) g.idx

/-- The room's records at `cp1` / `cp2`: fvs and A's words at `lw[9]`. -/
def cpRm (g : GG T) : SepProp :=
  P1.HsOut (g.lw.getD 2 0#64) g.fvs ∗ (ConLecheX86.Prove.Store.pointsToWords32 (g.lw.getD 9 0#64) g.w32)

/-- The level of a cut of `ib_class_gen_rule` (the measures, by phase; every edge goes down). -/
def callsMeas (a : IArgs T GrA) (i : Nat) : Nat :=
  2 ^ 34 + (nF T a - i) * (a.a.cvGs.length + 2) + a.a.cvGs.length + 1

/-- **The cut table of `ib_class_gen_rule`.** Measures: `entry` 2^102; `hit j` 2^101 + |slots| - j; `pv` 2^100 +
rP - i (above `calls`' at most `2^34 + nF (n + 2) + n + 1 < 2^98`, `nF < 2^32`, `n < 2^64`); `calls i` `2^34 + (nF - i)(n + 2) + n + 1`; `rof i r` `2^34 + (nF - i)(n + 2) + n - r`; `cp1` 2^33 + rP - j;
`cp2` nF - j. -/
def gcuts (nd : Nat) (a : IArgs T GrA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (GCut T) where
  lab
    | .entry => "ib_class_gen_rule" | .hit .. => "ib_class_gen_rule__hit" | .pv _ => "ib_class_gen_rule__pv"
    | .calls _ => "ib_class_gen_rule__calls" | .rof .. => "ib_class_gen_rule__rof"
    | .cp1 _ => "ib_class_gen_rule__cp1" | .cp2 _ => "ib_class_gen_rule__cp2"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (genRuleC T nd).args a s ∧ (genRuleC T nd).acc a s
    | .hit j lw => fun s => HitRegs T nd a t s j lw
    | .pv g => fun s => PvRegs T nd a t s g
    | .calls g => fun s => CallsRegs T nd a t s g
    | .rof g r => fun s => RofRegs T nd a t s g r
    | .cp1 g => fun s => Cp1Regs T nd a t s g
    | .cp2 g => fun s => Cp2Regs T nd a t s g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((genRuleC T nd).pre a t.noMem ∗ R))
    | .hit _ lw => fun s => SepProp.Satisfies (gMem T a R ra t s lw a.x a.φ a.rt emp)
    | .pv g => fun s => SepProp.Satisfies (gMem T a R ra t s g.lw g.x g.φ g.rt (pvRm T g))
    | .calls g => fun s => SepProp.Satisfies (gMem T a R ra t s g.lw g.x g.φ g.rt (callsRm T g))
    | .rof g _ => fun s => SepProp.Satisfies (gMem T a R ra t s g.lw g.x g.φ g.rt (rofRm T g))
    | .cp1 g => fun s => SepProp.Satisfies (gMem T a R ra t s g.lw g.x g.φ g.rt (cpRm T g))
    | .cp2 g => fun s => SepProp.Satisfies (gMem T a R ra t s g.lw g.x g.φ g.rt (cpRm T g))
  meas
    | .entry => fun _ => 2 ^ 102
    | .hit j _ => fun _ => 2 ^ 101 + (gSlots T a).length - j
    | .pv g => fun _ => 2 ^ 100 + rP T a - g.i
    | .calls g => fun _ => callsMeas T a g.i
    | .rof g r => fun _ => 2 ^ 34 + (nF T a - g.i) * (a.a.cvGs.length + 2) + a.a.cvGs.length - r
    | .cp1 g => fun _ => 2 ^ 33 + rP T a - g.i
    | .cp2 g => fun _ => nF T a - g.i

end ConLecheX86.F2.Prove.F11.G4.P0bCuts
