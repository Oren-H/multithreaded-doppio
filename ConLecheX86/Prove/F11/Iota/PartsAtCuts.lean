import ConLecheX86.Prove.F11.Iota.PartsAtModel
import AsmRead
import ConLecheX86.Prove.F11.LeafCall
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Iota.PA

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Leaf (EnvLink LiveL LiveLs u32s)
open ConLecheX86.Prove.Env (EnvImg)

/-! ## The model's head: the levels and the parameters -/

variable (T : TierI)

/-- The levels, then the parameters (`iotaPartsAt`'s first two steps). -/
def headRun (cv : CValH) (cnP rP : Nat) (rl : RecRuleH) : RM (Handle × List Handle) := do
  let l ← @ctorLevelsAt RState T.I rl cv.levelParams
  let p ← @iotaParamsAt RState T.I rl rP cnP
  pure (l, p)

/-! ## Access facts of the room -/

/-- `xcallKWa hc with y (frame := f)`: a call to an `ibKW` callee (`wpS_callKW`, the image kept). -/
syntax "xcallKWa " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallKWa $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F11.wpS_callKW _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-! ## The cuts -/

variable [XHost] (L : EnvLink T.V)

structure G (T : TierI) where
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  w : List (BitVec 64)
  q : BitVec 64

inductive Cut (T : TierI)
  | entry
  | plp (g : G T) (us : List Handle) (A : BitVec 64)
  | lv (g : G T) (lvls : Handle)
  | nbv (g : G T) (lvls : Handle)
  | bv (g : G T) (lvls : Handle) (bvs : List Handle)
  | pcp (g : G T) (lvls : Handle) (pins : List Handle) (i : Nat) (A : BitVec 64)
  | pd (g : G T) (lvls : Handle) (params : List Handle)
  | nlp (g : G T) (lvls : Handle) (params vs : List Handle)
  | dd (g : G T) (lvls : Handle) (params pd fd args : List Handle)
  | none (g : G T)

/-- The constructor's parameters, the recursor's major index and rule prefix, the rule's fields. -/
abbrev aCnP (a : IArgs T PA) : Nat := PA.cnP a.a.cij
abbrev aMI (a : IArgs T PA) : Nat := IR.mI a.a.ci
abbrev aRP (a : IArgs T PA) : Nat := IR.rP a.a.ci
abbrev aNF (a : IArgs T PA) : Nat := a.a.rl.nfields
abbrev aLps (a : IArgs T PA) : List Handle := a.a.cij.cv.levelParams

/-- **The registers and the ghost at every cut but the entry.** -/
def Regs (nd : Nat) (a : IArgs T PA) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 104#64 ∧
    s.regs.rbx.toBitVec = a.rt ∧ s.regs.r12.toBitVec = a.a.cj ∧ s.regs.r13.toBitVec = a.a.cb ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (iotaPartsAtLL T L nd).args a s0 ∧
      (iotaPartsAtLL T L nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ g.x.env = a.x.env ∧ KAcc T.V a.S a.B g.x ∧
    a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ a.rt.toNat + 72 ≤ g.q.toNat ∧ g.q.toNat ≤ g.rt.toNat ∧
    IbRoomOK a.rb g.rt a.rl ∧ g.w.length = 9 ∧
    aCnP T a < 2 ^ 32 ∧ aMI T a < 2 ^ 32 ∧ aRP T a < 2 ^ 32 ∧ aNF T a < 2 ^ 32

/-- The frame's words (the slots `+64`, `+56` as the cut has them: `S64`, `S56`), the knot's cells, the room above
`g.rt`, the stack area below, the caller's frame. -/
def FrameB (a : IArgs T PA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) (S64 S56 : SepProp) :
    SepProp :=
  ((s.regs.rsp.toBitVec + 104#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 88#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 80#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ t.regs.r13.toBitVec) ∗ S64 ∗ S56 ∗
    ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ BitVec.ofNat 64 (aNF T a)) ∗
    ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ BitVec.ofNat 64 (aCnP T a)) ∗
    ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 (aMI T a)) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ BitVec.ofNat 64 (aRP T a)) ∗
    ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ a.a.rb) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ a.a.rla) ∗
    (s.regs.rsp.toBitVec ↦₆₄ a.rt) ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

/-- The frame with the slots `+64`, `+56` any. -/
def FrameA (a : IArgs T PA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) : SepProp :=
  FrameB T a R ra t s g (memRegion (s.regs.rsp.toBitVec + 64#64) 8) (memRegion (s.regs.rsp.toBitVec + 56#64) 8)

def RoomU (a : IArgs T PA) (g : G T) (C : SepProp) : SepProp :=
  (a.rt ↦₆₄* g.w) ∗ memRegion (a.rt + 72#64) (g.q.toNat - (a.rt + 72#64).toNat) ∗ C

/-- A u32 list at `q` in the room and the pad after it to a word. -/
def LChunk (q : BitVec 64) (hs : List Handle) : SepProp :=
  IbList q (u32s hs) ∗ memRegion (q + BitVec.ofNat 64 (4 * hs.length)) (round8 (4 * hs.length) - 4 * hs.length)

/-- A u32 list of `n` cells at `q`, its first `hs` written. -/
def LPart (q : BitVec 64) (n : Nat) (hs : List Handle) : SepProp :=
  IbList q (u32s hs) ∗ memRegion (q + BitVec.ofNat 64 (4 * hs.length)) (round8 (4 * n) - 4 * hs.length)

/-- Is the rule nested (its parameters the recorded pins)? -/
def isNested : RecRuleFireH → Bool
  | .nested _ _ => true
  | _ => false

def ParL (g : G T) (params : List Handle) : SepProp :=
  ⌜g.rt.toNat = g.q.toNat + round8 (4 * params.length)⌝ ∗ LChunk g.q params

def qPD (g : G T) (params : List Handle) : BitVec 64 := g.q + BitVec.ofNat 64 (round8 (4 * params.length))

/-- FD's address: after PD's chunk. -/
def qFD (g : G T) (params pd : List Handle) : BitVec 64 := qPD T g params + BitVec.ofNat 64 (round8 (4 * pd.length))

/-- The arguments' cells (`ib_alloc (4 |args|)`, `spine_fill`): after FD's chunk. -/
def qA (g : G T) (params pd fd : List Handle) : BitVec 64 :=
  qFD T g params pd + BitVec.ofNat 64 (round8 (4 * fd.length))

def DdL (g : G T) (params pd fd args : List Handle) : SepProp :=
  ⌜g.rt.toNat = g.q.toNat + round8 (4 * params.length) + round8 (4 * pd.length) + round8 (4 * fd.length) +
      round8 (4 * args.length)⌝ ∗
    LChunk g.q params ∗ LChunk (qPD T g params) pd ∗ LChunk (qFD T g params pd) fd ∗ LChunk (qA T g params pd fd) args

def cuts (nd : Nat) (a : IArgs T PA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_iota_parts_at"
    | .plp .. => "ib_iota_parts_at__plp"
    | .lv .. => "ib_iota_parts_at__lvdone"
    | .nbv .. => "ib_iota_parts_at__nbv"
    | .bv .. => "ib_iota_parts_at__bv"
    | .pcp .. => "ib_iota_parts_at__pcp"
    | .pd .. => "ib_iota_parts_at__parsdone"
    | .nlp .. => "ib_iota_parts_at__nlp"
    | .dd .. => "ib_iota_parts_at__dropdone"
    | .none .. => "ib_iota_parts_at__none"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (iotaPartsAtLL T L nd).args a s ∧ (iotaPartsAtLL T L nd).acc a s
    | .plp g us A => fun s => Regs T L nd a t s g ∧ a.a.rl.fire = .plain ∧
        Leaf.EnvListAt (L.img a.x.env) A (aLps T a) ∧
        s.regs.rbp.toBitVec.toNat = us.length ∧ us.length ≤ (aLps T a).length ∧ g.q = a.rt + 72#64 ∧
        g.rt.toNat = g.q.toNat + round8 (4 * (aLps T a).length) ∧
        (@paramLevels.go RState T.I (aLps T a)) a.σ =
          (@Leaf.ParamLevels.restRun RState T.I ((aLps T a).drop us.length) us) g.σ ∧
        (∀ h ∈ us, LiveL g.σ.store h)
    | .lv g lvls => fun s => Regs T L nd a t s g ∧ s.regs.rax.toBitVec.toNat = lvls ∧ g.q = g.rt ∧
        @ctorLevelsAt RState T.I a.a.rl (aLps T a) a.σ = .ok (lvls, g.σ) ∧ LiveLs g.σ.store lvls
    | .nbv g lvls => fun s => Regs T L nd a t s g ∧ isNested a.a.rl.fire = false ∧
        s.regs.rax.toBitVec.toNat = min (aCnP T a) (aRP T a) ∧ g.q = g.rt ∧
        g.w.getD 4 0#64 = BitVec.ofNat 64 lvls ∧
        @ctorLevelsAt RState T.I a.a.rl (aLps T a) a.σ = .ok (lvls, g.σ) ∧ LiveLs g.σ.store lvls
    | .bv g lvls bvs => fun s => Regs T L nd a t s g ∧ isNested a.a.rl.fire = false ∧
        s.regs.rbp.toBitVec.toNat = bvs.length ∧ bvs.length ≤ min (aCnP T a) (aRP T a) ∧
        g.rt.toNat = g.q.toNat + round8 (4 * min (aCnP T a) (aRP T a)) ∧
        g.w.getD 4 0#64 = BitVec.ofNat 64 lvls ∧ g.w.getD 5 0#64 = g.q ∧
        g.w.getD 6 0#64 = BitVec.ofNat 64 (min (aCnP T a) (aRP T a)) ∧
        (∀ v σ', @bvRest RState T.I (aRP T a) (min (aCnP T a) (aRP T a)) bvs.length bvs g.σ = .ok (v, σ') →
          headRun T a.a.cij.cv (aCnP T a) (aRP T a) a.a.rl a.σ = .ok ((lvls, v), σ')) ∧
        LiveLs g.σ.store lvls ∧ (∀ h ∈ bvs, LiveE g.σ.store h)
    | .pcp g lvls pins i A => fun s => Regs T L nd a t s g ∧ (∃ lv, a.a.rl.fire = .nested lv pins) ∧
        EnvU32At (L.img a.x.env) A pins ∧ s.regs.rbp.toBitVec.toNat = i ∧ i ≤ pins.length ∧
        pins.length < 2 ^ 32 ∧ g.rt.toNat = g.q.toNat + round8 (4 * pins.length) ∧
        g.w.getD 4 0#64 = BitVec.ofNat 64 lvls ∧ g.w.getD 5 0#64 = g.q ∧
        g.w.getD 6 0#64 = BitVec.ofNat 64 pins.length ∧
        @ctorLevelsAt RState T.I a.a.rl (aLps T a) a.σ = .ok (lvls, g.σ) ∧ LiveLs g.σ.store lvls ∧
        (∀ h ∈ pins, LiveE g.σ.store h)
    | .pd g lvls params => fun s => Regs T L nd a t s g ∧
        g.w.getD 4 0#64 = BitVec.ofNat 64 lvls ∧ g.w.getD 6 0#64 = BitVec.ofNat 64 params.length ∧
        g.w.getD 5 0#64 = g.q ∧
        headRun T a.a.cij.cv (aCnP T a) (aRP T a) a.a.rl a.σ = .ok ((lvls, params), g.σ) ∧
        LiveLs g.σ.store lvls ∧ (∀ h ∈ params, LiveE g.σ.store h)
    | .nlp g lvls params vs => fun s => Regs T L nd a t s g ∧
        g.w.getD 4 0#64 = BitVec.ofNat 64 lvls ∧ g.w.getD 6 0#64 = BitVec.ofNat 64 params.length ∧
        g.w.getD 5 0#64 = g.q ∧
        headRun T a.a.cij.cv (aCnP T a) (aRP T a) a.a.rl a.σ = .ok ((lvls, params), g.σ) ∧
        g.σ.store.viewLs? lvls = some vs ∧ (∀ h ∈ params, LiveE g.σ.store h) ∧
        s.regs.rax.toBitVec.toNat = lvls ∧ s.regs.rdx.toBitVec.toNat = min (aLps T a).length vs.length ∧
        (∃ A, Leaf.EnvListAt (L.img a.x.env) A (aLps T a) ∧ s.regs.rdi.toBitVec = A + 4#64)
    | .dd g lvls params pd fd args => fun s => Regs T L nd a t s g ∧
        g.w.getD 0 0#64 = qFD T g params pd ∧ g.w.getD 1 0#64 = BitVec.ofNat 64 (aNF T a) ∧
        g.w.getD 4 0#64 = BitVec.ofNat 64 lvls ∧ g.w.getD 5 0#64 = g.q ∧
        g.w.getD 6 0#64 = BitVec.ofNat 64 params.length ∧ g.w.getD 7 0#64 = qPD T g params ∧
        g.w.getD 8 0#64 = BitVec.ofNat 64 (aCnP T a) ∧
        pd.length = aCnP T a ∧ fd.length = aNF T a ∧ 4 * args.length < 2 ^ 64 ∧
        s.regs.rax.toBitVec.toNat = args.length - aCnP T a ∧
        (aCnP T a ≤ args.length → s.regs.rdx.toBitVec = qA T g params pd fd + BitVec.ofNat 64 (4 * aCnP T a)) ∧
        @iotaPartsAt RState T.I a.a.cij.cv (aCnP T a) (aMI T a) (aRP T a) a.a.rl a.σ =
          .ok ((if params.length = aCnP T a ∧ aRP T a ≤ aMI T a ∧ (args.drop (aCnP T a)).length = aMI T a - aRP T a
            then some (⟨fd, args.drop (aCnP T a), lvls, params⟩, pd) else none), g.σ) ∧
        lvls < 2 ^ 32 ∧ (∀ h ∈ params, h < 2 ^ 32) ∧ (∀ h ∈ pd, LiveE g.σ.store h) ∧
        (∀ h ∈ fd, LiveE g.σ.store h) ∧ (∀ h ∈ args, h < 2 ^ 32)
    | .none g => fun s => Regs T L nd a t s g ∧
        @iotaPartsAt RState T.I a.a.cij.cv (aCnP T a) (aMI T a) (aRP T a) a.a.rl a.σ = .ok (none, g.σ)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((iotaPartsAtLL T L nd).pre a t.noMem ∗ R))
    | .plp g us A => fun s => SepProp.Satisfies (RoomU T a g (LPart g.q (aLps T a).length us) ∗
        FrameB T a R ra t s g ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ A)
          ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ g.q))
    | .lv g _ | .nbv g _ => fun s => SepProp.Satisfies (RoomU T a g emp ∗ FrameA T a R ra t s g)
    | .bv g _ bvs => fun s => SepProp.Satisfies (RoomU T a g (LPart g.q (min (aCnP T a) (aRP T a)) bvs) ∗
        FrameA T a R ra t s g)
    | .pcp g _ pins i A => fun s => SepProp.Satisfies (RoomU T a g (LPart g.q pins.length (pins.take i)) ∗
        FrameB T a R ra t s g ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ A) (memRegion (s.regs.rsp.toBitVec + 56#64) 8))
    | .pd g _ params | .nlp g _ params _ => fun s => SepProp.Satisfies (RoomU T a g (ParL T g params) ∗
        FrameA T a R ra t s g)
    | .dd g _ params pd fd args => fun s => SepProp.Satisfies (RoomU T a g (DdL T g params pd fd args) ∗
        FrameA T a R ra t s g)
    | .none g => fun s => SepProp.Satisfies (memRegion a.rt (g.rt.toNat - a.rt.toNat) ∗ FrameA T a R ra t s g)
  meas
    | .entry => fun _ => 2 ^ 36
    | .plp _ us _ => fun _ => 2 ^ 35 + 6 + ((aLps T a).length - us.length)
    | .lv .. => fun _ => 2 ^ 34 + 5
    | .nbv .. => fun _ => 2 ^ 34 + 4
    | .bv _ _ bvs => fun _ => 4 + (min (aCnP T a) (aRP T a) - bvs.length)
    | .pcp _ _ pins i _ => fun _ => 4 + (pins.length - i)
    | .pd .. => fun _ => 3
    | .nlp .. => fun _ => 2
    | .dd .. => fun _ => 1
    | .none _ => fun _ => 0

end ConLecheX86.Prove.F11.Iota.PA
