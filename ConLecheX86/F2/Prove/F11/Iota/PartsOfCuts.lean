import ConLecheX86.F2.Prove.F11.Iota.PartsOfModel
import ConLecheX86.Prove.F11.Iota.PartsOfMem
import ConLecheX86.Prove.F11.Iota.PartsOfCode
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsOfForms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Iota.PartsOfCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.PartsOf
open_if_ns ConLecheX86.Prove.F11.Iota.PartsOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PartsOf

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Iota
open ConLecheX86.Prove.F11.G0 (cells32 IbOut StripOut LArgs bodyOr0)

/-! ## Names -/

section Names

variable {T : TierI}

/-- The rule's field count. -/
abbrev nFOf (a : IArgs T PO) : Nat := a.a.rl.nfields

/-- The minor's prefix index `q = minors[i]`. -/
abbrev qOf (a : IArgs T PO) : Nat := a.a.rr.minors.getD a.a.i 0

/-- The lift amount `rP - q`. -/
abbrev amtOf (a : IArgs T PO) : Nat := a.a.rP - qOf a

/-- The parts record: after the strip list. -/
abbrev P0 (a : IArgs T PO) : BitVec 64 := a.rt + BitVec.ofNat 64 (round8 (4 * nFOf a))

abbrev FD0 (a : IArgs T PO) : BitVec 64 := P0 a + 72#64

/-- The room's top after the field domains' list. -/
abbrev rtF (a : IArgs T PO) : BitVec 64 := FD0 a + BitVec.ofNat 64 (round8 (4 * nFOf a))

/-- The index list (the arguments' cells): at `rtF`. -/
abbrev rtI (a : IArgs T PO) (n : Nat) : BitVec 64 := rtF a + BitVec.ofNat 64 (round8 (4 * n))

end Names

/-! ## The frame -/

/-! ## The cut table -/

variable [XHost] (T : TierI)

inductive Cut (V : ConLecheX86.F2.Prove.F7.KView) where
  | entry
  | none
  /-- the field-domain loop's head: the strip's answer `(tys, inner)`, `j` domains lifted (`out`), the state -/
  | fd (tys : List Handle) (inner : Handle) (j : Nat) (out : List Handle) (σj : RState) (xj : KImg V) (φj : Nat)
  /-- the index loop's head: the strip's answer, the lifted domains `fds`, the telescope `tt`, the arguments
  `args`, `k` indices made (`outI`), the state -/
  | idx (tys : List Handle) (inner : Handle) (fds : List Handle) (tt : Nat × Handle) (args : List Handle) (k : Nat)
      (outI : List Handle) (σk : RState) (xk : KImg V) (φk : Nat)

/-- What holds at every cut after the entry: the frame's place, the registers the text keeps, the entry's facts
(of the region's entry state `s0`: its `rdi` and `rdx` kept in `r12` and `r13`).

`s0.regs.r14 = t.regs.r14` and `s0.regs.r15 = t.regs.r15` tie the state block `a.S`
and the arena base `a.B` of `(iotaPartsOfC T nd).args a s0` to the machine's `r14` / `r15` at the cut: without
them NO region after the entry can read or write the room's words (`944(%r14)`) or make a call (`wpS_callKW`
asks `s.regs.r14.toBitVec = y.S`). `r_entry` supplies them with the terms it already has
(`hsaved.2.2.2.2.1`, `hsaved.2.2.2.2.2`). -/
def Base (nd : Nat) (a : IArgs T PO) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  ∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ s0.regs.r14 = t.regs.r14 ∧ s0.regs.r15 = t.regs.r15 ∧
    s.regs.r12 = s0.regs.rdi ∧ s.regs.r13 = s0.regs.rdx ∧
    (iotaPartsOfC T nd).args a s0 ∧ (iotaPartsOfC T nd).acc a s0

/-- The strip succeeded: the rule exists, its minor's domain strips to `tys` and `inner`. -/
def StripOK (a : IArgs T PO) (tys : List Handle) (inner : Handle) : Prop :=
  a.a.i < a.a.rr.minors.length ∧ qOf a < a.a.rr.pre.length ∧
  @stripPis RState T.I (nFOf a) (a.a.rr.pre.getD (qOf a) 0) a.σ = .ok (some (tys, inner), a.σ) ∧
  tys.length = nFOf a ∧ LiveE a.σ.store inner ∧ (∀ d ∈ tys, LiveE a.σ.store d)

/-- The state after knot calls: the model's view, the image's geometry, the store's growth, the fuel word. -/
def Grown (a : IArgs T PO) (σj : RState) (xj : KImg T.V) (φj : Nat) : Prop :=
  KRep T.V a.fe xj σj ∧ KGeom T.V a.x xj ∧ a.σ.store.Ext σj.store ∧ φj ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σj.store a.x.img xj.img ∧ KAcc T.V a.S a.B xj

def RoomS (a : IArgs T PO) (tys : List Handle) : SepProp :=
  IbList a.rt (cells32 tys) ∗
    memRegion (a.rt + BitVec.ofNat 64 (4 * tys.length)) (round8 (4 * tys.length) - 4 * tys.length)

def RoomFd (a : IArgs T PO) (tys : List Handle) (out : List Handle) : SepProp :=
  IbRoom a.S a.rb (rtF a) a.rl ∗ (RoomS T a tys ∗
    (((P0 a) ↦₆₄ FD0 a) ∗ ((P0 a + 8#64) ↦₆₄ BitVec.ofNat 64 (nFOf a)) ∗ memRegion (P0 a + 16#64) 56) ∗
    (IbList (FD0 a) (cells32 out) ∗
      memRegion (FD0 a + BitVec.ofNat 64 (4 * out.length)) (round8 (4 * nFOf a) - 4 * out.length)))

def RoomIdx (a : IArgs T PO) (tys fds args outI : List Handle) (k : Nat) : SepProp :=
  IbRoom a.S a.rb (rtI a args.length) a.rl ∗ (RoomS T a tys ∗
    (((P0 a) ↦₆₄ FD0 a) ∗ ((P0 a + 8#64) ↦₆₄ BitVec.ofNat 64 (nFOf a)) ∗ ((P0 a + 16#64) ↦₆₄ rtF a) ∗
      ((P0 a + 24#64) ↦₆₄ BitVec.ofNat 64 (min args.length a.a.nIdx)) ∗ memRegion (P0 a + 32#64) 40) ∗
    ((IbList (FD0 a) (cells32 fds) ∗
      memRegion (FD0 a + BitVec.ofNat 64 (4 * fds.length)) (round8 (4 * fds.length) - 4 * fds.length)) ∗
    (IbList (rtF a) (cells32 outI) ∗ IbList (rtF a + BitVec.ofNat 64 (4 * k)) (cells32 (args.drop k)) ∗
      memRegion (rtF a + BitVec.ofNat 64 (4 * args.length)) (round8 (4 * args.length) - 4 * args.length))))

/-- **The run after `k` indices** (the whole model's run from the call): every run of the rest gives the call's. -/
def DoneAll (a : IArgs T PO) (fds : List Handle) (tt : Nat × Handle) (args : List Handle) (k : Nat)
    (outI : List Handle) (σk : RState) : Prop :=
  ∀ r σ', @liftIdxArgsF2 RState T.I (amtOf a) tt.1 (nFOf a) ((args.take a.a.nIdx).drop k) σk = .ok (r, σ') →
    @iotaPartsOfAtF2 RState T.I a.a.rr a.a.rP a.a.nIdx a.a.i a.a.rl a.σ =
      .ok (some ⟨fds, outI ++ r, a.a.rr.us, a.a.rr.params⟩, σ')

def cuts2 (nd : Nat) (a : IArgs T PO) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T.V) where
  lab
    | .entry => "ib_iota_parts_of"
    | .none => "ib_iota_parts_of__none"
    | .fd .. => "ib_iota_parts_of__fd"
    | .idx .. => "ib_iota_parts_of__idx"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (iotaPartsOfC T nd).args a s ∧ (iotaPartsOfC T nd).acc a s
    | .none => fun s => Base T nd a t s ∧
        @iotaPartsOfAtF2 RState T.I a.a.rr a.a.rP a.a.nIdx a.a.i a.a.rl a.σ = .ok (none, a.σ)
    | .fd tys inner j out σj xj φj => fun s => Base T nd a t s ∧ StripOK T a tys inner ∧
        s.regs.rbx.toBitVec = P0 a ∧ s.regs.rbp.toBitVec.toNat = j ∧ j ≤ nFOf a ∧ out.length = j ∧
        DoneFd T (amtOf a) tys a.σ j out σj ∧ Grown T a σj xj φj ∧ IbRoomOK a.rb (rtF a) a.rl ∧
        a.rt.toNat + (round8 (4 * nFOf a) + 72 + round8 (4 * nFOf a)) ≤ a.rl.toNat ∧
        (∀ h ∈ out, LiveE σj.store h)
    | .idx tys inner fds tt args k outI σk xk φk => fun s => Base T nd a t s ∧ StripOK T a tys inner ∧
        s.regs.rbx.toBitVec = P0 a ∧ s.regs.rbp.toBitVec.toNat = k ∧ k ≤ min args.length a.a.nIdx ∧
        outI.length = k ∧ fds.length = nFOf a ∧ DoneAll T a fds tt args k outI σk ∧
        (∀ h ∈ args, LiveE σk.store h) ∧ Grown T a σk xk φk ∧ IbRoomOK a.rb (rtI a args.length) a.rl ∧
        a.rt.toNat + (round8 (4 * nFOf a) + 72 + round8 (4 * nFOf a) + round8 (4 * args.length)) ≤ a.rl.toNat ∧
        tt.1 < 2 ^ 64 ∧
        (∀ h ∈ fds, LiveE σk.store h) ∧ (∀ h ∈ outI, LiveE σk.store h)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((iotaPartsOfC T nd).pre a t.noMem ∗ R))
    | .none => fun _ => SepProp.Satisfies (ConLecheX86.Prove.F11.Iota.PartsOf.FrameP ra t (t.regs.rsp.toBitVec - 72#64)
        ((t.regs.rsp.toBitVec - 72#64) ↦₆₄ a.rt) ((t.regs.rsp.toBitVec - 72#64 + 8#64) ↦₆₄ BitVec.ofNat 64 (nFOf a))
        (memRegion (t.regs.rsp.toBitVec - 72#64 + 16#64) 8) (memRegion (t.regs.rsp.toBitVec - 72#64 + 24#64) 8)
        (memRegion (t.regs.rsp.toBitVec - 72#64 + 32#64) 8) ∗
      ((KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
          memRegion a.lo ((t.regs.rsp.toBitVec - 72#64).toNat - a.lo.toNat)) ∗
        (IbRoom a.S a.rb a.rt a.rl ∗ ((a.a.base ↦₆₄* a.a.ws) ∗ R))))
    | .fd tys inner _ out _ xj φj => fun _ => SepProp.Satisfies (ConLecheX86.Prove.F11.Iota.PartsOf.FrameP ra t (t.regs.rsp.toBitVec - 72#64)
        ((t.regs.rsp.toBitVec - 72#64) ↦₆₄ a.rt) ((t.regs.rsp.toBitVec - 72#64 + 8#64) ↦₆₄ BitVec.ofNat 64 (nFOf a))
        ((t.regs.rsp.toBitVec - 72#64 + 16#64) ↦₆₄ BitVec.ofNat 64 (amtOf a))
        ((t.regs.rsp.toBitVec - 72#64 + 24#64) ↦₆₄ a.rt)
        ((t.regs.rsp.toBitVec - 72#64 + 32#64) ↦₆₄ BitVec.ofNat 64 inner) ∗
      ((KCells T.V a.S a.B xj ∗ KnotWords a.S a.lim φj false ∗
          memRegion a.lo ((t.regs.rsp.toBitVec - 72#64).toNat - a.lo.toNat)) ∗
        (RoomFd T a tys out ∗ ((a.a.base ↦₆₄* a.a.ws) ∗ R))))
    | .idx tys _ fds tt args k outI _ xk φk => fun _ => SepProp.Satisfies (ConLecheX86.Prove.F11.Iota.PartsOf.FrameP ra t (t.regs.rsp.toBitVec - 72#64)
        ((t.regs.rsp.toBitVec - 72#64) ↦₆₄ a.rt) ((t.regs.rsp.toBitVec - 72#64 + 8#64) ↦₆₄ BitVec.ofNat 64 (nFOf a))
        ((t.regs.rsp.toBitVec - 72#64 + 16#64) ↦₆₄ BitVec.ofNat 64 (amtOf a))
        ((t.regs.rsp.toBitVec - 72#64 + 24#64) ↦₆₄ BitVec.ofNat 64 args.length)
        ((t.regs.rsp.toBitVec - 72#64 + 32#64) ↦₆₄ BitVec.ofNat 64 tt.1) ∗
      ((KCells T.V a.S a.B xk ∗ KnotWords a.S a.lim φk false ∗
          memRegion a.lo ((t.regs.rsp.toBitVec - 72#64).toNat - a.lo.toNat)) ∗
        (RoomIdx T a tys fds args outI k ∗ ((a.a.base ↦₆₄* a.a.ws) ∗ R))))
  meas
    | .entry => fun _ => 2 ^ 64
    | .none => fun _ => 0
    | .fd _ _ j .. => fun _ => 2 ^ 32 + (nFOf a - j)
    | .idx _ _ _ _ args k .. => fun _ => min args.length a.a.nIdx - k

end ConLecheX86.F2.Prove.F11.Iota.PartsOf
