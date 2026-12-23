import ConLecheX86.F2.FlushCone.Cap16.PromoteTopInv
import ConLecheX86.F2.FlushCone.Cap16.TopEnvFrame
import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.FlushCone.Cap16.PromoteMemoT
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.FlushCone.Cap16.PromoteTopTable

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom CRecOK crecSize kindOf)
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Prove.F7 (LimitCell)
open ConLecheX86.Prove.F5c (StackCells StackFit)

namespace ConLecheX86.F2.Prove.Cap16.Top
open_if_ns ConLecheX86.Prove.Cap16.Top
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top
open ConLecheX86.F2.Flush.Promote

open_if_ns ConLecheX86.F2.Prove.Cap16

variable [XHost]

/-! ## The labels, the stages and the measure -/

/-- The label of each cut: the entry's is the end of the prologue. -/
def Cut.lab2 : Cut → String
  | .entry => "cap_promote__gen"
  | .crec => "cap_promote__crec"
  | .value => "cap_promote__value"
  | .induct => "cap_promote__induct"
  | .ind => "cap_promote__ind"
  | .recr => "cap_promote__rec"
  | .next => "cap_promote__next"
  | .done => "cap_promote__done"

/-- The bytes of the scan that are left in the state `s`. -/
def bytesLeft {V : Tables2} (x : PromoArgs2 V) (s : MachineData) : Nat :=
  x.e.eb.toNat + 8 * x.e.et - s.regs.r12.toBitVec.toNat

/-- **The measure**: the bytes left, times four, with the cut's place inside one turn of the loop added. -/
def Cut.meas {V : Tables2} (x : PromoArgs2 V) : Cut → MachineData → Nat
  | .entry, _ => 4 * (8 * x.e.et) + 4
  | .crec, s => 4 * bytesLeft x s + 3
  | .value, s => 4 * bytesLeft x s + 2
  | .induct, s => 4 * bytesLeft x s + 2
  | .ind, s => 4 * bytesLeft x s + 2
  | .recr, s => 4 * bytesLeft x s + 2
  | .next, s => 4 * bytesLeft x s + 1
  | .done, s => 4 * bytesLeft x s

/-! ## What the entry cut carries -/

/-- The memory at the entry: the return cell, the frame the prologue pushed, the contract's cells at the entry
images with the stack area below the frame, and the caller's frame. -/
def EntMem {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ConLecheX86.Prove.Cap16.Top.Saved t ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
      LitCell t.regs.r14.toBitVec x.lr ∗ EnvCells t.regs.r14.toBitVec x.e ∗
      PromoTopCell t.regs.r14.toBitVec x.P ∗ ZoneCells t.regs.r14.toBitVec x.pl x.sb ∗
      ScanCell t.regs.r14.toBitVec x.e x.ss ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
      StackCells x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame)) ∗ R)

/-! ## What the cuts inside the function carry -/

def BodyMem {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t s : MachineData)
    (cur : (Handle → Handle) → CInfoH → CInfoH) (hsCur : CInfoH → List Handle)
    (extra : Ghost V → MachineData → Prop) : SepProp :=
  ∃∗ gh : Ghost V, ⌜Inv x gh cur hsCur ∧ ScanAt gh s ∧ extra gh s ∧ V.acc t.regs.r14.toBitVec gh.vi⌝ ∗
    ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ConLecheX86.Prove.Cap16.Top.Saved t ∗
      (Mem x gh t.regs.r15.toBitVec t.regs.r14.toBitVec
        (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame) ∗ R))

def ArmPure {V : Tables2} (x : PromoArgs2 V) (kinds : List Nat) (gh : Ghost V)
    (s : MachineData) : Prop :=
  s.regs.rbx.toBitVec = gh.e.eb + BitVec.ofNat 64 (8 * gh.i) ∧
    s.regs.rbp.toBitVec.toNat = crecSize gh.e.ews gh.i ∧
    s.regs.r13.toBitVec.toNat = kindOf gh.e.ews gh.i ∧ kindOf gh.e.ews gh.i ∈ kinds ∧
    ∃ (k : Nat) (c : CInfoH), x.fe.base.consts[k]? = some c ∧ x.e.off[k]? = some gh.i

/-! ## The table -/

/-- **The cut table of `cap_promote`**, for the call with the ghost `x`, the caller's frame `R`, the return
address `ra` and the entry state `t`. -/
def cuts {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab := Cut.lab2
  pre _ := fun s => Regs x t s
  mem
    | .entry => fun s => SepProp.Satisfies (EntMem x R ra t)
    | .crec => fun s =>
        SepProp.Satisfies (BodyMem x R ra t s (fun _ c => c) (fun _ => []) (fun _ _ => True))
    | .value => fun s =>
        SepProp.Satisfies (BodyMem x R ra t s mapCv (fun c => c.cv.hs) (ArmPure x (ConLecheX86.Prove.Cap16.Top.Cut.kinds .value)))
    | .induct => fun s =>
        SepProp.Satisfies (BodyMem x R ra t s mapCv (fun c => c.cv.hs) (ArmPure x (ConLecheX86.Prove.Cap16.Top.Cut.kinds .induct)))
    | .ind => fun s =>
        SepProp.Satisfies (BodyMem x R ra t s mapCv (fun c => c.cv.hs) (ArmPure x (ConLecheX86.Prove.Cap16.Top.Cut.kinds .ind)))
    | .recr => fun s =>
        SepProp.Satisfies (BodyMem x R ra t s mapCv (fun c => c.cv.hs) (ArmPure x (ConLecheX86.Prove.Cap16.Top.Cut.kinds .recr)))
    | .next => fun s =>
        SepProp.Satisfies (BodyMem x R ra t s CInfoH.mapH CInfoH.hs (ArmPure x (ConLecheX86.Prove.Cap16.Top.Cut.kinds .next)))
    | .done => fun s =>
        SepProp.Satisfies (BodyMem x R ra t s (fun _ c => c) (fun _ => [])
          (fun gh _ => gh.i = x.e.et))
  meas := Cut.meas x

/-! ## The unfolding lemmas, one per cut -/

/-- The region of one cut, for every call. -/
def RegionOf (V : Tables2) (c : Cut) : Prop :=
  ∀ (x : PromoArgs2 V), SrcIs V x.st → ∀ (R : SepProp) (ra : Int64) (t : MachineData),
    (cuts x R ra t).Region ((capPromoteC2 V).Outcome 0 x R ra t) c

/-- The entry region: the two zone words, `r12 := S_ENV_SCAN`, reaching `crec` with the invariant at the head phase
for the entry's own store and view. -/
abbrev EntryRegion (V : Tables2) : Prop := RegionOf V .entry

abbrev CrecRegion (V : Tables2) : Prop := RegionOf V .crec

abbrev ValueRegion (V : Tables2) : Prop := RegionOf V .value

abbrev InductRegion (V : Tables2) : Prop := RegionOf V .induct

abbrev IndRegion (V : Tables2) : Prop := RegionOf V .ind

abbrev RecRegion (V : Tables2) : Prop := RegionOf V .recr

abbrev NextRegion (V : Tables2) : Prop := RegionOf V .next

abbrev DoneRegion (V : Tables2) : Prop := RegionOf V .done

/-- **What the function owes behind its prologue**: from the label `cap_promote__gen`, with the frame pushed and the
registers of every cut, every run reaches `capPromoteC2`'s outcome. -/
def FromGen (V : Tables2) : Prop :=
  ∀ (x : PromoArgs2 V), SrcIs V x.st → ∀ (R : SepProp) (ra : Int64) (t s : MachineData), Regs x t s →
    SepProp.Satisfies (EntMem x R ra t) s.dmem →
      Runs (Kraken.Labels.label! "cap_promote__gen") s ((capPromoteC2 V).Outcome 0 x R ra t)

/-- **The assembly.** The eight regions carry every run from the prologue's end to the contract's outcome. -/
theorem capPromote_from_regions (V : Tables2) (hentry : EntryRegion V) (hcrec : CrecRegion V)
    (hvalue : ValueRegion V) (hinduct : InductRegion V) (hind : IndRegion V) (hrec : RecRegion V)
    (hnext : NextRegion V) (hdone : DoneRegion V) : FromGen V := by
  intro x hx R ra t s hregs hmem
  refine (cuts x R ra t).runs_label (fun c => ?_) .entry rfl hregs hmem
  match c with
  | .entry => exact hentry x hx R ra t
  | .crec => exact hcrec x hx R ra t
  | .value => exact hvalue x hx R ra t
  | .induct => exact hinduct x hx R ra t
  | .ind => exact hind x hx R ra t
  | .recr => exact hrec x hx R ra t
  | .next => exact hnext x hx R ra t
  | .done => exact hdone x hx R ra t

end ConLecheX86.F2.Prove.Cap16.Top
