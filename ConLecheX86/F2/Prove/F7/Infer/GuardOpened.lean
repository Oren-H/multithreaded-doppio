import ConLecheX86.F2.Prove.F7.Infer.Guard
import ConLecheX86.F2.Prove.F7.Infer.Frame
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Infer.Guard
open_if_ns ConLecheX86.Prove.F7.Infer.Guard ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7 ConLecheX86.Prove

open ConLecheX86.Prove.F7.Infer

/-- The bytes `infer_guard__grows` takes below its 56 bytes of locals for `nP` parameters and the field index `i`
(the text's `rcx`: `((4 nP + 15) & -16) + 16 i + 80`). -/
def gZ (nP i : Nat) : Nat := (4 * nP + 15) / 16 * 16 + 16 * i + 80

/-- What `checkProjRowsH` does with the rows (`rowsTail`'s match). -/
def rowsK (k : KnotH) (gs : Level) (o : Option (List (Nat × H))) : RM Unit :=
  match o with
  | some rows => checkGuardRowsH k gs rows
  | none => failE (.invalid "projection from a propositional structure must be a proposition")

theorem rowsTail_eq (k : KnotH) (en : ProjEntryH) (gs : Level) (cty : H) :
    rowsTail k en gs cty = (projGuardRowsHF2 en.numParams en.idx cty >>= rowsK k gs) := rfl

section Opened

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **The ghost of the cut**: `nP` parameters opened, their free variables `acc` (innermost first), the raw residual
`r`, the guard sort's level handle `g` decoding to `gs`, the model state `σ`, the image `x` and the fuel `φ` now. -/
structure GOpen where
  nP : Nat
  acc : List H
  r : H
  g : Handle
  gs : Level
  σ : RState
  x : KImg (KView.withEnv W)
  φ : Nat

/-- The buffer's base `bp` (`rsp` and `rbp` at the cut). -/
def GOpen.bp (t : MachineData) (i : Nat) (o : GOpen W) : BitVec 64 :=
  t.regs.rsp.toBitVec - 88#64 - BitVec.ofNat 64 (gZ o.nP i)

/-- The free variables' array (`r13` at the cut). -/
def GOpen.ac (t : MachineData) (i : Nat) (o : GOpen W) : BitVec 64 :=
  o.bp W t i + BitVec.ofNat 64 (80 + 16 * i)

/-- **The registers and the facts at `infer_guard__gopened`** (`t` the entry, `y` the ghost of the call). -/
def OpenedPre (n : Nat) (y : KArgs (KView.withEnv W) GA) (t : MachineData) (o : GOpen W) (s : MachineData) :
    Prop :=
  s.regs.rsp.toBitVec = o.bp W t y.a.i ∧ s.regs.rbp.toBitVec = o.bp W t y.a.i ∧
    s.regs.r13.toBitVec = o.ac W t y.a.i ∧ s.regs.rbx.toBitVec.toNat = o.r ∧ s.regs.r12 = t.regs.r12 ∧
    s.df = false ∧ Kept t s ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    StackArea y.lo t.regs.rsp.toBitVec ∧ y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧
    y.lim.toNat ≤ (o.bp W t y.a.i).toNat ∧ y.φ ≤ n ∧ y.φ ≤ fuelTop ∧ y.a.i < 2 ^ 32 ∧
    o.nP = y.a.tb.numParams ∧ o.nP < 2 ^ 32 ∧ o.acc.length = o.nP ∧
    checkProjGuardHF2 (K y.fe n y.e) y.fe (y.a.tb.entryH y.a.i) y.a.us y.σ =
      (afterOpen o.nP y.a.i o.acc o.r >>= rowsK (K y.fe n y.e) o.gs) o.σ ∧
    LiveE o.σ.store o.r ∧ (∀ v ∈ o.acc, LiveE o.σ.store v) ∧ o.g < 2 ^ 32 ∧
    o.σ.store.decodeL o.g = some o.gs ∧ Level.zeronessOf o.gs ≠ .never ∧
    KRep (KView.withEnv W) y.fe o.x o.σ ∧ KGeom (KView.withEnv W) y.x o.x ∧ y.σ.store.Ext o.σ.store ∧
    o.φ ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store o.σ.store y.x.img o.x.img ∧ KAcc (KView.withEnv W) y.S y.B y.x

/-- **The memory at `infer_guard__gopened`**. -/
def OpenedMem (y : KArgs (KView.withEnv W) GA) (R : SepProp) (ra : Int64) (t : MachineData) (o : GOpen W) :
    SepProp :=
  Body.BFrame ra t ∗
    ((((o.bp W t y.a.i) ↦₆₄ BitVec.ofNat 64 (gZ o.nP y.a.i)) ∗ memRegion (o.bp W t y.a.i + 8#64) 8 ∗
        ((o.bp W t y.a.i + 16#64) ↦₆₄ 0#64) ∗ ((o.bp W t y.a.i + 24#64) ↦₆₄ BitVec.ofNat 64 y.a.i) ∗
        ((o.bp W t y.a.i + 32#64) ↦₆₄ BitVec.ofNat 64 o.nP) ∗
        ((o.bp W t y.a.i + 40#64) ↦₆₄ BitVec.ofNat 64 o.g) ∗
        memRegion (o.bp W t y.a.i + 48#64) (32 + 16 * y.a.i) ∗
        X86WP.Heap.pointsToWords32 (o.ac W t y.a.i) (o.acc.reverse.map (BitVec.ofNat 32)) ∗
        memRegion (o.ac W t y.a.i + BitVec.ofNat 64 (4 * o.nP)) ((4 * o.nP + 15) / 16 * 16 - 4 * o.nP)) ∗
      ((KCells (KView.withEnv W) y.S y.B o.x ∗ KnotWords y.S y.lim o.φ y.e ∗
        memRegion y.lo ((o.bp W t y.a.i).toNat - y.lo.toNat)) ∗ R))

/-- **What this half proves**: from the cut, every run reaches `infer_guard`'s outcome (`guardC2`'s: a return with
the model's answer, or a give-up). -/
def OpenedGoal (n : Nat) (y : KArgs (KView.withEnv W) GA) (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  ∀ (o : GOpen W) s, OpenedPre W K n y t o s → ∀ m, m ⊨ OpenedMem W y R ra t o →
    Runs (Kraken.Labels.label! "infer_guard__gopened") { s with dmem := m } ((guardC2 W K n).Outcome 0 y R ra t)

/-! ## The two inner cuts: `infer_guard__gslow` and `infer_guard__gcheck` -/

/-- One row's 16 bytes at `p`: `d` (u64), `dom` (u32), 4 bytes the text never writes. -/
def RowCells (p : BitVec 64) : List (Nat × H) → SepProp
  | [] => emp
  | (d, h) :: rs => (p ↦₆₄ BitVec.ofNat 64 d) ∗ ((p + 8#64) ↦₃₂ BitVec.ofNat 32 h) ∗ memRegion (p + 12#64) 4 ∗
      RowCells (p + 16#64) rs

/-- **The registers and the facts at `infer_guard__gslow`**: as at the cut (`OpenedPre`), without `rbx` (the slow
case reloads the residual from `56(%rbp)`), the model at `slowK`. -/
def SlowPre (n : Nat) (y : KArgs (KView.withEnv W) GA) (t : MachineData) (o : GOpen W) (s : MachineData) :
    Prop :=
  s.regs.rsp.toBitVec = o.bp W t y.a.i ∧ s.regs.rbp.toBitVec = o.bp W t y.a.i ∧
    s.regs.r13.toBitVec = o.ac W t y.a.i ∧ s.regs.r12 = t.regs.r12 ∧
    s.df = false ∧ Kept t s ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    StackArea y.lo t.regs.rsp.toBitVec ∧ y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧
    y.lim.toNat ≤ (o.bp W t y.a.i).toNat ∧ y.φ ≤ n ∧ y.φ ≤ fuelTop ∧ y.a.i < 2 ^ 32 ∧
    o.nP = y.a.tb.numParams ∧ o.nP < 2 ^ 32 ∧ o.acc.length = o.nP ∧
    checkProjGuardHF2 (K y.fe n y.e) y.fe (y.a.tb.entryH y.a.i) y.a.us y.σ =
      (slowK o.nP y.a.i o.acc o.r >>= rowsK (K y.fe n y.e) o.gs) o.σ ∧
    LiveE o.σ.store o.r ∧ (∀ v ∈ o.acc, LiveE o.σ.store v) ∧ o.g < 2 ^ 32 ∧
    o.σ.store.decodeL o.g = some o.gs ∧ Level.zeronessOf o.gs ≠ .never ∧
    KRep (KView.withEnv W) y.fe o.x o.σ ∧ KGeom (KView.withEnv W) y.x o.x ∧ y.σ.store.Ext o.σ.store ∧
    o.φ ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store o.σ.store y.x.img o.x.img ∧ KAcc (KView.withEnv W) y.S y.B y.x

/-- **The memory at `infer_guard__gslow`**: as at the cut, with the residual's word `56(%rbp) = r` written. -/
def SlowMem (y : KArgs (KView.withEnv W) GA) (R : SepProp) (ra : Int64) (t : MachineData) (o : GOpen W) :
    SepProp :=
  Body.BFrame ra t ∗
    ((((o.bp W t y.a.i) ↦₆₄ BitVec.ofNat 64 (gZ o.nP y.a.i)) ∗ memRegion (o.bp W t y.a.i + 8#64) 8 ∗
        ((o.bp W t y.a.i + 16#64) ↦₆₄ 0#64) ∗ ((o.bp W t y.a.i + 24#64) ↦₆₄ BitVec.ofNat 64 y.a.i) ∗
        ((o.bp W t y.a.i + 32#64) ↦₆₄ BitVec.ofNat 64 o.nP) ∗
        ((o.bp W t y.a.i + 40#64) ↦₆₄ BitVec.ofNat 64 o.g) ∗ memRegion (o.bp W t y.a.i + 48#64) 8 ∗
        ((o.bp W t y.a.i + 56#64) ↦₆₄ BitVec.ofNat 64 o.r) ∗
        memRegion (o.bp W t y.a.i + 64#64) (16 + 16 * y.a.i) ∗
        X86WP.Heap.pointsToWords32 (o.ac W t y.a.i) (o.acc.reverse.map (BitVec.ofNat 32)) ∗
        memRegion (o.ac W t y.a.i + BitVec.ofNat 64 (4 * o.nP)) ((4 * o.nP + 15) / 16 * 16 - 4 * o.nP)) ∗
      ((KCells (KView.withEnv W) y.S y.B o.x ∗ KnotWords y.S y.lim o.φ y.e ∗
        memRegion y.lo ((o.bp W t y.a.i).toNat - y.lo.toNat)) ∗ R))

/-- From `infer_guard__gslow`, every run reaches `infer_guard`'s outcome. -/
def SlowGoal (n : Nat) (y : KArgs (KView.withEnv W) GA) (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  ∀ (o : GOpen W) s, SlowPre W K n y t o s → ∀ m, m ⊨ SlowMem W y R ra t o →
    Runs (Kraken.Labels.label! "infer_guard__gslow") { s with dmem := m } ((guardC2 W K n).Outcome 0 y R ra t)

/-- **The registers and the facts at `infer_guard__gcheck`**: the rows made (`rows`, in order, at most `i + 1`), the
model at `checkGuardRowsH` of them (`acc`, `r` of the ghost are not used from here on). -/
def RowsPre (n : Nat) (y : KArgs (KView.withEnv W) GA) (t : MachineData) (o : GOpen W) (rows : List (Nat × H))
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = o.bp W t y.a.i ∧ s.regs.rbp.toBitVec = o.bp W t y.a.i ∧ s.regs.r12 = t.regs.r12 ∧
    s.df = false ∧ Kept t s ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    StackArea y.lo t.regs.rsp.toBitVec ∧ y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧
    y.lim.toNat ≤ (o.bp W t y.a.i).toNat ∧ y.φ ≤ n ∧ y.φ ≤ fuelTop ∧ y.a.i < 2 ^ 32 ∧
    o.nP = y.a.tb.numParams ∧ o.nP < 2 ^ 32 ∧ rows.length ≤ y.a.i + 1 ∧
    checkProjGuardHF2 (K y.fe n y.e) y.fe (y.a.tb.entryH y.a.i) y.a.us y.σ =
      checkGuardRowsH (K y.fe n y.e) o.gs rows o.σ ∧
    (∀ p ∈ rows, LiveE o.σ.store p.2 ∧ p.1 < 2 ^ 64) ∧ o.g < 2 ^ 32 ∧
    o.σ.store.decodeL o.g = some o.gs ∧ Level.zeronessOf o.gs ≠ .never ∧
    KRep (KView.withEnv W) y.fe o.x o.σ ∧ KGeom (KView.withEnv W) y.x o.x ∧ y.σ.store.Ext o.σ.store ∧
    o.φ ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store o.σ.store y.x.img o.x.img ∧ KAcc (KView.withEnv W) y.S y.B y.x

/-- **The memory at `infer_guard__gcheck`**: the row count at `16(%rbp)`, the rows at `64(%rbp)`, the rest of the
buffer (the free variables' array included) any bytes. -/
def RowsMem (y : KArgs (KView.withEnv W) GA) (R : SepProp) (ra : Int64) (t : MachineData) (o : GOpen W)
    (rows : List (Nat × H)) : SepProp :=
  Body.BFrame ra t ∗
    ((((o.bp W t y.a.i) ↦₆₄ BitVec.ofNat 64 (gZ o.nP y.a.i)) ∗ memRegion (o.bp W t y.a.i + 8#64) 8 ∗
        ((o.bp W t y.a.i + 16#64) ↦₆₄ BitVec.ofNat 64 rows.length) ∗
        ((o.bp W t y.a.i + 24#64) ↦₆₄ BitVec.ofNat 64 y.a.i) ∗
        ((o.bp W t y.a.i + 32#64) ↦₆₄ BitVec.ofNat 64 o.nP) ∗
        ((o.bp W t y.a.i + 40#64) ↦₆₄ BitVec.ofNat 64 o.g) ∗ memRegion (o.bp W t y.a.i + 48#64) 16 ∗
        RowCells (o.bp W t y.a.i + 64#64) rows ∗
        memRegion (o.bp W t y.a.i + BitVec.ofNat 64 (64 + 16 * rows.length))
          (gZ o.nP y.a.i - 64 - 16 * rows.length)) ∗
      ((KCells (KView.withEnv W) y.S y.B o.x ∗ KnotWords y.S y.lim o.φ y.e ∗
        memRegion y.lo ((o.bp W t y.a.i).toNat - y.lo.toNat)) ∗ R))

/-- From `infer_guard__gcheck`, every run reaches `infer_guard`'s outcome. -/
def RowsGoal (n : Nat) (y : KArgs (KView.withEnv W) GA) (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  ∀ (o : GOpen W) rows s, RowsPre W K n y t o rows s → ∀ m, m ⊨ RowsMem W y R ra t o rows →
    Runs (Kraken.Labels.label! "infer_guard__gcheck") { s with dmem := m } ((guardC2 W K n).Outcome 0 y R ra t)

end Opened

end ConLecheX86.F2.Prove.F7.Infer.Guard
