import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.QuickDefeq
import X86WP.Heap.Store
import Kraken.X64.Parser
import ConLecheX86.M1.LinkHC
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.StepBase2
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Lazy
open_if_ns ConLecheX86.Prove

open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

/-! ## The model's answers, step by step (run equations) -/

section Model

variable (e : Bool) (k : KnotH) (fe : EnvV) (LDS : Nat → H → H → RM DeltaStepH) (d : Nat)

/-- The tail of one iteration after the two Nat folds: one lazy-delta step. -/
noncomputable def ldTail (m : Nat) (a b : H) : RM LazyResH := do
  match ← LDS d a b with
  | .cont a' b' => lazyDeltaReductionGHF2 e k fe LDS d m a' b'
  | .eq => pure (.verdict true)
  | .diff => pure (.verdict false)
  | .unknown => pure (.unknown a b)

/-- The two Nat folds of one iteration (the fold condition true), then its tail. -/
noncomputable def ldFold (m : Nat) (a b : H) : RM LazyResH := do
  match ← reduceNatHMkF2 k fe d a with
  | some a₂ => do
    let v ← k.defeq d a₂ b
    pure (.verdict v)
  | none =>
  match ← reduceNatHMkF2 k fe d b with
  | some b₂ => do
    let v ← k.defeq d a b₂
    pure (.verdict v)
  | none => ldTail e k fe LDS d m a b

/-- The fold condition of an iteration at the state `σ`. -/
def foldB (σ : RState) (a b : H) : Bool := e || (!σ.store.hasFV a && !σ.store.hasFV b)

/-- One iteration of M3c's loop at fuel `m + 1`: its text, as a run equation of this file (no equation lemma of
`lazyDeltaReductionH` is made here). -/
theorem ldr_succ (m a b : Nat) : lazyDeltaReductionGHF2 e k fe LDS d (m + 1) a b = (do
    match ← defeqOffsetHF2 k fe d a b with
    | some v => pure (.verdict v)
    | none =>
    let fa ← hasFvarH a
    let fb ← hasFvarH b
    let fold := e || (!fa && !fb)
    match ← (if fold then reduceNatHMkF2 k fe d a else pure none) with
    | some a₂ => do
      let v ← k.defeq d a₂ b
      pure (.verdict v)
    | none =>
    match ← (if fold then reduceNatHMkF2 k fe d b else pure none) with
    | some b₂ => do
      let v ← k.defeq d a b₂
      pure (.verdict v)
    | none =>
    match ← LDS d a b with
    | .cont a' b' => lazyDeltaReductionGHF2 e k fe LDS d m a' b'
    | .eq => pure (.verdict true)
    | .diff => pure (.verdict false)
    | .unknown => pure (.unknown a b) : RM LazyResH) := rfl

theorem hasFv_unf (h : H) : hasFvarH h = (do pure ((← get).store.hasFV h) : RM Bool) := rfl

variable {e k fe LDS d}

theorem ld_off {m a b : Nat} {σ σ₁ : RState} {v : Bool} (h : defeqOffsetHF2 k fe d a b σ = .ok (some v, σ₁)) :
    lazyDeltaReductionGHF2 e k fe LDS d (m + 1) a b σ = .ok (.verdict v, σ₁) := by
  rw [ldr_succ]
  rm_simp [h]

theorem ld_nofold {m a b : Nat} {σ σ₁ : RState} (h : defeqOffsetHF2 k fe d a b σ = .ok (none, σ₁))
    (hf : foldB e σ₁ a b = false) :
    lazyDeltaReductionGHF2 e k fe LDS d (m + 1) a b σ = ldTail e k fe LDS d m a b σ₁ := by
  simp only [foldB] at hf
  rw [ldr_succ]
  rm_simp [h, hf, hasFv_unf]
  rfl

theorem ld_fold {m a b : Nat} {σ σ₁ : RState} (h : defeqOffsetHF2 k fe d a b σ = .ok (none, σ₁))
    (hf : foldB e σ₁ a b = true) :
    lazyDeltaReductionGHF2 e k fe LDS d (m + 1) a b σ = ldFold e k fe LDS d m a b σ₁ := by
  simp only [foldB] at hf
  rw [ldr_succ]
  rm_simp [h, hf, hasFv_unf]
  rfl

theorem fo_a {m a b a₂ : Nat} {σ σ₂ σ₃ : RState} {v : Bool}
    (h2 : reduceNatHMkF2 k fe d a σ = .ok (some a₂, σ₂)) (h3 : k.defeq d a₂ b σ₂ = .ok (v, σ₃)) :
    ldFold e k fe LDS d m a b σ = .ok (.verdict v, σ₃) := by
  simp only [ldFold]
  rm_simp [h2, h3]

theorem fo_b {m a b b₂ : Nat} {σ σ₂ σ₃ σ₄ : RState} {v : Bool}
    (h2 : reduceNatHMkF2 k fe d a σ = .ok (none, σ₂)) (h3 : reduceNatHMkF2 k fe d b σ₂ = .ok (some b₂, σ₃))
    (h4 : k.defeq d a b₂ σ₃ = .ok (v, σ₄)) :
    ldFold e k fe LDS d m a b σ = .ok (.verdict v, σ₄) := by
  simp only [ldFold]
  rm_simp [h2, h3, h4]

theorem fo_n {m a b : Nat} {σ σ₂ σ₃ : RState}
    (h2 : reduceNatHMkF2 k fe d a σ = .ok (none, σ₂)) (h3 : reduceNatHMkF2 k fe d b σ₂ = .ok (none, σ₃)) :
    ldFold e k fe LDS d m a b σ = ldTail e k fe LDS d m a b σ₃ := by
  simp only [ldFold]
  rm_simp [h2, h3]

theorem tl_cont {m a b a' b' : Nat} {σ σ' : RState} (h : LDS d a b σ = .ok (.cont a' b', σ')) :
    ldTail e k fe LDS d m a b σ = lazyDeltaReductionGHF2 e k fe LDS d m a' b' σ' := by
  simp only [ldTail]
  rm_simp [h]

theorem tl_eq {m a b : Nat} {σ σ' : RState} (h : LDS d a b σ = .ok (.eq, σ')) :
    ldTail e k fe LDS d m a b σ = .ok (.verdict true, σ') := by
  simp only [ldTail]
  rm_simp [h]

theorem tl_diff {m a b : Nat} {σ σ' : RState} (h : LDS d a b σ = .ok (.diff, σ')) :
    ldTail e k fe LDS d m a b σ = .ok (.verdict false, σ') := by
  simp only [ldTail]
  rm_simp [h]

theorem tl_unknown {m a b : Nat} {σ σ' : RState} (h : LDS d a b σ = .ok (.unknown, σ')) :
    ldTail e k fe LDS d m a b σ = .ok (.unknown a b, σ') := by
  simp only [ldTail]
  rm_simp [h]

theorem defeqLoopFuel_eq : defeqLoopFuel = fuelTop := by
  delta defeqLoopFuel; rfl

/-! ## Facts of the machine side (rfl unfoldings of this file, no equation lemma of another module) -/

theorem fuelTop_val : fuelTop = 4611686018427387904 := rfl
theorem slack_val : cStackSlack = 1048576 := rfl

theorem obCode_none : ConLecheX86.Prove.F7.Arm.obCode none = 2 := rfl
theorem obCode_some (b : Bool) : ConLecheX86.Prove.F7.Arm.obCode (some b) = b.toNat := rfl

/-- The header unit's F_FVAR bit (bit 8) is the store's `hasFV`. -/
theorem hasFV_bit {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : st.hasFV h = (ws.getD h 0#32).toNat.testBit 8 := by
  obtain ⟨ent, he, hn⟩ := node_of_viewE hv
  have h1 : (ConLecheX86.Prove.Store.fld (hdrAt ws h) 8 1 = 1) = (ent.hdr.fv = true) := (har.node h ent he).1.fv
  have h2 : st.hasFV h = ent.hdr.fv := by
    show ((st.nodes[h]?.map Entry.hdr).getD {}).fv = _
    rw [he]; rfl
  have e : ConLecheX86.Prove.Store.fld (hdrAt ws h) 8 1 = (ws.getD h 0#32).toNat / 2 ^ 8 % 2 := by
    simp only [ConLecheX86.Prove.Store.fld, hdrAt, BitVec.toNat_setWidth, Nat.pow_one]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))]
    rfl
  rw [e] at h1
  rw [h2, Nat.testBit_eq_decide_div_mod_eq]
  cases hb : ent.hdr.fv
  · rw [hb] at h1
    have : ¬ ((ws.getD h 0#32).toNat / 2 ^ 8 % 2 = 1) := by rw [h1]; simp
    exact (decide_eq_false this).symm
  · rw [hb] at h1
    have : (ws.getD h 0#32).toNat / 2 ^ 8 % 2 = 1 := by rw [h1]
    exact (decide_eq_true this).symm

theorem fv_test32 (wa wb : BitVec 32) :
    ((wa ||| wb) &&& 256#32 == 0#32) = (!wa.toNat.testBit 8 && !wb.toNat.testBit 8) := by
  have h256 : (256#32 : BitVec 32) = BitVec.twoPow 32 8 := by decide
  rw [h256, BitVec.and_twoPow, BitVec.getLsbD_or, ← BitVec.testBit_toNat, ← BitVec.testBit_toNat]
  cases wa.toNat.testBit 8 <;> cases wb.toNat.testBit 8 <;> decide

/-- The tower byte (`cmpb $0, 1240(%r14)`). -/
theorem tower_ne {e : Bool} (h : (BitVec.setWidth 8 (BitVec.ofNat 64 e.toNat) == 0#8) = false) : e = true := by
  cases e
  · exact absurd h (by decide)
  · rfl

theorem tower_eq {e : Bool} (h : BitVec.setWidth 8 (BitVec.ofNat 64 e.toNat) = 0#8) : e = false := by
  cases e
  · rfl
  · exact absurd h (by decide)

/-- `defeq_offset`'s answer 2 (`cmpl $2, %eax`) is `none`. -/
theorem ob_none {v : Option Bool} {r : BitVec 64} (h : r.toNat = ConLecheX86.Prove.F7.Arm.obCode v) (h2 : BitVec.setWidth 32 r = 2#32) :
    v = none := by
  cases v with
  | none => rfl
  | some b =>
    exfalso
    rw [obCode_some] at h
    have := congrArg BitVec.toNat h2
    rw [BitVec.toNat_setWidth, h] at this
    cases b <;> simp at this

theorem ob_some {v : Option Bool} {r : BitVec 64} (h : r.toNat = ConLecheX86.Prove.F7.Arm.obCode v)
    (h2 : (BitVec.setWidth 32 r == 2#32) = false) : ∃ b, v = some b ∧ r.toNat = b.toNat := by
  cases v with
  | none =>
    exfalso
    rw [obCode_none] at h
    have e : BitVec.setWidth 32 r = 2#32 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, h]; rfl
    rw [e] at h2; exact absurd h2 (by decide)
  | some b => exact ⟨b, rfl, by rw [h, obCode_some]⟩

end Model

/-! ## The callees' contracts -/

def resOH (v : Option Handle) (σ' : RState) (s : MachineData) : Prop :=
  match v with
  | none => s.regs.rax.toBitVec.toNat = 0
  | some h => s.regs.rax.toBitVec.toNat = h ∧ LiveE σ'.store h

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

omit [XHost] in
theorem knotWords_unf (S lim : BitVec 64) (φ : Nat) (e : Bool) :
    KnotWords S lim φ e = ((S + 56#64) ↦₆₄ lim) ∗ ((S + 64#64) ↦₆₄ BitVec.ofNat 64 φ) ∗
      ((S + 1240#64) ↦₆₄ BitVec.ofNat 64 e.toNat) := rfl

omit [XHost] in
theorem kCells_unf (S B : BitVec 64) (x : KImg V) :
    KCells V S B x = StoreCells2 B S x.img ∗ V.T.cells S x.tv ∗ V.envCells S B x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ V.keptCells S B x.kept := rfl

omit [XHost] in
theorem storeCells_unf (B S : BitVec 64) (img : StoreImg2) :
    StoreCells2 B S img = (X86WP.Heap.pointsToWords32 B img.us) ∗ ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗
      ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗ HotCellsApp2 S img.tapp ∗
      HotCellsLam2 S img.tlam ∗ HotCellsPi2 S img.tpi :=
  rfl

omit [XHost] in
theorem kAt_unf {β : Type} (y : KArgs V β) (x : KImg V) (φ : Nat) (xc : SepProp) (r : BitVec 64)
    (F : SepProp) :
    KAt V y x φ xc r F = KCells V y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗ xc ∗
      memRegion y.lo (r.toNat - y.lo.toNat) ∗ F := rfl

def reduceNatC (n : Nat) : Contract (KArgs V HD) :=
  rmC V { regs := HD.regs, res := resOH } (fun x fe e => reduceNatHMkF2 (K fe n e) fe x.d x.i) n

/-- The callees: `defeq` (the one knot entry the text calls), `defeq_offset` (DefeqArms), `reduce_nat` (here), all at
rank `n`, and the callees of the step's body (`Step.Callees`, `unfold_whnf_c` (`uwhC`) with `nu` bytes of
stack). -/
structure Callees (nu n : Nat) : Prop where
  knot : (defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq")
  offset : (offsetC V K n).Meets 0 (Kraken.Labels.label! "defeq_offset")
  rnat : (reduceNatC V K n).Meets 0 (Kraken.Labels.label! "reduce_nat")
  stepc : ConLecheX86.F2.Prove.F7.Step.Callees V K nu n

/-! ## The cut table -/

/-- The ghost of a loop cut: the current pair, the model state and its image, the value of `S_FUEL`, the model's
loop fuel. -/
structure G where
  a : Nat
  b : Nat
  σ : RState
  xi : KImg V
  φ : Nat
  m : Nat
  /-- the word in slot 0 -/
  w0 : BitVec 64
  /-- the word in slot 8 -/
  w8 : BitVec 64

/-- The step's cut table, opened under this file's names. -/
abbrev SCut := ConLecheX86.F2.Prove.F7.Step.Cut V

inductive Cut
  | entry
  | iter (g : G V)
  | folda (g : G V)
  | step (g : G V)
  /-- a cut of the step's body: the step's arguments `y`, the loop's ghost `g`, the words `w` and `u` at the
  frame's offsets 72 and 64, the step's cut `c` -/
  | s (y : KArgs V HHD) (g : G V) (w u : BitVec 64) (c : SCut V)

/-- The model's run of the whole call. -/
noncomputable def full (n : Nat) (x : KArgs V HHD) : RM LazyResH :=
  lazyDeltaReductionGHF2 x.e (K x.fe n x.e) x.fe (lazyDeltaStepFHF2 x.e (K x.fe n x.e) x.fe) x.a.d defeqLoopFuel x.a.a x.a.b

/-- What holds at the loop's cuts (registers, the entry's facts, the current state). -/
def LoopRegs (n : Nat) (x : KArgs V HHD) (t : MachineData) (g : G V) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 104#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.rbx.toBitVec.toNat = g.a ∧ s.regs.rbp.toBitVec.toNat = g.b ∧ s.regs.r12.toBitVec.toNat = x.a.d ∧
  s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧
  x.φ ≤ n ∧ x.φ ≤ fuelTop ∧ x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
  StackArea x.lo t.regs.rsp.toBitVec ∧ KAcc V x.S x.B x.x ∧
  KRep V x.fe g.xi g.σ ∧ KGeom V x.x g.xi ∧ x.σ.store.Ext g.σ.store ∧ g.φ ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store g.σ.store x.x.img g.xi.img ∧
  LiveE g.σ.store g.a ∧ LiveE g.σ.store g.b ∧ g.φ ≤ g.m

/-- The slots 0 and 8 at the loop's cuts: each 0 or the spine head of its side of the pair in the current state. -/
def LoopSl (g : G V) : Prop :=
  ConLecheX86.F2.Prove.F7.Arm.HeadZ g.σ g.a g.w0 ∧ ConLecheX86.F2.Prove.F7.Arm.HeadZ g.σ g.b g.w8

/-- The memory at the loop's cuts, at the cut's own `rsp`: the return cell, the three saved words, the 80 bytes of
slots (the words of slots 0 and 8, then 64 bytes), the state's cells at the current image and fuel, the stack area
below. -/
def LoopMem (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (g : G V) (s : MachineData) : SepProp :=
  ((s.regs.rsp.toBitVec + 104#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 88#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec + 80#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    (s.regs.rsp.toBitVec ↦₆₄ g.w0) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ g.w8) ∗
    memRegion (s.regs.rsp.toBitVec + 16#64) 64 ∗
    ((KCells V x.S x.B g.xi ∗ KnotWords x.S x.lim g.φ x.e ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
      R)

/-- The loop's facts at a cut of the step's body (none of them names the machine state): `y` is the step's
argument record at the loop's ghost `g`, the entry's facts, the state grew from the entry's, and the model's run
of the whole call is the iteration's tail at `g`. -/
def Ctx (n : Nat) (x : KArgs V HHD) (t : MachineData) (y : KArgs V HHD) (g : G V) : Prop :=
  y = ConLecheX86.F2.Prove.F7.KArgs.next V x g.xi g.σ g.φ (⟨g.a, g.b, x.a.d⟩ : HHD) ∧
  x.φ ≤ n ∧ x.φ ≤ fuelTop ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ KAcc V x.S x.B x.x ∧
  KGeom V x.x g.xi ∧ x.σ.store.Ext g.σ.store ∧ g.φ ≤ x.φ ∧
  ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store g.σ.store x.x.img g.xi.img ∧ g.φ ≤ g.m ∧
  full V K n x x.σ = ldTail x.e (K x.fe n x.e) x.fe (lazyDeltaStepFHF2 x.e (K x.fe n x.e) x.fe) x.a.d g.m g.a g.b g.σ

def FrameL (ra : Int64) (t : MachineData) (w u : BitVec 64) (b : BitVec 64) (sl : List (BitVec 64)) : SepProp :=
  ((b + 104#64) ↦₆₄ ra.toBitVec) ∗ ((b + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 88#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 80#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 72#64) ↦₆₄ w) ∗ ((b + 64#64) ↦₆₄ u) ∗ (b ↦₆₄* sl)

/-- The memory at a cut of the step's body (the step's `CutMem` over `FrameL`). -/
def CutMemL (y : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (w u : BitVec 64)
    (sl : List (BitVec 64)) (xc : KImg V) (φc : Nat) : SepProp :=
  FrameL ra t w u (t.regs.rsp.toBitVec - 104#64) sl ∗ ((KCells V y.S y.B xc ∗ KnotWords y.S y.lim φc y.e ∗
    memRegion y.lo ((t.regs.rsp.toBitVec - 104#64).toNat - y.lo.toNat)) ∗ R)

/-- The step's slots 0 and 1 hold the spine heads of `a` and `b` in the state `σ` (live nodes), as the step's head
walks wrote them. -/
def SlHeads (σ : RState) (a b : Handle) (sl : List (BitVec 64)) : Prop :=
  ∃ ha hb, Red.appFnS σ.store a = some ha ∧ LiveE σ.store ha ∧ sl.getD 0 0#64 = BitVec.ofNat 64 ha ∧
    Red.appFnS σ.store b = some hb ∧ LiveE σ.store hb ∧ sl.getD 1 0#64 = BitVec.ofNat 64 hb

/-- Slot 0 of `SlHeads` holds the spine head of `a` at every later state of the store: 0 or the head. -/
theorem SlHeads.headZ0 {fe : EnvV} {xc : KImg V} {σ σ' : RState} {a b : Handle} {sl : List (BitVec 64)}
    (h : SlHeads σ a b sl) (hx : σ.store.Ext σ'.store) (hrep : KRep V fe xc σ') :
    ConLecheX86.F2.Prove.F7.Arm.HeadZ σ' a (sl.getD 0 0#64) := by
  obtain ⟨ha, -, hfa, hla, hsa, -⟩ := h
  have hla' := hla.ext hx
  have h32 : ha < 2 ^ 32 := hla'.lt32 hrep.1.wf
  unfold ConLecheX86.F2.Prove.F7.Arm.HeadZ ConLecheX86.F2.Prove.F7.Arm.HeadR
  refine Or.inr ⟨ha, ConLecheX86.F2.Prove.F7.Arm.appFnS_extH hx _ hfa, ?_, hla'⟩
  rw [hsa, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans h32 (by decide))

/-- Slot 1 of `SlHeads` holds the spine head of `b` at every later state of the store: 0 or the head. -/
theorem SlHeads.headZ1 {fe : EnvV} {xc : KImg V} {σ σ' : RState} {a b : Handle} {sl : List (BitVec 64)}
    (h : SlHeads σ a b sl) (hx : σ.store.Ext σ'.store) (hrep : KRep V fe xc σ') :
    ConLecheX86.F2.Prove.F7.Arm.HeadZ σ' b (sl.getD 1 0#64) := by
  obtain ⟨-, hb, -, -, -, hfb, hlb, hsb⟩ := h
  have hlb' := hlb.ext hx
  have h32 : hb < 2 ^ 32 := hlb'.lt32 hrep.1.wf
  unfold ConLecheX86.F2.Prove.F7.Arm.HeadZ ConLecheX86.F2.Prove.F7.Arm.HeadR
  refine Or.inr ⟨hb, ConLecheX86.F2.Prove.F7.Arm.appFnS_extH hx _ hfb, ?_, hlb'⟩
  rw [hsb, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans h32 (by decide))

/-- A slot cleared by `movq $0` holds 0 or the spine head of any handle. -/
theorem headZ_cleared {σ : RState} {a : Handle} {sl : List (BitVec 64)} {i : Nat} (hi : i < sl.length) :
    ConLecheX86.F2.Prove.F7.Arm.HeadZ σ a ((sl.set i 0#64).getD i 0#64) := by
  unfold ConLecheX86.F2.Prove.F7.Arm.HeadZ
  refine Or.inl ?_
  induction sl generalizing i with
  | nil => simp at hi
  | cons v rest ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih (i := j) (by simp only [List.length_cons] at hi; omega)

def ResIn (v : DeltaStepH) (y : KArgs V HHD) (sl : List (BitVec 64)) (s : MachineData) : Prop :=
  match v with
  | .eq => True
  | .diff => True
  | .unknown => s.regs.rbx.toBitVec.toNat = y.a.a ∧ s.regs.rbp.toBitVec.toNat = y.a.b ∧
      SlHeads y.σ y.a.a y.a.b sl
  | .cont _ _ => False

def SlotsOfL (sl : List (BitVec 64)) (i : Nat) (u : Bool) (hint : ReducibilityHint) (hd : Handle) : Prop :=
  sl.getD i 0#64 = BitVec.ofNat 64 hd ∧
    (u = true → sl.getD (3 + 3 * i) 0#64 = BitVec.ofNat 64 (ConLecheX86.F2.Prove.F7.Step.hrank hint)) ∧
    (u = true → ConLecheX86.F2.Prove.F7.Step.hrank hint = 1 →
      sl.getD (4 + 3 * i) 0#64 = BitVec.ofNat 64 (ConLecheX86.F2.Prove.F7.Step.hht hint))

omit [XHost] in
theorem slotsL_false {sl : List (BitVec 64)} {i : Nat} {hint : ReducibilityHint} {hd : Handle}
    (h0 : sl.getD i 0#64 = BitVec.ofNat 64 hd) : SlotsOfL sl i false hint hd :=
  ⟨h0, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

omit [XHost] in
theorem slotsL_true {sl : List (BitVec 64)} {i : Nat} {hint : ReducibilityHint} {hd : Handle}
    (h0 : sl.getD i 0#64 = BitVec.ofNat 64 hd)
    (h3 : sl.getD (3 + 3 * i) 0#64 = BitVec.ofNat 64 (ConLecheX86.F2.Prove.F7.Step.hrank hint))
    (h4 : ConLecheX86.F2.Prove.F7.Step.hrank hint = 1 →
      sl.getD (4 + 3 * i) 0#64 = BitVec.ofNat 64 (ConLecheX86.F2.Prove.F7.Step.hht hint)) :
    SlotsOfL sl i true hint hd :=
  ⟨h0, fun _ => h3, fun _ => h4⟩

/-- The loop's measure base. -/
abbrev mB : Nat := 2 ^ 36

def cuts (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "lazy_delta"
    | .iter _ => "lazy_delta__iter"
    | .folda _ => "lazy_delta__fold_a"
    | .step _ => "lazy_delta__step"
    | .s _ _ _ _ .entry => "lazy_delta__step"
    | .s _ _ _ _ (.ha ..) => "lazy_delta__s_ha"
    | .s _ _ _ _ (.haDone ..) => "lazy_delta__s_ha_done"
    | .s _ _ _ _ (.efA ..) => "lazy_delta__ef_a_k"
    | .s _ _ _ _ (.hbS _ true ..) => "lazy_delta__s_hby_start"
    | .s _ _ _ _ (.hbS ..) => "lazy_delta__s_hb_start"
    | .s _ _ _ _ (.hb _ true ..) => "lazy_delta__s_hby"
    | .s _ _ _ _ (.hb ..) => "lazy_delta__s_hb"
    | .s _ _ _ _ (.hbDone _ true ..) => "lazy_delta__s_hby_done"
    | .s _ _ _ _ (.hbDone ..) => "lazy_delta__s_hb_done"
    | .s _ _ _ _ (.efB _ true ..) => "lazy_delta__ef_b_k"
    | .s _ _ _ _ (.efB ..) => "lazy_delta__ef_c_k"
    | .s _ _ _ _ (.disp _ true _ _ true ..) => "lazy_delta__s_both"
    | .s _ _ _ _ (.disp _ true _ _ false ..) => "lazy_delta__s_a_unf"
    | .s _ _ _ _ (.disp _ false _ _ true ..) => "lazy_delta__s_dispatch"
    | .s _ _ _ _ (.disp ..) => "lazy_delta__stop"
    | .s _ _ _ _ (.unfA ..) => "lazy_delta__s_unfold_a"
    | .s _ _ _ _ (.unfB ..) => "lazy_delta__s_unfold_b"
    | .s _ _ _ _ (.same ..) => "lazy_delta__s_same"
    | .s _ _ _ _ (.quick ..) => "lazy_delta__s_quick"
    | .s _ _ _ _ (.out _ _ _ _ .eq) => "lazy_delta__s_eq"
    | .s _ _ _ _ (.out _ _ _ _ .diff) => "lazy_delta__false"
    | .s _ _ _ _ (.out _ _ _ _ .unknown) => "lazy_delta__stop"
    | .s _ _ _ _ (.out ..) => "lazy_delta__iter"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (lazyC V K n).args x s ∧ (lazyC V K n).acc x s
    | .iter g => fun s => LoopRegs V n x t g s ∧
        full V K n x x.σ = lazyDeltaReductionGHF2 x.e (K x.fe n x.e) x.fe (lazyDeltaStepFHF2 x.e (K x.fe n x.e) x.fe) x.a.d g.m g.a g.b g.σ ∧
        LoopSl V g
    | .folda g => fun s => LoopRegs V n x t g s ∧
        full V K n x x.σ = ldFold x.e (K x.fe n x.e) x.fe (lazyDeltaStepFHF2 x.e (K x.fe n x.e) x.fe) x.a.d g.m g.a g.b g.σ ∧
        LoopSl V g
    | .step g => fun s => LoopRegs V n x t g s ∧
        full V K n x x.σ = ldTail x.e (K x.fe n x.e) x.fe (lazyDeltaStepFHF2 x.e (K x.fe n x.e) x.fe) x.a.d g.m g.a g.b g.σ ∧
        LoopSl V g
    | .s _ _ _ _ .entry => fun _ => False
    | .s y g _ _ (.ha sl cur) => fun s => Ctx V K n x t y g ∧ s.regs.r13 = t.regs.r13 ∧
        (ConLecheX86.F2.Prove.F7.Step.cuts V K n y R ra t).pre (.ha sl cur) s ∧ ConLecheX86.F2.Prove.F7.Arm.HeadZ y.σ y.a.b (sl.getD 1 0#64)
    | .s y g _ _ (.haDone sl cur) => fun s => Ctx V K n x t y g ∧ s.regs.r13 = t.regs.r13 ∧
        (ConLecheX86.F2.Prove.F7.Step.cuts V K n y R ra t).pre (.haDone sl cur) s ∧ ConLecheX86.F2.Prove.F7.Arm.HeadZ y.σ y.a.b (sl.getD 1 0#64)
    | .s y g _ _ (.efA sl cur nm us c φc) => fun s => Ctx V K n x t y g ∧ s.regs.r13 = t.regs.r13 ∧
        (ConLecheX86.F2.Prove.F7.Step.Com V n y t s ∧ sl.length = 8 ∧ s.regs.rbx.toBitVec.toNat = y.a.a ∧
          s.regs.rbp.toBitVec.toNat = y.a.b ∧ sl.getD 0 0#64 = BitVec.ofNat 64 cur ∧
          Red.appFnS y.σ.store y.a.a = some cur ∧ LiveE y.σ.store cur ∧ y.σ.store.viewE? cur = some (.const nm us) ∧
          y.fe.findV y.σ.store nm = some c ∧
          ConLecheX86.F2.Prove.F7.Step.FoundAt V y.x.env c s.regs.rax.toBitVec s.regs.rdx.toBitVec ∧ φc ≤ y.φ ∧
          KRep V y.fe y.x y.σ ∧ KAcc V y.S y.B y.x) ∧ ConLecheX86.F2.Prove.F7.Arm.HeadZ y.σ y.a.b (sl.getD 1 0#64)
    | .s y g _ _ (.hbS sl ua hintA hA φc) => fun s => Ctx V K n x t y g ∧ s.regs.r13 = t.regs.r13 ∧
        (ConLecheX86.F2.Prove.F7.Step.Com V n y t s ∧ sl.length = 8 ∧ s.regs.rbx.toBitVec.toNat = y.a.a ∧
          s.regs.rbp.toBitVec.toNat = y.a.b ∧
          ConLecheX86.F2.Prove.F7.Step.HeadIs y.fe y.σ y.a.a ua hintA hA ∧ SlotsOfL sl 0 ua hintA hA ∧ φc ≤ y.φ ∧
          KRep V y.fe y.x y.σ ∧ KAcc V y.S y.B y.x) ∧ ConLecheX86.F2.Prove.F7.Arm.HeadZ y.σ y.a.b (sl.getD 1 0#64)
    | .s y g _ _ (.hb sl ua hintA hA φc cur) => fun s => Ctx V K n x t y g ∧ s.regs.r13 = t.regs.r13 ∧
        (ConLecheX86.F2.Prove.F7.Step.Com V n y t s ∧ sl.length = 8 ∧ s.regs.rbx.toBitVec.toNat = y.a.a ∧
          s.regs.rbp.toBitVec.toNat = y.a.b ∧ s.regs.rax.toBitVec.toNat = cur ∧
          Red.appFnS y.σ.store y.a.b = Red.appFnS y.σ.store cur ∧ LiveE y.σ.store cur ∧
          ConLecheX86.F2.Prove.F7.Step.HeadIs y.fe y.σ y.a.a ua hintA hA ∧ SlotsOfL sl 0 ua hintA hA ∧ φc ≤ y.φ ∧
          KRep V y.fe y.x y.σ ∧ KAcc V y.S y.B y.x ∧ ∃ f x, y.σ.store.viewE? cur = some (.app f x))
    | .s y g _ _ (.hbDone sl ua hintA hA φc cur) => fun s => Ctx V K n x t y g ∧ s.regs.r13 = t.regs.r13 ∧
        (ConLecheX86.F2.Prove.F7.Step.Com V n y t s ∧ sl.length = 8 ∧ s.regs.rbx.toBitVec.toNat = y.a.a ∧
          s.regs.rbp.toBitVec.toNat = y.a.b ∧ s.regs.rax.toBitVec.toNat = cur ∧
          Red.appFnS y.σ.store y.a.b = some cur ∧ LiveE y.σ.store cur ∧
          ConLecheX86.F2.Prove.F7.Step.HeadIs y.fe y.σ y.a.a ua hintA hA ∧ SlotsOfL sl 0 ua hintA hA ∧ φc ≤ y.φ ∧
          KRep V y.fe y.x y.σ ∧ KAcc V y.S y.B y.x)
    | .s y g _ _ (.efB sl ua hintA hA φc cur nm us c) => fun s => Ctx V K n x t y g ∧ s.regs.r13 = t.regs.r13 ∧
        (ConLecheX86.F2.Prove.F7.Step.Com V n y t s ∧ sl.length = 8 ∧
          s.regs.rbx.toBitVec.toNat = y.a.a ∧ s.regs.rbp.toBitVec.toNat = y.a.b ∧
          sl.getD 1 0#64 = BitVec.ofNat 64 cur ∧
          Red.appFnS y.σ.store y.a.b = some cur ∧ LiveE y.σ.store cur ∧ y.σ.store.viewE? cur = some (.const nm us) ∧
          ConLecheX86.F2.Prove.F7.Step.HeadIs y.fe y.σ y.a.a ua hintA hA ∧ SlotsOfL sl 0 ua hintA hA ∧
          y.fe.findV y.σ.store nm = some c ∧
          ConLecheX86.F2.Prove.F7.Step.FoundAt V y.x.env c s.regs.rax.toBitVec s.regs.rdx.toBitVec ∧ φc ≤ y.φ ∧
          KRep V y.fe y.x y.σ ∧ KAcc V y.S y.B y.x)
    | .s y g _ _ (.disp sl ua hintA hA ub hintB hB φc) => fun s => Ctx V K n x t y g ∧ s.regs.r13 = t.regs.r13 ∧
        (ConLecheX86.F2.Prove.F7.Step.Com V n y t s ∧ sl.length = 8 ∧
          s.regs.rbx.toBitVec.toNat = y.a.a ∧ s.regs.rbp.toBitVec.toNat = y.a.b ∧
          ConLecheX86.F2.Prove.F7.Step.HeadIs y.fe y.σ y.a.a ua hintA hA ∧ SlotsOfL sl 0 ua hintA hA ∧
          ConLecheX86.F2.Prove.F7.Step.HeadIs y.fe y.σ y.a.b ub hintB hB ∧ SlotsOfL sl 1 ub hintB hB ∧ φc ≤ y.φ ∧
          KRep V y.fe y.x y.σ ∧ KAcc V y.S y.B y.x)
    | .s y g _ _ (.unfA sl σc xc φc) => fun s => Ctx V K n x t y g ∧ s.regs.r13 = t.regs.r13 ∧
        SlHeads y.σ y.a.a y.a.b sl ∧ (ConLecheX86.F2.Prove.F7.Step.cuts V K n y R ra t).pre (.unfA sl σc xc φc) s
    | .s y g _ _ (.unfB sl σc xc φc) => fun s => Ctx V K n x t y g ∧ s.regs.r13 = t.regs.r13 ∧
        SlHeads y.σ y.a.a y.a.b sl ∧ (ConLecheX86.F2.Prove.F7.Step.cuts V K n y R ra t).pre (.unfB sl σc xc φc) s
    | .s y g _ _ (.same sl σc xc φc) => fun s => Ctx V K n x t y g ∧ s.regs.r13 = t.regs.r13 ∧
        SlHeads y.σ y.a.a y.a.b sl ∧ (ConLecheX86.F2.Prove.F7.Step.cuts V K n y R ra t).pre (.same sl σc xc φc) s
    | .s y g _ _ (.quick sl σc xc φc p q) => fun s => Ctx V K n x t y g ∧ s.regs.r13 = t.regs.r13 ∧
        (ConLecheX86.F2.Prove.F7.Step.cuts V K n y R ra t).pre (.quick sl σc xc φc p q) s ∧
        ConLecheX86.F2.Prove.F7.Arm.HeadZ σc p (sl.getD 0 0#64) ∧ ConLecheX86.F2.Prove.F7.Arm.HeadZ σc q (sl.getD 1 0#64)
    | .s y g _ _ (.out sl σc xc φc v) => fun s => Ctx V K n x t y g ∧ s.regs.r13 = t.regs.r13 ∧
        ConLecheX86.F2.Prove.F7.Step.Com V n y t s ∧ sl.length = 8 ∧
        ConLecheX86.F2.Prove.F7.Step.Mdl V K n y = .ok (v, σc) ∧ ResIn V v y sl s ∧
        ConLecheX86.F2.Prove.F7.Step.Later V y σc xc φc
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          R))
    | .iter g => fun s => SepProp.Satisfies (LoopMem V x R ra t g s)
    | .folda g => fun s => SepProp.Satisfies (LoopMem V x R ra t g s)
    | .step g => fun s => SepProp.Satisfies (LoopMem V x R ra t g s)
    | .s _ _ _ _ .entry => fun _ _ => False
    | .s y _ w u (.ha sl _) => fun _ => SepProp.Satisfies (CutMemL V y R ra t w u sl y.x y.φ)
    | .s y _ w u (.haDone sl _) => fun _ => SepProp.Satisfies (CutMemL V y R ra t w u sl y.x y.φ)
    | .s y _ w u (.efA sl _ _ _ _ φc) => fun _ => SepProp.Satisfies (CutMemL V y R ra t w u sl y.x φc)
    | .s y _ w u (.hbS sl _ _ _ φc) => fun _ => SepProp.Satisfies (CutMemL V y R ra t w u sl y.x φc)
    | .s y _ w u (.hb sl _ _ _ φc _) => fun _ => SepProp.Satisfies (CutMemL V y R ra t w u sl y.x φc)
    | .s y _ w u (.hbDone sl _ _ _ φc _) => fun _ => SepProp.Satisfies (CutMemL V y R ra t w u sl y.x φc)
    | .s y _ w u (.efB sl _ _ _ φc _ _ _ _) => fun _ => SepProp.Satisfies (CutMemL V y R ra t w u sl y.x φc)
    | .s y _ w u (.disp sl _ _ _ _ _ _ φc) => fun _ => SepProp.Satisfies (CutMemL V y R ra t w u sl y.x φc)
    | .s y _ w u (.unfA sl _ xc φc) => fun _ => SepProp.Satisfies (CutMemL V y R ra t w u sl xc φc)
    | .s y _ w u (.unfB sl _ xc φc) => fun _ => SepProp.Satisfies (CutMemL V y R ra t w u sl xc φc)
    | .s y _ w u (.same sl _ xc φc) => fun _ => SepProp.Satisfies (CutMemL V y R ra t w u sl xc φc)
    | .s y _ w u (.quick sl _ xc φc _ _) => fun _ => SepProp.Satisfies (CutMemL V y R ra t w u sl xc φc)
    | .s y _ w u (.out sl _ xc φc _) => fun _ => SepProp.Satisfies (CutMemL V y R ra t w u sl xc φc)
  meas
    | .entry => fun _ => 2 ^ 128
    | .iter g => fun _ => mB * (3 * g.φ)
    | .folda g => fun _ => mB * (3 * g.φ + 2)
    | .step g => fun _ => mB * (3 * g.φ + 1)
    | .s y g _ _ c => fun s => mB * (3 * g.φ) + 1 + (ConLecheX86.F2.Prove.F7.Step.cuts V K n y R ra t).meas c s

/-- The loop facts carry over to the next cut: the same frame, the new pair, state, image and fuel. -/
theorem loopRegs_next {n : Nat} {x : KArgs V HHD} {t : MachineData} {g : G V} {s s' : MachineData}
    (h : LoopRegs V n x t g s) {a' b' : Nat} {σ' : RState} {x' : KImg V} {φ' m' : Nat} {w0' w8' : BitVec 64}
    (hsp' : s'.regs.rsp = s.regs.rsp) (hbx' : s'.regs.rbx.toBitVec.toNat = a')
    (hbp' : s'.regs.rbp.toBitVec.toNat = b') (h12' : s'.regs.r12 = s.regs.r12) (h13' : s'.regs.r13 = s.regs.r13)
    (h14' : s'.regs.r14 = s.regs.r14) (h15' : s'.regs.r15 = s.regs.r15) (hdf' : s'.df = false)
    (hkept' : Kept t s') (hrep' : KRep V x.fe x' σ') (hgeo' : KGeom V g.xi x') (hext' : g.σ.store.Ext σ'.store)
    (hφ' : φ' ≤ g.φ) (hext'_pk : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store σ'.store g.xi.img x'.img) (hla' : LiveE σ'.store a') (hlb' : LiveE σ'.store b') (hm' : φ' ≤ m') :
    LoopRegs V n x t ⟨a', b', σ', x', φ', m', w0', w8'⟩ s' := by
  obtain ⟨hsp, hal, -, -, h12, h13, h14, h15, -, -, hS, hB, hφn, hφt, hlim, hge, harea, hacc, -, hgeo, hext, hφx, hext_pk, -, -,
    -⟩ := h
  exact ⟨by rw [hsp']; exact hsp, by rw [hsp']; exact hal, hbx', hbp', by rw [h12']; exact h12, h13'.trans h13,
    h14'.trans h14, h15'.trans h15, hdf', hkept', hS, hB, hφn, hφt, hlim, hge, harea, hacc, hrep', hgeo.trans hgeo',
    hext.trans hext', Nat.le_trans hφ' hφx, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext' hext_pk hext'_pk), hla', hlb', hm'⟩

omit [XHost] in
theorem fv_eq_zero {X : BitVec 32} (h : X = 0#32) : (X == 0#32) = true := by rw [h]; rfl

/-! ## The regions -/

omit [XHost] in
/-- The text's pair `rbp << 32 | rbx` (`shlq $32`, `orq`). -/
theorem pair_or {x y : BitVec 64} {a b : Nat} (hx : x.toNat = b) (hy : y.toNat = a) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : (x <<< 32 ||| y).toNat = a + b * 2 ^ 32 := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, hx, hy, Nat.shiftLeft_eq]
  have e : b * 2 ^ 32 % 2 ^ 64 = b * 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
  rw [e, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq]
  omega

omit [XHost] in
/-- An optional handle answer that `testq %rax, %rax` finds zero is `none` (a live handle is at least 1). -/
theorem oh_zero {o : Option Handle} {σ : RState} {img : StoreImg2} (hok : StoreImgOK2 σ.store img) {s : MachineData}
    (h : resOH o σ s) (hz : s.regs.rax.toBitVec = 0#64) : o = none := by
  cases o with
  | none => rfl
  | some h' =>
    exfalso
    obtain ⟨h1, h2⟩ := h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h2
    have := span_of_viewE hok hv
    rw [hz] at h1
    have : (0#64 : BitVec 64).toNat = 0 := rfl
    omega

omit [XHost] in
/-- An optional handle answer that `testq %rax, %rax` finds nonzero is a live handle. -/
theorem oh_nz {o : Option Handle} {σ : RState} {s : MachineData} (h : resOH o σ s)
    (hnz : (s.regs.rax.toBitVec == 0#64) = false) :
    ∃ h', o = some h' ∧ s.regs.rax.toBitVec.toNat = h' ∧ LiveE σ.store h' := by
  cases o with
  | none =>
    exfalso
    have h0 : s.regs.rax.toBitVec.toNat = 0 := h
    have : s.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
    rw [this] at hnz; exact absurd hnz (by decide)
  | some h' => exact ⟨h', rfl, h.1, h.2⟩

end ConLecheX86.F2.Prove.F7.Lazy
