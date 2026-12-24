import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.M3c.Defeq
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.DefeqStuck
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.DefeqStuck

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-! ## The model's run and its three tails -/

/-- The model's whole run of `defeq_stuck` at the entry ghost. -/
noncomputable abbrev MRun (n : Nat) (x : KArgs V HHD) : RM Bool :=
  M3c.defeqStuckHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b

/-- The model's `stuck_irrel` tail (every failing arm ends in it, on the state the arm has reached). -/
noncomputable abbrev SIRun (n : Nat) (x : KArgs V HHD) : RM Bool :=
  M3c.stuckIrrelHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b

def StuckTail (n : Nat) (x : KArgs V HHD) (σ : RState) : Prop :=
  ∀ v σ', SIRun V K n x σ = .ok (v, σ') → MRun V K n x x.σ = .ok (v, σ')

def TrueTail (n : Nat) (x : KArgs V HHD) (σ : RState) : Prop :=
  MRun V K n x x.σ = .ok (true, σ)

def RetTail (n : Nat) (x : KArgs V HHD) (v : Bool) (σ : RState) : Prop :=
  MRun V K n x x.σ = .ok (v, σ)

/-! ## The cut type -/

/-- The cuts of `defeq_stuck`. -/
inductive Cut (V : KView) where
  /-- the entry, with the tag dispatch and `defeq_stuck__app_a` -/
  | entry
  /-- both `E_FVAR` -/
  | fvar (va vb : NodeE)
  /-- both `E_CONST` -/
  | const (va vb : NodeE)
  /-- both `E_APP` -/
  | appApp (va vb : NodeE)
  /-- `ta = E_LAM` -/
  | lamA (va vb : NodeE)
  /-- `tb = E_LAM` -/
  | lamB (va vb : NodeE)
  /-- the `stuck_irrel` tail, at the state reached -/
  | irrel (σ : RState) (xi : KImg V) (φ : Nat)
  /-- the `true` tail -/
  | tr (σ : RState) (xi : KImg V) (φ : Nat)
  /-- the return, with the answer -/
  | ret (v : Bool) (σ : RState) (xi : KImg V) (φ : Nat)

namespace Cut

/-- The label of each cut. -/
def lab : Cut V → String
  | .entry => "defeq_stuck"
  | .fvar .. => "defeq_stuck__fvar"
  | .const .. => "defeq_stuck__const"
  | .appApp .. => "defeq_stuck__app_app"
  | .lamA .. => "defeq_stuck__lam_a"
  | .lamB .. => "defeq_stuck__lam_b"
  | .irrel .. => "defeq_stuck__irrel"
  | .tr .. => "defeq_stuck__true"
  | .ret .. => "defeq_stuck__ret"

/-- The measure: the dispatch graph is a DAG, so constants in its topological order. -/
def meas : Cut V → Nat
  | .entry => 30
  | .fvar .. | .const .. | .appApp .. | .lamA .. | .lamB .. => 20
  | .irrel .. => 10
  | .tr .. => 5
  | .ret .. => 1

end Cut

/-! ## The memory at a cut -/

/-- **The frame of `defeq_stuck` below `rsp = sp`**: the scratch slot, the four saved words and the return cell,
with the reduction state at the image `xi` and the fuel `φ`, the stack area below `sp`, and the caller's frame. -/
def DsMem (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sp : BitVec 64)
    (xi : KImg V) (φ : Nat) (w0 : BitVec 64) : SepProp :=
  (sp ↦₆₄ w0) ∗ ((sp + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((sp + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((sp + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((sp + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    (KCells V x.S x.B xi ∗ KnotWords x.S x.lim φ x.e ∗
      memRegion x.lo (sp.toNat - x.lo.toNat)) ∗ R

/-- What a cut after the prologue asks of the machine's registers (`rbx` = `a`, `rbp` = `b`, `r12` = `d`, the knot's
two registers, DF clear, `Kept`, `rsp` the prologue's and 16-aligned). -/
def DsRegs (x : KArgs V HHD) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧
    s.regs.rbx.toBitVec.toNat = x.a.a ∧ s.regs.rbp.toBitVec.toNat = x.a.b ∧
    s.regs.r12.toBitVec.toNat = x.a.d ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    s.regs.rsp.toBitVec.toNat % 16 = 0

/-- What every cut carries of the contract and of the state it has reached: the entry's arguments and access facts,
the image `xi` standing for `σ`, the geometry kept, the store grown, the fuel not risen, the stack room. -/
def DsState (n : Nat) (x : KArgs V HHD) (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat) : Prop :=
  (armC V K M3c.defeqStuckHF2 n).args x t ∧ (armC V K M3c.defeqStuckHF2 n).acc x t ∧
    KRep V x.fe xi σ ∧ KGeom V x.x xi ∧ x.σ.store.Ext σ.store ∧ φ ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ.store x.x.img xi.img ∧
    x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat

/-- What every ARM cut carries: the registers of the prologue, the contract's facts at the entry state (no call
has been made yet when an arm is entered), and the views of the two handles. -/
def DsArm (n : Nat) (x : KArgs V HHD) (t s : MachineData) (va vb : NodeE) : Prop :=
  DsRegs V x t s ∧ DsState V K n x t x.σ x.x x.φ ∧
    x.σ.store.viewE? x.a.a = some va ∧ x.σ.store.viewE? x.a.b = some vb

/-! ## The cut table -/

/-- **The cut table of `defeq_stuck`** at rank `n`, entry ghost `x`, caller frame `R`, return address `ra`, entry
state `t`. -/
def cuts (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab := Cut.lab V
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (armC V K M3c.defeqStuckHF2 n).args x s ∧
        (armC V K M3c.defeqStuckHF2 n).acc x s ∧ (armC V K M3c.defeqStuckHF2 n).args x t
    | .fvar va vb => fun s => DsArm V K n x t s va vb ∧ tagOf (.e va) = 2 ∧ tagOf (.e vb) ≠ 6 ∧
        s.regs.rcx.toBitVec.toNat = tagOf (.e vb)
    | .const va vb => fun s => DsArm V K n x t s va vb ∧ tagOf (.e va) = 4 ∧ tagOf (.e vb) ≠ 6 ∧
        s.regs.rcx.toBitVec.toNat = tagOf (.e vb)
    | .appApp va vb => fun s => DsArm V K n x t s va vb ∧ tagOf (.e va) = 5 ∧ tagOf (.e vb) = 5 ∧
        s.regs.rdi.toBitVec.toNat = x.a.a ∧ s.regs.rsi.toBitVec.toNat = x.a.b ∧ s.regs.rdx.toBitVec.toNat = x.a.d
    | .lamA va vb => fun s => DsArm V K n x t s va vb ∧ tagOf (.e va) = 6
    | .lamB va vb => fun s => DsArm V K n x t s va vb ∧ tagOf (.e va) ≠ 6 ∧ tagOf (.e vb) = 6
    | .irrel σ xi φ => fun s => DsRegs V x t s ∧ DsState V K n x t σ xi φ ∧ StuckTail V K n x σ
    | .tr σ xi φ => fun s => DsRegs V x t s ∧ DsState V K n x t σ xi φ ∧ TrueTail V K n x σ
    | .ret v σ xi φ => fun s => DsRegs V x t s ∧ DsState V K n x t σ xi φ ∧ RetTail V K n x v σ ∧
        s.regs.rax.toBitVec.toNat = v.toNat
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .fvar .. | .const .. | .appApp .. | .lamA .. | .lamB .. =>
        fun s => fun m => ∃ w0, SepProp.Satisfies
          (DsMem V x R ra t s.regs.rsp.toBitVec x.x x.φ w0) m
    | .irrel σ xi φ | .tr σ xi φ => fun s => fun m => ∃ w0, SepProp.Satisfies
        (DsMem V x R ra t s.regs.rsp.toBitVec xi φ w0) m
    | .ret _ σ xi φ => fun s => fun m => ∃ w0, SepProp.Satisfies
        (DsMem V x R ra t s.regs.rsp.toBitVec xi φ w0) m
  meas := fun i _ => Cut.meas V i

/-! ## The return -/

omit [XHost] in
theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
        (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 40) h, show (40 : Nat) = 8 + 32 from rfl,
    memRegion_split _ 8 32 (by decide), show (32 : Nat) = 8 + 24 from rfl,
    memRegion_split _ 8 24 (by decide), show (24 : Nat) = 8 + 16 from rfl,
    memRegion_split _ 8 16 (by decide), show (16 : Nat) = 8 + 8 from rfl,
    memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + 32) = r - 40#64 := rfl
  have e2 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r.toNat - (8 + 32) - lo.toNat = (r - 40#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5, e6, show r - BitVec.ofNat 64 (8 + 24) = r - 32#64 from rfl,
    show r - BitVec.ofNat 64 (8 + 16) = r - 24#64 from rfl,
    show r - BitVec.ofNat 64 (8 + 8) = r - 16#64 from rfl,
    sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc]

theorem ds_ret {n : Nat} {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t s st : MachineData}
    {v : Bool} {σ : RState} {xi : KImg V} {φ : Nat} {w0 : BitVec 64}
    (hpre : DsRegs V x t s) (hst : DsState V K n x t σ xi φ) (hM : RetTail V K n x v σ)
    (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hm : st.dmem ⊨ DsMem V x R ra t s.regs.rsp.toBitVec xi φ w0) :
    (armC V K M3c.defeqStuckHF2 n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  obtain ⟨hsp, -, -, -, -, -, -, -, -⟩ := hpre
  obtain ⟨-, -, hrep, hgeo, hext, hφ, hext_pk, hroom⟩ := hst
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret V v σ xi φ hrsp hdf hsaved hkept ⟨hM, hrax, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  have hlo : x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat := by
    unfold cStackSlack at hroom; lia
  rw [frame5 hlo]
  have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 := hsp
  have hm' := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono_left (pointsTo64_memRegion _ _))))))) hm
  simp only [DsMem, KnotWords, LimitCell, FuelCell, TowerCell, sigHHDB, emp_sepConj] at hm' ⊢
  rw [hsp'] at hm'
  rw [show t.regs.rsp.toBitVec - 40#64 + 8#64 = t.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 40#64 + 16#64 = t.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 40#64 + 24#64 = t.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 40#64 + 32#64 = t.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm'
  xsep hm'

end ConLecheX86.F2.Prove.F7.DefeqStuck
