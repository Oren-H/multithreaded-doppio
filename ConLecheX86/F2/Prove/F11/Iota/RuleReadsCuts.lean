import ConLecheX86.F2.Prove.F11.Iota.RuleReadsC
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.Prove.F11.Iota.Code
import X86WP.Loop.Tactic
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Heap.Store
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.RuleReadsForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7 ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F11.Iota.RuleReads
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

/-! ## Memory lemmas -/

theorem split8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 8) h]
  have e : r.toNat - 8 - lo.toNat = (r - 8#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e]

/-- The frame of `ib_rule_reads`: nine cells of 8 bytes below `r` (the entry's `rsp`). -/
theorem frame9 {lo r : BitVec 64} (h : lo.toNat + 72 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 32#64) 8 ∗
      memRegion (r - 40#64) 8 ∗ memRegion (r - 48#64) 8 ∗ memRegion (r - 56#64) 8 ∗ memRegion (r - 64#64) 8 ∗
      memRegion (r - 72#64) 8 ∗ memRegion lo ((r - 72#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have t : ∀ k : Nat, k ≤ 64 → (r - BitVec.ofNat 64 k).toNat = r.toNat - k := by
    intro k hk; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have s1 := split8 (lo := lo) (r := r) (by lia)
  have s2 := split8 (lo := lo) (r := r - 8#64) (by rw [t 8 (by lia)]; lia)
  have s3 := split8 (lo := lo) (r := r - 16#64) (by rw [t 16 (by lia)]; lia)
  have s4 := split8 (lo := lo) (r := r - 24#64) (by rw [t 24 (by lia)]; lia)
  have s5 := split8 (lo := lo) (r := r - 32#64) (by rw [t 32 (by lia)]; lia)
  have s6 := split8 (lo := lo) (r := r - 40#64) (by rw [t 40 (by lia)]; lia)
  have s7 := split8 (lo := lo) (r := r - 48#64) (by rw [t 48 (by lia)]; lia)
  have s8 := split8 (lo := lo) (r := r - 56#64) (by rw [t 56 (by lia)]; lia)
  have s9 := split8 (lo := lo) (r := r - 64#64) (by rw [t 64 (by lia)]; lia)
  rw [show r - 8#64 - 8#64 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at s2
  rw [show r - 16#64 - 8#64 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at s3
  rw [show r - 24#64 - 8#64 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at s4
  rw [show r - 32#64 - 8#64 = r - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at s5
  rw [show r - 40#64 - 8#64 = r - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at s6
  rw [show r - 48#64 - 8#64 = r - 56#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at s7
  rw [show r - 56#64 - 8#64 = r - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at s8
  rw [show r - 64#64 - 8#64 = r - 72#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at s9
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9]

/-- A CREC area of the image, out of `EnvCells`. -/
theorem envCells_area {e : EnvImg} {cb : BitVec 64} {ws : List (BitVec 64)} {lim : Nat} (h : Area e cb ws lim)
    (S : BitVec 64) : ∃ G, EnvCells S e = (cb ↦₆₄* ws) ∗ G := by
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
  · refine ⟨((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws), ?_⟩
    simp only [EnvCells]
    simp only [sepConj_assoc, sepConj_comm, sepConj_left_comm]
  · refine ⟨((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws), ?_⟩
    simp only [EnvCells]
    simp only [sepConj_assoc, sepConj_comm, sepConj_left_comm]

/-! ## The cut table -/

variable [XHost] (T : TierI) (L : F2.Prove.F11.Leaf.EnvLink T.V)

inductive Cut
  | entry
  | nidx (rla : BitVec 64) (r0 : IotaRec)

/-- The memory inside the call (`rsp` = the entry's `rsp - 72`): the return address, the four saved registers, the
locals (`0(%rsp)` = the room's top at the entry), the reduction state's cells, the room, the segment, the area. -/
def FrameMem (x : IArgs T RR) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8 ∗
    memRegion (t.regs.rsp.toBitVec - 48#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 56#64) 8 ∗
    memRegion (t.regs.rsp.toBitVec - 64#64) 8 ∗ ((t.regs.rsp.toBitVec - 72#64) ↦₆₄ x.rt) ∗
    ((KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ false ∗ IbRoom x.S x.rb x.rt x.rl ∗ (x.a.base ↦₆₄* x.a.ws) ∗
      memRegion x.lo ((t.regs.rsp.toBitVec - 72#64).toNat - x.lo.toNat)) ∗ R)

def NArgs (nd : Nat) (x : IArgs T RR) (r0 : IotaRec) (t : MachineData) : Prop :=
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ (∃ v, x.σ.store.node? x.a.rl.ctor = some (.n v)) ∧
    x.a.R ≠ 0 ∧ IotaRecIn x.a.base x.a.ws x.a.R r0 ∧ r0.us < 2 ^ 32 ∧
    KRep T.V x.fe x.x x.σ ∧ x.φ ≤ fuelTop ∧
    x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat ∧ IbRoomOK x.rb x.rt x.rl

def cuts (nd : Nat) (x : IArgs T RR) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_rule_reads" | .nidx .. => "ib_rule_reads__nidx"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ruleReadsK T L nd).args x s ∧ (ruleReadsK T L nd).acc x s
    | .nidx rla r0 => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72#64 ∧ s.df = false ∧ Kept t s ∧
        s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
        s.regs.rbx.toBitVec = x.a.r ∧ s.regs.rbp.toBitVec = x.a.rb ∧ s.regs.r12.toBitVec.toNat = x.a.R ∧
        s.regs.r13.toBitVec = rla ∧ s.regs.rdi.toBitVec.toNat = x.a.R ∧
        s.regs.rsi.toBitVec.toNat = IR.rP x.a.ci ∧ s.regs.rdx.toBitVec.toNat = IR.mI x.a.ci - IR.rP x.a.ci ∧
        s.regs.rcx.toBitVec.toNat = x.a.i ∧
        t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ NArgs T nd x r0 t ∧ (ruleReadsK T L nd).acc x t ∧
        x.a.rr = some r0 ∧ RuleSlot (L.img x.x.env) x.a.r x.a.rb x.a.ci x.a.i x.a.rl rla
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ false ∗ IbRoom x.S x.rb x.rt x.rl ∗
          (x.a.base ↦₆₄* x.a.ws) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .nidx .. => fun _ => SepProp.Satisfies (FrameMem T x R ra t)
  meas
    | .entry => fun _ => 1
    | .nidx .. => fun _ => 0

end ConLecheX86.F2.Prove.F11.Iota.RuleReads
