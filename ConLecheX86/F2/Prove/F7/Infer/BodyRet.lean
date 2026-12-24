import ConLecheX86.F2.Prove.F7.Infer.Frame
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Infer.Body
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

/-! ## The frame relative to the body's stack pointer `b = t.rsp - 88` -/

/-- The frame of `infer_body` at the body's `rsp = b`: the return cell at `b + 88`, the saved `rbx rbp r12 r13` at
`b + 80 .. b + 56`, the 56 bytes of locals at `b`. -/
def bret_FrameS (ra : Int64) (t : MachineData) (b : BitVec 64) : SepProp :=
  ((b + 88#64) ↦₆₄ ra.toBitVec) ∗ ((b + 80#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 72#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 64#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 56#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion b 56

theorem bret_frame_rel {ra : Int64} {t : MachineData} {b : BitVec 64} (hb : t.regs.rsp.toBitVec = b + 88#64) :
    BFrame ra t = bret_FrameS ra t b := by
  have e1 : b + 88#64 - 8#64 = b + 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 88#64 - 16#64 = b + 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 88#64 - 24#64 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 88#64 - 32#64 = b + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 88#64 - 88#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [BFrame, bret_FrameS, hb, e1, e2, e3, e4, e5]

theorem bret_t_of_s {s t : BitVec 64} (h : s = t - 88#64) : t = s + 88#64 := by
  rw [h]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem bret_sub88 {r : BitVec 64} (h : 88 ≤ r.toNat) : (r - 88#64).toNat = r.toNat - 88 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

/-- **The stack area at `infer_body`'s frame** (`[r - 88, r)`: 56 bytes of locals, four saved words). -/
theorem bret_frame88 {lo r : BitVec 64} (h : lo.toNat + 88 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 88#64) 56 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
        memRegion lo ((r - 88#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 88) h, show (88 : Nat) = 56 + 32 from rfl, memRegion_split _ 56 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (56 + (8 + (8 + (8 + 8)))) = r - 88#64 := rfl
  have e2 : r - 88#64 + BitVec.ofNat 64 56 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r.toNat - (56 + (8 + (8 + (8 + 8)))) - lo.toNat = (r - 88#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5, e6]
  simp only [sepConj_assoc]

/-- **The memory at `infer_body`'s return** (`b` the body's `rsp`): the return cell, the four saved words and the
locals given back to the stack area, the post's parts `A B C`, the caller's frame. -/
theorem bret_mem {m : DataMem} {b lo ra v1 v2 v3 v4 : BitVec 64} {A B C R : SepProp}
    (h88 : lo.toNat + 88 ≤ (b + 88#64).toNat) (hb : b.toNat + 88 < 2 ^ 64)
    (hm : m ⊨ ((b + 88#64) ↦₆₄ ra) ∗ ((b + 80#64) ↦₆₄ v1) ∗ ((b + 72#64) ↦₆₄ v2) ∗ ((b + 64#64) ↦₆₄ v3) ∗
      ((b + 56#64) ↦₆₄ v4) ∗ memRegion b 56 ∗ memRegion lo (b.toNat - lo.toNat) ∗ A ∗ B ∗ C ∗ R) :
    m ⊨ memRegion (b + 88#64) 8 ∗ ((A ∗ B ∗ C ∗ memRegion lo ((b + 88#64).toNat - lo.toNat)) ∗ R) := by
  rw [bret_frame88 h88]
  have e1 : b + 88#64 - 8#64 = b + 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 88#64 - 16#64 = b + 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 88#64 - 24#64 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 88#64 - 32#64 = b + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 88#64 - 88#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _)))))) ?_
  xent

/-! ## The region of `infer_body__ret` -/

theorem bret_wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) :
    wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

section
variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The one cut of the epilogue: the answer, the model state, the image, the fuel. -/
inductive BRetCut (V : KView) where
  | ret (v : Handle) (σ' : RState) (x' : KImg V) (φ' : Nat)

def bret_cuts (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (BRetCut (ConLecheX86.F2.Prove.F7.KView.withEnv W)) where
  lab | .ret .. => "infer_body__ret"
  pre | .ret v σ' x' φ' => RetPre L W K n y t v σ' x' φ'
  mem | .ret _ _ x' φ' => fun _ => SepProp.Satisfies (RetMem W y R ra t x' φ')
  meas | .ret .. => fun _ => 0

theorem bret_region {k : Nat} (hk : XInfixAt InferBody.code k) (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD)
    (R : SepProp) (ra : Int64) (t : MachineData) (v : Handle) (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (φ' : Nat) :
    (bret_cuts L W K n y R ra t).Region ((bodyC L W K n).Outcome 0 y R ra t) (.ret v σ' x' φ') := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hax, hentry, hmod, hlive, hrep, hgeo, hext, hφ, hext_pk⟩ := hpre
  obtain ⟨hS14, hB15, hal, hlim, harea, hlo, -, -, -, -⟩ := hentry
  have hb := bret_t_of_s hsp
  have ht88 : 88 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 88 := by rw [hsp]; exact bret_sub88 ht88
  have h88' : y.lo.toNat + 88 ≤ (s.regs.rsp.toBitVec + 88#64).toNat := by
    rw [← hb]; unfold cStackSlack at hlo; lia
  have hb88 : s.regs.rsp.toBitVec.toNat + 88 < 2 ^ 64 := by have := harea.2.1; lia
  refine bret_wpS_ent (P' := bret_FrameS ra t s.regs.rsp.toBitVec ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x' ∗
      KnotWords y.S y.lim φ' y.e ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)) ?_ ?_
  · simp only [RetMem]
    rw [bret_frame_rel hb, ← hsp]
    exact SepProp.entails_refl _
  simp only [bret_FrameS]
  obtain ⟨hsr, hsw⟩ : StackAt 88 t.regs.rsp.toBitVec := harea.guard (by unfold cStackSlack at hlo; lia)
  rw [hb] at hsr hsw
  xrun hk
  xend
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret (ConLecheX86.F2.Prove.F7.KView.withEnv W) v σ' x' φ' ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨hmod, ⟨hax, hlive⟩, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  · show _ = t.regs.rsp.toBitVec + 8#64
    rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · rw [hb]
    refine bret_mem (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
      (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec)
      (A := KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x') (B := KnotWords y.S y.lim φ' y.e)
      (C := { regs := HFD.regs, res := resH : KSig HFD Handle }.xcells y.a)
      h88' hb88
      (SepProp.Satisfies.mono ?_ hm)
    xent

/-- **`infer_body__ret` meets its interface**: from the state an arm leaves at the label,
every run returns with `infer_body`'s outcome. -/
theorem body_ret {k : Nat} (hk : XInfixAt InferBody.code k) (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD)
    (R : SepProp) (ra : Int64) (t : MachineData) : RetGoal L W K n y R ra t := by
  intro v σ' x' φ' s hpre m hm
  exact (bret_cuts L W K n y R ra t).runs_label (fun | .ret v σ' x' φ' => bret_region L W K hk n y R ra t v σ' x' φ')
    (.ret v σ' x' φ') rfl (s := { s with dmem := m }) hpre hm

end

end ConLecheX86.F2.Prove.F7.Infer.Body
