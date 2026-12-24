import ConLecheX86.F2.Prove.F9.Sg.LoopCode

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Model.StrGate

namespace ConLecheX86.F2.Prove.F9.Sg.Loop

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

variable [XHost] {A : ArmsIR}

/-- The memory of a `wpS` goal, weakened. -/
theorem wpS_weak {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (h : P ⊢ P') (hw : wpS p Q E s (Satisfies P')) : wpS p Q E s (Satisfies P) :=
  fun m hm => hw m (Satisfies.mono h hm)

/-- A value with a fact, opened at the head of the memory. -/
theorem wpS_exp {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {φ : α → Prop} {C : α → SepProp} {F : SepProp} (h : ∀ a, φ a → wpS p Q E s (Satisfies (C a ∗ F))) :
    wpS p Q E s (Satisfies ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) := by
  rintro m ⟨hp, hh, hk⟩
  simp only [sepExists_sepConj] at hh
  obtain ⟨a, hh⟩ := hh
  dsimp only at hh
  rw [sepConj_assoc, pure_sepConj] at hh
  exact h a hh.1 m ⟨hp, hh.2, hk⟩

set_option maxHeartbeats 2000000 in
theorem r_entry {T : Tables2} {W : BitVec 64} {k : Nat} (hk : XInfixAt code k) (x : AArgsR A LoopA) (R : SepProp)
    (ra : Int64) (t : MachineData) (hargs : (loopA A x.S).args x t.noMem) (hacc : (loopA A x.S).acc x t.noMem) :
    (cuts A T W x R ra t).Region ((loopA A x.S).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨rfl, hdf, hal⟩ := hpre
  obtain ⟨h14t, h15t, ⟨-, hdi, -⟩, hlo0, hneed⟩ := hargs
  obtain ⟨-, -, hsa⟩ := hacc
  change s.regs.rdi.toBitVec = x.a.T at hdi
  change StackArea x.lo s.regs.rsp.toBitVec at hsa
  change x.lo.toNat + 1536 ≤ s.regs.rsp.toBitVec.toNat at hneed
  have hrt := s.regs.rsp.toBitVec.isLt
  have hroom : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hsw : WrOK (s.regs.rsp.toBitVec - 40#64) 48 := by
    refine hsa.2.2.within ?_
    have h1 : (s.regs.rsp.toBitVec - 40#64 - x.lo).toNat = s.regs.rsp.toBitVec.toNat - 40 - x.lo.toNat := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    lia
  rw [show (loopA A x.S).pre x s.noMem = ((ACellsR A x.S x.B x.d x.σ x.g ∗ (TaskCells x.a.T x.S x.a.k ∗
    memRegion (x.a.T + 32#64) 64)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) from rfl,
    stk_layout x.lo _ hroom]
  refine wpS_weak (P' := (∃∗ ws : List (BitVec 64), ⌜ws.length = 8⌝ ∗ ((x.a.T + 32#64) ↦₆₄* ws)) ∗ ?Fr) ?_
    (wpS_exp (fun spw hspw => ?_))
  case Fr =>
    exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((ACellsR A x.S x.B x.d x.σ x.g ∗ TaskCells x.a.T x.S x.a.k) ∗
        (memRegion x.lo ((s.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat) ∗ memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗
          memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗
          memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8)) ∗ R)
  · refine entails_trans ?_ (sepConj_mono_left (region_w64 (x.a.T + 32#64) 8 (by lia)))
    exact Entails.of_eq (by ac_rfl)
  · xrun hk
    xcut (.variant x.σ x.g 0 spw)
    · refine ⟨⟨by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), rfl, rfl, by assumption, ⟨rfl, rfl, rfl, rfl⟩, hdi⟩,
        ⟨rfl, A.grows_refl _ _, hlo0, rfl⟩, trivial, trivial, hspw, rfl⟩
    · have e0 : s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e1 : s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e2 : s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e3 : s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e4 : s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      simp only [MemC, Stk, TX, e0, e1, e2, e3, e4]
      xsep hm

end

end ConLecheX86.F2.Prove.F9.Sg.Loop
