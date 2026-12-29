import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86.Prove.F9.DeclIface
import ConLecheX86.Prove.F9.DeclTbl30

/-!
# The text of `rg_decl_step`

The release's `decl_step` with the names `rg_decl_step` and `rg_decl_gate`. A program has every label once, so the
worker's copy, which lies behind the release's text, needs its own. The proof is the release's
(`ConLecheX86/Prove/F9/DeclStep.lean`), which holds for every interface, with the two names changed.
-/

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd)

open ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Decl

namespace Doppio.Par.StepR

def code : Program := ⸨prog|
rg_decl_step:
  pushq %rbx
  pushq %r12
  subq $8, %rsp
  movl %edi, %ebx
  movq 1256(%r14), %r12
  callq rg_decl_gate
  movl %ebx, %edi
  callq basis_names_ok
  testl %eax, %eax
  je cl_reject
  movq %r12, %rdi
  callq env_facts_ok
  testl %eax, %eax
  je cl_exhausted
  addq $8, %rsp
  popq %r12
  popq %rbx
  retq⸩

inductive Cut | entry

variable [XHost] (I : Iface)

/-- **The three callees' contracts**: each meets its contract in the knot's form (reservation 0: the frames lie in
the stack area of the pre). -/
structure Callees : Prop where
  gate : (gateC I).Meets 0 (Kraken.Labels.label! "rg_decl_gate")
  basis : (basisC I).Meets 0 (Kraken.Labels.label! "basis_names_ok")
  facts : (factsC I).Meets 0 (Kraken.Labels.label! "env_facts_ok")

def cuts (x : KArgs I) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "rg_decl_step"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        (stepC I).args x s ∧ (stepC I).acc x s ∧ Kraken.X64.Stack.EntryAligned s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((Cells I x.S x.B x.d x.σ x.g ∗ StackCells x.lo s.noMem) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

set_option maxHeartbeats 2000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (hc : Callees I)
    (x : KArgs I) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts I x R ra t).Region ((stepC I).Outcome 0 x R ra t) .entry := by
  xenter hk
  refine wpS_inv I (fun hinv => ?_)
  obtain ⟨hsp, hsaved, hdf, hkept, hargs, hacc, hal⟩ := hpre
  obtain ⟨h14, h15, hdi, hkn, hk32, hshape, hat, hlive, hlok, hroom, hcur⟩ := hargs
  obtain ⟨⟨hA, hwS, hwD, hwB⟩, harea⟩ := hacc
  simp only [room] at hroom
  have hr1256 : X86WP.RdOK (s.regs.r14.toBitVec + 1256#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 1256 8 (by lia))
  have hroom32 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have harea32 : StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8) := by
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact harea.below hroom32
  have hstk0 : StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8) := harea32.guard (by have := harea32.1; lia)
  have hroomG : x.lo.toNat + (4096 + 16) ≤ (s.regs.rsp.toBitVec - 24#64 - 8).toNat := by
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, BitVec.toNat_ofNat]; lia)]
    simp only [BitVec.toNat_ofNat]; lia
  have hroomC : x.lo.toNat + 4096 ≤ (s.regs.rsp.toBitVec - 24#64 - 8).toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 32) hroom32
  simp only [Cells, StackCells, I.v_top]
  rw [stack_split hroom32, frame32, ← h14]
  xrun hk
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  have hdi2 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) = BitVec.ofNat 64 x.k := rdi_low hdi hk32
  xcallHe hc.gate with x (frame := F)
  case hd => lia
  case hmem =>
    simp only [gateC, Cells, StackCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
      I.v_top]
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), ← h14]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs => exact ⟨h14, h15, hdi, hkn, hk32, hshape, hat, hlive, hlok, hroomG, hcur⟩
  case hacc => exact ⟨⟨hA, hwS, hwD, hwB⟩, harea32⟩
  case hstk => exact hstk0
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
    intro s2 _
    simp only [gateC]
    refine wpS_open1 (fun p hp => ?_)
    have hlive1 := I.live_kind _ _ _ _ _ hlive hp.grow1
    have hlive' := I.live_kind _ _ _ _ _ hlive hp.grow
    have hlok' := I.lo_grows _ _ _ _ _ hp.grow hlok
    xrun hk
    xcallHe hc.basis with ({ x with σ := p.2.1, g := p.2.2 } : KArgs I) (frame := F3)
    case hd => lia
    case hmem =>
      simp only [basisC, StackCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xnormt
      xent
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs => exact ⟨h14, h15, hdi2, hkn, hk32, hshape, hat.1, hlive', hlok', hroomC⟩
    case hacc => exact ⟨⟨hA, hwS, hwD, hwB⟩, harea32⟩
    case hstk => exact hstk0
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
    case hret =>
      intro s3 hres3
      xrun hk
      ·
        xend
        exact Or.inr ⟨giveUpAt_of GiveUp.reject h14' h15' rfl hkept, by xdrop hm⟩
      rename_i hne3
      have hbasis : I.P.basisOk p.1.1 x.r = some true := by
        simp only [beq_eq_false_iff_ne, ne_eq] at hne3
        exact I.basis_stable p.1.1 p.1.2 p.2.1 p.2.2 x.r hlive1 hp.grow2 hp.kind (hres3 hne3)
      xcallHe hc.facts with (⟨x.S, x.B, x.d, p.1.1, p.1.2, p.2.1, p.2.2, x.r, x.lo⟩ : FArgs I) (frame := F4)
      case hd => lia
      case hmem =>
        simp only [basisC, factsC, StackCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        xnormt
        xent
      case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => rfl
      case hargs =>
        refine ⟨h14, h15, ?_, hp.kind, hp.grow2, hlok', hroomC, hp.inv⟩
        show I.top s.regs.r14.toBitVec x.B x.g = _
        rw [h14, hp.top]
      case hacc => exact ⟨⟨hA, hwS, hwD, hwB⟩, harea32⟩
      case hstk => exact hstk0
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
      case hret =>
        intro s4 hres4
        xrun hk
        ·
          xend
          exact Or.inr ⟨giveUpAt_of GiveUp.exhausted h14' h15' rfl hkept, by xdrop hm⟩
        rename_i hne4
        have hfacts : I.P.factsOk p.1.1 p.2.1 x.r = true := by
          simp only [beq_eq_false_iff_ne, ne_eq] at hne4
          exact hres4 hne4
        have hstep := ConLecheX86.Model.declStep_of hp.before hp.kind hp.after hbasis hfacts
        xend
        refine Or.inl ⟨rfl, ⟨by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), rfl, hsaved, ?_⟩,
          hkept, trivial⟩
        apply sysv_ret_mem (by lia)
        simp only [stepC]
        refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_left (cells_post I (T := StackCells x.lo t.noMem) ⟨hstep, hp.grow⟩)))) ?_
        simp only [StackCells]
        rw [← hsp, stack_split hroom32, frame32, memRegion_zero]
        simp only [factsC, StackCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm
        rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm
        have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
            (sepConj_mono_left (pointsTo64_memRegion _ _)))))) hm
        xsep hm'

/-- **`rg_decl_step` meets `stepC I`** (the model's `declStep P r σ`) in the knot's form, on every host that holds its
code (at any placement `k`) and whose three callees meet their contracts (`Callees I`), for every view `I`. -/
theorem declStep_meets_code {k : Nat} (hk : XInfixAt code k) (hc : Callees I) :
    (stepC I).Meets 0 (Kraken.Labels.label! "rg_decl_step") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts I x R ra t).runs_label (fun | .entry => r_entry I hk hc x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hal⟩ hmem

section
open ConLecheX86.Prove.F9.Decl.Tbl30
open ConLecheX86.Prove.F9.ArmX (stepXC gateXC)

/-- **`rg_decl_step` in the form with the read-only table**, as the release's `declStepX_meets_code`. -/
theorem declStepX_meets_code {k : Nat} (hk : XInfixAt code k)
    (hgate : (gateXC I).Meets 0 (Kraken.Labels.label! "rg_decl_gate"))
    (hbasis : (basisC I).Meets 0 (Kraken.Labels.label! "basis_names_ok"))
    (hfacts : (factsC I).Meets 0 (Kraken.Labels.label! "env_facts_ok")) :
    (stepXC I).Meets 0 (Kraken.Labels.label! "rg_decl_step") :=
  stepXC_of_tbl I (declStep_meets_code (tblI I) hk ⟨gateC_tbl I hgate, basisC_tbl I hbasis, factsC_tbl I hfacts⟩)

end

end Doppio.Par.StepR
