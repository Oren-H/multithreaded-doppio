import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1)
open ConLecheX86.Prove.F1.Decl (quotCode)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F9.PinsB.QuotPreds
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsB ConLecheX86.Prove.F9.PinsB.QuotPreds

def b0 : Program := ⸨prog|
quot_preds_ok:
  cmpq $4, %rdi
  ja cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movl 8192(%r14), %edi
  callq env_find
  xorl %ebp, %ebp
  testq %rax, %rax
  setne %bpl
  movl 8236(%r14), %edi
  callq env_find
  xorl %r12d, %r12d
  testq %rax, %rax
  setne %r12b
  movl 8240(%r14), %edi
  callq env_find
  xorl %ecx, %ecx
  testq %rax, %rax
  setne %cl
  movl %ecx, %eax
  testq %rbx, %rbx
  je quot_preds_ok__type
  cmpq $1, %rbx
  je quot_preds_ok__ctor
  cmpq $3, %rbx
  je quot_preds_ok__ind
  andl %ebp, %eax
  andl %r12d, %eax
  jmp quot_preds_ok__out⸩

def b1 : Program := ⸨prog|
quot_preds_ok__type:
  movl %ebp, %eax
  jmp quot_preds_ok__out⸩

def b2 : Program := ⸨prog|
quot_preds_ok__ctor:
  movl %r12d, %eax
  jmp quot_preds_ok__out⸩

def b3 : Program := ⸨prog|
quot_preds_ok__ind:
  andl %r12d, %eax⸩

def b4 : Program := ⸨prog|
quot_preds_ok__out:
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

variable [XHost]

/-- The signature: `rdi` = the kind's code; 32 bytes of stack (three pushes and `env_find`'s return cell). -/
def sig : PSig QuotKind where
  regs _ k t := t.regs.rdi.toBitVec.toNat = quotCode k
  need := 32

/-- **The contract of `quot_preds_ok`**: `rax` = `quotPredsOkH st V k` (1 or 0). -/
def quotPredsC : Contract (CArgs QuotKind) := pC sig (fun x k => some (quotPredsOkH x.st x.V k))

inductive Cut | entry

def cuts (x : CArgs QuotKind) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "quot_preds_ok"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ quotPredsC.args x s ∧ quotPredsC.acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (quotPredsC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

/-- The contract's `pre`, unfolded (the memory of the entry; the goal's post stays folded). -/
theorem qp_pre (x : CArgs QuotKind) (t : MachineData) :
    quotPredsC.pre x t = (StoreCells2 x.x.B x.x.S x.x.img ∗ EnvCells x.x.S x.x.e ∗ FuelCell x.x.S x.x.f ∗
      LimitCell x.x.S x.x.lim ∗ X86WP.Heap.pointsToWords32 (x.x.S + 8192#64) x.x.hs) ∗ emp ∗
      memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat) := rfl

omit [XHost] in
/-- The frame of three pushes and a return cell, given back to the stack area. -/
theorem frame_close (lo r : BitVec 64) (h : lo.toNat + 32 ≤ r.toNat) (v1 v2 v3 : BitVec 64) :
    ((r - 24#64) ↦₆₄ v1) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 8#64) ↦₆₄ v3) ∗ memRegion (r - 32#64) 8 ∗
      memRegion lo ((r - 32#64).toNat - lo.toNat) ⊢ memRegion lo (r.toNat - lo.toNat) := by
  rw [stack_split lo r 32 h, region32]
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (pointsTo64_memRegion _ _)))) ?_
  xent

/-- **A return** of `quot_preds_ok`: the model's answer in `rax`, the cells (fuel `f' ≤ f`), the frame given back. -/
theorem qp_ret {x : CArgs QuotKind} {R : SepProp} {ra : Int64} {t st : MachineData} {f' : Nat}
    (hf : f' ≤ x.x.f) (hlo : x.x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = if quotPredsOkH x.x.st x.x.V x.a then 1#64 else 0#64)
    {v1 v2 v3 : BitVec 64}
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((((t.regs.rsp.toBitVec - 24#64) ↦₆₄ v1) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ v2) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ v3) ∗
      memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
      memRegion x.x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.x.lo.toNat)) ∗ PCells x.x f' ∗ R)) :
    quotPredsC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨_, rfl, hres⟩⟩
  apply sysv_ret_mem (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 0 = t.regs.rsp.toBitVec by simp, memRegion_zero, emp_sepConj]
  simp only [quotPredsC, pC, sig, MachineData.noMem]
  have hm2 : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      ((PCells x.x f' ∗ emp ∗ memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat)) ∗ R) := by
    have h3 := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (frame_close _ _ hlo v1 v2 v3))) hm
    simp only [PCells] at h3 ⊢
    xsep h3
  refine Satisfies.mono ?_ hm2
  refine sepConj_mono_right (sepConj_mono_left ?_)
  refine entails_trans ?_ (sepExists_intro f')
  exact pure_intro hf

set_option maxRecDepth 2000 in
set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (hF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (x : CArgs QuotKind) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (quotPredsC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, hdi, hrep, hneed⟩, ⟨⟨hsacc, heacc, hhacc⟩, -, hsa⟩⟩ := hpre
  simp only [quotPredsC, pC, sig, MachineData.noMem] at hneed hdi
  rw [qp_pre]
  have hlen : x.x.hs.length = 4096 := hrep.pins.1
  rw [← hsp]
  rw [stack_split x.x.lo s.regs.rsp.toBitVec 32 (by lia), region32]
  have hst : StackAt 32 s.regs.rsp.toBitVec := hsa.guard (by lia)
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  have hk4 : quotCode x.a ≤ 4 := by cases x.a <;> decide
  obtain ⟨hrd32, hwr32⟩ := hst
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwr32.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hwr32.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := hwr32.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw32 : WrOK (s.regs.rsp.toBitVec - 32#64) 8 := hwr32.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  rw [hlen] at hhacc
  rw [← h14] at hhacc
  have hrE : RdOK (s.regs.r14.toBitVec + 8192#64) 4 := by
    have := hhacc.sub 0 4 (by lia); simpa using this
  have hrQ : RdOK (s.regs.r14.toBitVec + 8236#64) 4 := by
    have := hhacc.sub 44 4 (by lia)
    rwa [show s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 44 = s.regs.r14.toBitVec + 8236#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hrM : RdOK (s.regs.r14.toBitVec + 8240#64) 4 := by
    have := hhacc.sub 48 4 (by lia)
    rwa [show s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 48 = s.regs.r14.toBitVec + 8240#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hrep0 := hrep
  obtain ⟨himg, henv, hokv, hpins, hfuel, -⟩ := hrep0
  have hdE := pins_wk hpins .eqName
  have hdQ := pins_wk hpins .quotName
  have hdM := pins_wk hpins .quotMkName
  simp only [WkN.idx, WkN.name] at hdE hdQ hdM
  rw [← h14, ← h15]
  xrun hk
  ·
    rename_i hja
    exfalso
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hja
    lia
  xcallHe hF with (⟨x.x.st, x.x.V, x.x.img, x.x.e, (x.x.hs.getD 0 0#32).toNat, 0, x.x.f⟩ : ConLecheX86.F2.Prove.Env.FindArgs) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Env.envFindC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), memRegion_zero]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    refine ⟨⟨himg, henv, node_of_decodeN hdE, ?_⟩, hfuel⟩
    simp only [callEntry, MachineData.noMem, Reg64s.set64, Reg64s.get64, afterCall, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := (x.x.hs.getD 0 0#32).isLt; lia)
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Env.envFindC, callEntry, MachineData.noMem, Reg64s.set64, Reg64s.get64, afterCall]
    rw [h14, h15]; exact ⟨hsacc, heacc⟩
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8)
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    refine ⟨?_, ?_⟩ <;> simp only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero, Nat.zero_add]
    · exact RdOK.of_wr hw32
    · exact hw32
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
    intro s1 hres1
    simp only [ConLecheX86.F2.Prove.Env.envFindC]
    refine wpS_open1 (fun f1 hf1 => ?_)
    have hz1 := ConLecheX86.F2.Prove.F9.PinsB.find_rax henv hres1.1
    have hb1 : (!(s1.regs.rax.toBitVec == 0#64)) = (ConLecheX86.Model.findN x.x.st x.x.V eqName).isSome := by
      rw [← findV_isSome_findN hokv hdE]; exact setnz_of hz1
    xrun hk
    xcallHe hF with (⟨x.x.st, x.x.V, x.x.img, x.x.e, (x.x.hs.getD 11 0#32).toNat, 0, f1⟩ : ConLecheX86.F2.Prove.Env.FindArgs) (frame := F2)
    case hd => decide
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Env.envFindC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), memRegion_zero]
      xnormt
      xent
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs =>
      refine ⟨⟨himg, henv, node_of_decodeN hdQ, ?_⟩, (by show f1 < 2 ^ 64; lia)⟩
      simp only [callEntry, MachineData.noMem, Reg64s.set64, Reg64s.get64, afterCall, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by have := (x.x.hs.getD 11 0#32).isLt; lia)
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Env.envFindC, callEntry, MachineData.noMem, Reg64s.set64, Reg64s.get64, afterCall]
      rw [h14, h15]; exact ⟨hsacc, heacc⟩
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8)
      rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      refine ⟨?_, ?_⟩ <;> simp only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero, Nat.zero_add]
      · exact RdOK.of_wr hw32
      · exact hw32
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
    case hret =>
      intro s2 hres2
      simp only [ConLecheX86.F2.Prove.Env.envFindC]
      refine wpS_open1 (fun f2 hf2 => ?_)
      have hz2 := ConLecheX86.F2.Prove.F9.PinsB.find_rax henv hres2.1
      have hb2 : (!(s2.regs.rax.toBitVec == 0#64)) = (ConLecheX86.Model.findN x.x.st x.x.V quotName).isSome := by
        rw [← findV_isSome_findN hokv hdQ]; exact setnz_of hz2
      xrun hk
      xcallHe hF with (⟨x.x.st, x.x.V, x.x.img, x.x.e, (x.x.hs.getD 12 0#32).toNat, 0, f2⟩ : ConLecheX86.F2.Prove.Env.FindArgs) (frame := F3)
      case hd => decide
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Env.envFindC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), memRegion_zero]
        xnormt
        xent
      case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => rfl
      case hargs =>
        refine ⟨⟨himg, henv, node_of_decodeN hdM, ?_⟩, (by show f2 < 2 ^ 64; lia)⟩
        simp only [callEntry, MachineData.noMem, Reg64s.set64, Reg64s.get64, afterCall, BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt (by have := (x.x.hs.getD 12 0#32).isLt; lia)
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Env.envFindC, callEntry, MachineData.noMem, Reg64s.set64, Reg64s.get64, afterCall]
        rw [h14, h15]; exact ⟨hsacc, heacc⟩
      case hstk =>
        show StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8)
        rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        refine ⟨?_, ?_⟩ <;> simp only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero, Nat.zero_add]
        · exact RdOK.of_wr hw32
        · exact hw32
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
      case hret =>
        intro s3 hres3
        simp only [ConLecheX86.F2.Prove.Env.envFindC]
        refine wpS_open1 (fun f3 hf3 => ?_)
        have hz3 := ConLecheX86.F2.Prove.F9.PinsB.find_rax henv hres3.1
        have hb3 : (!(s3.regs.rax.toBitVec == 0#64)) = (ConLecheX86.Model.findN x.x.st x.x.V quotMkName).isSome := by
          rw [← findV_isSome_findN hokv hdM]; exact setnz_of hz3
        xrun hk
        all_goals
          xend
          rw [hsp, h14, h15] at hm
          refine qp_ret (f' := f3) (v1 := s.regs.r12.toBitVec) (v2 := s.regs.rbp.toBitVec)
            (v3 := s.regs.rbx.toBitVec) (by lia) (by rw [← hsp]; exact hneed)
            (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept ?_ (by simp only [PCells, HCells]; xsep hm)
          simp only [beq_eq_false_iff_ne, ne_eq] at *
          simp only [quotPredsOkH, ← hb1, ← hb2, ← hb3]
          generalize (!(s1.regs.rax.toBitVec == 0#64)) = b1
          generalize (!(s2.regs.rax.toBitVec == 0#64)) = b2
          generalize (!(s3.regs.rax.toBitVec == 0#64)) = b3
          rcases hq : x.a <;> simp only [hq, quotCode] at hdi ⊢ <;>
            first
              | (exfalso; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
              | (cases b1 <;> cases b2 <;> cases b3 <;> decide)

/-- **`quot_preds_ok` meets `quotPredsC`** (`rax` = M4a's `quotPredsOkH st V k`) on every host that holds its code at
any placement `k`, relative to `env_find`'s contract. -/
theorem quotPreds_meets_code {k : Nat} (hk : XInfixAt code k)
    (hF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) :
    quotPredsC.Meets 0 (Kraken.Labels.label! "quot_preds_ok") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk hF x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F9.PinsB.QuotPreds
