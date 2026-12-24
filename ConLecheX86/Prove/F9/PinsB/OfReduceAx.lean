import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86.Prove.F9.PinsB.Forms
import ConLecheX86.Prove.F9.PinsB.TrustCompiler

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F9.Pin ConLecheX86.Prove.F9.PinCrec
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1 exit_tail)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.Prove.F9.PinsB.OfReduceAx

open CrecV

theorem pins_reduce : cvG gH 1376 = some boolCvA ∧ cvG gH 1408 = some (reduceOpCvA reduceNatName) ∧
    cvG gH 1440 = some (reduceOpCvA reduceBoolName) ∧ cvG gH 1472 = some ofReduceNatA ∧
    cvG gH 1504 = some ofReduceBoolA := by
  decide +kernel

/-- `Nat`'s pin record (slot 224 = record 3, R0 `BI_PIN_NAT` 9088): the head of the pinned `Nat` block. -/
theorem pin_nat : cvG gH 224 = some natA.toConstantVal :=
  cvG_of_recG (recsG_get gH_basis.2.1 (j := 0) (c := natA) rfl)

/-! ## The code -/

def b0 : Program := ⸨prog|
of_reduce_ax_ok:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq %rdx, %r12
  movl 8192(%r14), %edi
  callq env_find
  testq %rax, %rax
  je of_reduce_ax_ok__no
  cmpl 8428(%r14), %ebx
  je of_reduce_ax_ok__nat
  leaq 14208(%r14), %r13
  movl 8360(%r14), %edi
  leaq 13696(%r14), %rsi
  movl $4, %edx
  xorl %ecx, %ecx
  callq pin_crec_ok
  testl %eax, %eax
  je of_reduce_ax_ok__no
  movl 8424(%r14), %edi
  leaq 13952(%r14), %rsi
  jmp of_reduce_ax_ok__stored⸩

def b1 : Program := ⸨prog|
of_reduce_ax_ok__nat:
  leaq 14080(%r14), %r13
  movl 8204(%r14), %edi
  leaq 9088(%r14), %rsi
  movl $4, %edx
  xorl %ecx, %ecx
  callq pin_crec_ok
  testl %eax, %eax
  je of_reduce_ax_ok__no
  movl 8420(%r14), %edi
  leaq 13824(%r14), %rsi⸩

def b2 : Program := ⸨prog|
of_reduce_ax_ok__stored:
  movl $1, %edx
  xorl %ecx, %ecx
  callq pin_crec_ok
  testl %eax, %eax
  je of_reduce_ax_ok__no
  movq %rbx, %rdi
  movq %rbp, %rsi
  movq %r12, %rdx
  movq %r13, %rcx
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  jmp pin_cv_ok⸩

def b3 : Program := ⸨prog|
of_reduce_ax_ok__no:
  xorl %eax, %eax
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

/-! ## The model on the two sides of the name test -/

theorem model_nat {st : Store} {V : EnvV} {cv : CValH} (h : st.pinEqN cv.name ofReduceNatName = true) :
    ofReduceAxOkH st V cv = ((findN st V eqName).isSome && indPinH st (findN st V natName) natA.toConstantVal &&
      axPinH st (findN st V reduceNatName) (reduceOpCvA reduceNatName) && matchesPinH st cv ofReduceNatA) := by
  simp only [ofReduceAxOkH, h, ↓reduceIte, reduceElemOkH, reduceStoredOkH]

/-- The model on every other record (the model's `else`: the Bool case). -/
theorem model_bool {st : Store} {V : EnvV} {cv : CValH} (h : st.pinEqN cv.name ofReduceNatName = false) :
    ofReduceAxOkH st V cv = ((findN st V eqName).isSome && indPinH st (findN st V boolName) boolCvA &&
      axPinH st (findN st V reduceBoolName) (reduceOpCvA reduceBoolName) && matchesPinH st cv ofReduceBoolA) := by
  have hne : (reduceBoolName = reduceNatName) = False := by
    apply propext; constructor
    · intro he; exact absurd he (by decide)
    · intro f; exact f.elim
  simp only [ofReduceAxOkH, h, Bool.false_eq_true, ↓reduceIte, reduceElemOkH, reduceStoredOkH, hne]

theorem isNat_iff {st : Store} {cv : CValH} {v : ConstantVal} {c : Handle} (hwf : st.WF)
    (hv : st.decCV cv = some v) (hc : st.decodeN c = some ofReduceNatName) :
    st.pinEqN cv.name ofReduceNatName = true ↔ cv.name = c := by
  have hn := (decCV_iff.mp hv).1
  rw [pinEqN_eq hn, beq_iff_eq]
  constructor
  · intro h; rw [h] at hn; exact decodeN_inj hwf hn hc
  · intro h; rw [h] at hn; exact Option.some.inj (hn.symm.trans hc)

/-- A register holding a u32 number, compared as `eax`-wide. -/
theorem setw32_iff {r : BitVec 64} {c : BitVec 32} (hr : r.toNat < 2 ^ 32) :
    r.setWidth 32 = c ↔ r.toNat = c.toNat := by
  rw [BitVec.toNat_eq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hr]

/-! ## The stack frame: four pushes, a pad of 8 bytes, a call's return cell -/

/-- Six 8-byte cells below `r` as one 48-byte region. -/
theorem region48 (r : BitVec 64) :
    memRegion (r - BitVec.ofNat 64 48) 48 = memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
      (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
        memRegion (r - 8#64) 8)))) := by
  rw [show (48 : Nat) = 8 + 40 from rfl, memRegion_split _ 8 40 (by decide),
    show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + (8 + 8))))) = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + (8 + 8))))) + BitVec.ofNat 64 8 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + (8 + 8))))) + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 =
      r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + (8 + 8))))) + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 +
      BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + (8 + 8))))) + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 +
      BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + (8 + 8))))) + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 +
      BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e6, e5, e4, e3, e2, e1]

/-- The frame of four pushes, the pad and a return cell, given back to the stack area. -/
theorem frame_close48 (lo r : BitVec 64) (h : lo.toNat + 48 ≤ r.toNat) (v1 v2 v3 v4 : BitVec 64) :
    ((r - 32#64) ↦₆₄ v4) ∗ ((r - 24#64) ↦₆₄ v3) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 8#64) ↦₆₄ v1) ∗
      memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 8 ∗
      memRegion lo ((r - 48#64).toNat - lo.toNat) ⊢ memRegion lo (r.toNat - lo.toNat) := by
  rw [stack_split lo r 48 h, region48]
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))) ?_
  xent

variable [XHost]

inductive Cut | entry

/-- An H slot `i < 4096` may be read (4 bytes at `S + 8192 + 4 i`). -/
theorem hslot {r : BitVec 64} (h : RdOK (r + 8192#64) (4 * 4096)) (i : Nat) (hi : i < 4096) :
    RdOK (r + BitVec.ofNat 64 (8192 + 4 * i)) 4 := by
  have := h.sub (4 * i) 4 (by lia)
  rwa [show r + 8192#64 + BitVec.ofNat 64 (4 * i) = r + BitVec.ofNat 64 (8192 + 4 * i) by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]] at this

end ConLecheX86.Prove.F9.PinsB.OfReduceAx
