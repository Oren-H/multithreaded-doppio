import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86Text.F9A2
import ConLecheX86.Prove.F9.PinsB.Iface
import ConLecheX86.Prove.F9.PinCrecSpec
import ConLecheX86.Prove.F9.PinCvLink
import ConLecheX86.Prove.F9.PinsB.Forms

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F9.Pin ConLecheX86.Prove.F9.PinCrec
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1 exit_tail)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.Prove.F9.PinsB.TrustCompiler

open CrecV

/-! ## The three pin records (kernel evaluation of M6's ghost run of the pinned table) -/

theorem pins_true : cvG gH 1280 = some trueCvA ∧ cvG gH 1312 = some trueIntroCvA ∧
    cvG gH 1344 = some trustCompilerA := by
  decide +kernel

/-! ## The code -/

def b0 : Program := ⸨prog|
trust_compiler_ok:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq %rdx, %r12
  movl 8408(%r14), %edi
  leaq 13312(%r14), %rsi
  movl $4, %edx
  xorl %ecx, %ecx
  callq pin_crec_ok
  testl %eax, %eax
  je trust_compiler_ok__no
  movl 8412(%r14), %edi
  leaq 13440(%r14), %rsi
  movl $5, %edx
  xorl %ecx, %ecx
  callq pin_crec_ok
  testl %eax, %eax
  je trust_compiler_ok__no
  movq %rbx, %rdi
  movq %rbp, %rsi
  movq %r12, %rdx
  leaq 13568(%r14), %rcx
  popq %r12
  popq %rbp
  popq %rbx
  jmp pin_cv_ok⸩

def b1 : Program := ⸨prog|
trust_compiler_ok__no:
  xorl %eax, %eax
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1

variable [XHost]

inductive Cut | entry

omit [XHost] in
/-- The frame of three pushes and a return cell, given back to the stack area (as `QuotPreds.frame_close`). -/
theorem frame_close (lo r : BitVec 64) (h : lo.toNat + 32 ≤ r.toNat) (v1 v2 v3 : BitVec 64) :
    ((r - 24#64) ↦₆₄ v1) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 8#64) ↦₆₄ v3) ∗ memRegion (r - 32#64) 8 ∗
      memRegion lo ((r - 32#64).toNat - lo.toNat) ⊢ memRegion lo (r.toNat - lo.toNat) := by
  rw [stack_split lo r 32 h, region32]
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (pointsTo64_memRegion _ _)))) ?_
  xent

/-- **An outcome of the tail jump to `pin_cv_ok`** is an outcome of a check of the form `pC (cvSig need) mdl`
entered in `t`: the jump state `s` keeps `rsp`, the saved registers and `Kept` of `t`; `pin_cv_ok`'s cells and the
rest `R'` give the check's post; `pin_cv_ok`'s answer is the model's `bm`. -/
theorem cv_tail_out {need : Nat} {mdl : PArgs → CvA → Option Bool} {x : CArgs CvA} {R : SepProp} {ra : Int64}
    {t s : MachineData} {xc : PinCv.Args} {R' : SepProp} {st : MachineState} {bm : Bool}
    (h : PinCv.pinCvC.Outcome 0 xc R' ra s st) (hbm : mdl x.x x.a = some bm)
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s)
    (hent : PinCv.pinCvC.post xc s.noMem st.data.noMem ∗ R' ⊢
      (pC (cvSig need) mdl).post x t.noMem st.data.noMem ∗ R)
    (hres : (if PinCv.cvM xc s.noMem then 1#64 else 0#64) = if bm then 1#64 else 0#64) :
    (pC (cvSig need) mdl).Outcome 0 x R ra t st := by
  rcases h with ⟨hpc, ⟨hrsp1, hdf1, hsv1, hm1⟩, hkp1, hres1⟩ | ⟨he, -⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf1, ?_, ?_⟩, ?_, ⟨bm, hbm, ?_⟩⟩
    · rw [hrsp1, hsp]
    · exact ⟨hsv1.1.trans hsaved.1, hsv1.2.1.trans hsaved.2.1, hsv1.2.2.1.trans hsaved.2.2.1,
        hsv1.2.2.2.1.trans hsaved.2.2.2.1, hsv1.2.2.2.2.1.trans hsaved.2.2.2.2.1,
        hsv1.2.2.2.2.2.trans hsaved.2.2.2.2.2⟩
    · rw [← hsp]
      exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
        (fun _ h' => SepProp.Satisfies.mono hent h') h) hm1
    · exact ⟨hkp1.1.trans hkept.1, hkp1.2.1.trans hkept.2.1, hkp1.2.2.1.trans hkept.2.2.1,
        hkp1.2.2.2.trans hkept.2.2.2⟩
    · show st.data.regs.rax.toBitVec = _
      rw [hres1.1, hres]
  · exact he.elim

/-- **`pin_cv_ok`'s post and the rest are the check's post** (fuel `f' ≤ f`; the right side is the post of
`pC (cvSig need) mdl` at an entry with stack pointer `r`). -/
theorem cv_post_ent {x : CArgs CvA} {R : SepProp} {r : BitVec 64} {t1 st1 : MachineData} {xc : PinCv.Args} {f' : Nat}
    (hf : f' ≤ x.x.f)
    (hb : xc.hb = x.x.S + 8192#64) (hs : xc.hs = x.x.hs) (hlb : xc.lb = x.a.L.lb) (hlw : xc.lw = x.a.L.lw) :
    PinCv.pinCvC.post xc t1 st1 ∗
      ((StoreCells x.x.B x.x.S x.x.img ∗ EnvCells x.x.S x.x.e ∗ FuelCell x.x.S f' ∗ LimitCell x.x.S x.x.lim) ∗
        memRegion x.x.lo (r.toNat - x.x.lo.toNat) ∗ R) ⊢
      (∃∗ f'' : Nat, ⌜f'' ≤ x.x.f⌝ ∗ (PCells x.x f'' ∗ (x.a.L.lb ↦₆₄* x.a.L.lw) ∗
        memRegion x.x.lo (r.toNat - x.x.lo.toNat))) ∗ R := by
  show (X86WP.Heap.pointsToWords32 xc.hb xc.hs ∗ (xc.lb ↦₆₄* xc.lw)) ∗ _ ⊢ _
  rw [hb, hs, hlb, hlw]
  refine entails_trans ?_ (sepConj_mono_left (entails_trans (pure_intro hf) (sepExists_intro (P := fun f'' =>
    ⌜f'' ≤ x.x.f⌝ ∗ (PCells x.x f'' ∗ (x.a.L.lb ↦₆₄* x.a.L.lw) ∗
      memRegion x.x.lo (r.toNat - x.x.lo.toNat))) f')))
  simp only [PCells, HCells]
  xent

end ConLecheX86.Prove.F9.PinsB.TrustCompiler
