import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.Prove.F7.ProjLit
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.Prove.F7.SlcLink
import ConLecheX86.Prove.F5.Spine
import X86WP.Heap.Field
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.MipEntry
import ConLecheX86.F2.Prove.F7.MipFast
import ConLecheX86.F2.Store.GivenUnits
import ConLecheX86.Prove.F7.WcR4Aux

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.PrepareMajor
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open_if_ns ConLecheX86.F2.Prove.F7

/-! ## The code -/

/-- `prepare_major:` (28 instructions). -/
def b0 : Program := ⸨prog|
prepare_major:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $40, %rsp
  movq %rdi, 0(%rsp)
  movq %rsi, 8(%rsp)
  movq %rcx, 16(%rsp)
  testl $256, 0(%rdi)
  jne prepare_major__m2c
  callq major_to_ctor
  movq %rax, %rbx
  movq %rdx, %rbp
  movq %rcx, %r12
  testq %rdx, %rdx
  je prepare_major__proof
  cmpb $5, 0(%r15,%rax,4)
  jne prepare_major__out
  movl 4(%r15,%rax,4), %ecx
  cmpb $4, 0(%r15,%rcx,4)
  jne prepare_major__out
  movl 12(%r15,%rcx,4), %edx
  cmpl $0, 8(%r15,%rdx,4)
  jne prepare_major__out
  movl 8(%r15,%rcx,4), %edx
  cmpl 8212(%r14), %edx
  jne prepare_major__out⸩

/-- `prepare_major__proof:` (17 instructions). -/
def b2 : Program := ⸨prog|
prepare_major__proof:
  movl %ebx, %edi
  movq 0(%rsp), %rsi
  movq 8(%rsp), %rdx
  movq 16(%rsp), %rcx
  callq major_is_proof
  testl %eax, %eax
  jne prepare_major__out
  movl %ebx, %edi
  movq 16(%rsp), %rsi
  callq whnf
  movl %eax, %edi
  movq 16(%rsp), %rsi
  callq lit_major_to_ctor
  movl %eax, %edx
  movq 0(%rsp), %rdi
  movq 8(%rsp), %rsi
  movq 16(%rsp), %rcx⸩

/-- `prepare_major__m2c:` (2 instructions). -/
def b3 : Program := ⸨prog|
prepare_major__m2c:
  callq major_to_ctor
  jmp prepare_major__ret⸩

/-- `prepare_major__out:` (3 instructions). -/
def b4 : Program := ⸨prog|
prepare_major__out:
  movq %rbx, %rax
  movq %rbp, %rdx
  movq %r12, %rcx⸩

/-- `prepare_major__ret:` (6 instructions). -/
def b5 : Program := ⸨prog|
prepare_major__ret:
  addq $40, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b2 ++ b3 ++ b4 ++ b5

/-! ## The model's runs -/

section Model

variable (fe : EnvV) (eg : Bool) (k : KnotH) (d : Nat) (c : Handle) (isK : Bool) (rules : List RecRuleH)

noncomputable def proofRest (vE : MajorViewH) : RM MajorViewH := do
  if ← majorIsProofHF2 fe eg k d rules vE.expr then pure vE
  else do
    let major₀ ← k.whnf d vE.expr
    let major₁ ← litToCtorIfNatHF2 fe eg major₀
    majorToCtorHF2 fe eg k d c isK rules major₁

/-- The join point after `Nat.succ`'s test. -/
noncomputable def J2 (vE : MajorViewH) (succ : Bool) : RM MajorViewH :=
  if (vE.isCtor && !succ) = true then pure vE else proofRest fe eg k d c false rules vE

/-- The run after the raw major's classification (the join point of the model's `do`). -/
noncomputable def afterV (vE : MajorViewH) : RM MajorViewH :=
  if vE.isCtor = true then (isNatSuccAppHF2 vE.expr >>= J2 fe eg k d c rules vE)
  else (pure false >>= J2 fe eg k d c rules vE)

theorem pm_notK (m : Handle) :
    prepareMajorHF2 fe eg k d c false rules m =
      (majorToCtorHF2 fe eg k d c false rules m >>= afterV fe eg k d c rules) := rfl

/-- The rescue runs on the raw major. -/
theorem pm_m2c {σ σ₁ : RState} {m : Handle} {vE : MajorViewH}
    (h1 : majorToCtorHF2 fe eg k d c false rules m σ = .ok (vE, σ₁)) :
    prepareMajorHF2 fe eg k d c false rules m σ = afterV fe eg k d c rules vE σ₁ := by
  rw [pm_notK, RM.bind_ok h1]

/-- The rescue gave `.stuck e`: on to the proof test. -/
theorem pm_stuck {σ σ₁ : RState} {m e : Handle}
    (h1 : majorToCtorHF2 fe eg k d c false rules m σ = .ok (.stuck e, σ₁)) :
    prepareMajorHF2 fe eg k d c false rules m σ = proofRest fe eg k d c false rules (.stuck e) σ₁ := by
  rw [pm_m2c fe eg k d c rules h1]
  rfl

/-- The rescue gave a constructor view that is no `Nat.succ x`: the answer. -/
theorem pm_ctor_out {σ σ₁ : RState} {m : Handle} {vE : MajorViewH}
    (h1 : majorToCtorHF2 fe eg k d c false rules m σ = .ok (vE, σ₁))
    (hc : vE.isCtor = true) (hs : isNatSuccAppHF2 vE.expr σ₁ = .ok (false, σ₁)) :
    prepareMajorHF2 fe eg k d c false rules m σ = .ok (vE, σ₁) := by
  rw [pm_m2c fe eg k d c rules h1]
  unfold afterV
  rw [if_pos hc, RM.bind_ok hs]
  unfold J2
  rw [hc]
  rfl

/-- The rescue gave `Nat.succ x`: on to the proof test. -/
theorem pm_ctor_succ {σ σ₁ : RState} {m : Handle} {vE : MajorViewH}
    (h1 : majorToCtorHF2 fe eg k d c false rules m σ = .ok (vE, σ₁))
    (hc : vE.isCtor = true) (hs : isNatSuccAppHF2 vE.expr σ₁ = .ok (true, σ₁)) :
    prepareMajorHF2 fe eg k d c false rules m σ = proofRest fe eg k d c false rules vE σ₁ := by
  rw [pm_m2c fe eg k d c rules h1]
  unfold afterV
  rw [if_pos hc, RM.bind_ok hs]
  unfold J2
  rw [hc]
  rfl

/-- The view's expression is a proof: the answer is the view. -/
theorem pr_true {σ σ₁ : RState} {vE : MajorViewH}
    (h : majorIsProofHF2 fe eg k d rules vE.expr σ = .ok (true, σ₁)) :
    proofRest fe eg k d c isK rules vE σ = .ok (vE, σ₁) := by
  unfold proofRest
  rw [RM.bind_ok h]
  rfl

/-- Not a proof: whnf, the literal, the rescue. -/
theorem pr_false {σ σ₁ σ₂ σ₃ : RState} {vE : MajorViewH} {m₀ m₁ : Handle}
    (h : majorIsProofHF2 fe eg k d rules vE.expr σ = .ok (false, σ₁)) (hw : k.whnf d vE.expr σ₁ = .ok (m₀, σ₂))
    (hl : litToCtorIfNatHF2 fe eg m₀ σ₂ = .ok (m₁, σ₃)) :
    proofRest fe eg k d c isK rules vE σ = majorToCtorHF2 fe eg k d c isK rules m₁ σ₃ := by
  unfold proofRest
  rw [RM.bind_ok h]
  show (k.whnf d vE.expr >>= fun major₀ => litToCtorIfNatHF2 fe eg major₀ >>= fun major₁ =>
    majorToCtorHF2 fe eg k d c isK rules major₁) σ₁ = _
  rw [RM.bind_ok hw, RM.bind_ok hl]

/-! ### `isNatSuccAppH` -/

theorem lsLen_run {σ : RState} {us : Handle} {n : Nat} (h : σ.store.lsLen? us = some n) :
    ConLecheX86.Model.Red.lsLen us σ = .ok (n, σ) := by
  simp [ConLecheX86.Model.Red.lsLen, ConLecheX86.Model.Red.readS, h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
    StateT.pure, Except.pure, Except.bind]

theorem nsa_notapp {σ : RState} {e : Handle} {v : NodeE} (hv : σ.store.viewE? e = some v)
    (hn : ∀ f a, v ≠ .app f a) : isNatSuccAppHF2 e σ = .ok (false, σ) := by
  unfold isNatSuccAppHF2
  rw [RM.bind_ok (ProjLit.view_run hv)]
  cases v <;> first | rfl | exact absurd rfl (hn _ _)

theorem nsa_notconst {σ : RState} {e f a : Handle} {w : NodeE} (hv : σ.store.viewE? e = some (.app f a))
    (hw : σ.store.viewE? f = some w) (hn : ∀ c us, w ≠ .const c us) : isNatSuccAppHF2 e σ = .ok (false, σ) := by
  unfold isNatSuccAppHF2
  rw [RM.bind_ok (ProjLit.view_run hv)]
  show (Red.view f >>= fun w => _) σ = _
  rw [RM.bind_ok (ProjLit.view_run hw)]
  cases w <;> first | rfl | exact absurd rfl (hn _ _)

theorem nsa_lvls {σ : RState} {e f a cn us : Handle} {nl : Nat} (hv : σ.store.viewE? e = some (.app f a))
    (hw : σ.store.viewE? f = some (.const cn us)) (hl : σ.store.lsLen? us = some nl) (h0 : nl ≠ 0) :
    isNatSuccAppHF2 e σ = .ok (false, σ) := by
  unfold isNatSuccAppHF2
  rw [RM.bind_ok (ProjLit.view_run hv)]
  show (Red.view f >>= fun w => _) σ = _
  rw [RM.bind_ok (ProjLit.view_run hw)]
  dsimp only
  rw [RM.bind_ok (lsLen_run hl)]
  simp only [h0, if_false]
  rfl

theorem nsa_name {σ : RState} {e f a cn us h : Handle} (hv : σ.store.viewE? e = some (.app f a))
    (hw : σ.store.viewE? f = some (.const cn us)) (hl : σ.store.lsLen? us = some 0)
    (hh : Red.nameHF2 ConLeche.natSuccName σ = .ok (h, σ)) :
    isNatSuccAppHF2 e σ = .ok (cn == h, σ) := by
  unfold isNatSuccAppHF2
  rw [RM.bind_ok (ProjLit.view_run hv)]
  show (Red.view f >>= fun w => _) σ = _
  rw [RM.bind_ok (ProjLit.view_run hw)]
  dsimp only
  rw [RM.bind_ok (lsLen_run hl)]
  simp only [if_true]
  show (Red.nameHF2 ConLeche.natSuccName >>= fun x => pure (cn == x)) σ = _
  rw [RM.bind_ok hh]
  rfl

end Model

/-! ## Small facts of the machine side -/

theorem zext32 {v : BitVec 64} {n : Nat} (hv : v.toNat = n) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 v)).toNat = n := by
  simp only [BitVec.toNat_setWidth]; lia

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- Any assertion beside the frame weakens to `anyHeap`. -/
theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- One 8-byte cell off the bottom of a region below `r`. -/
theorem step8 (r : BitVec 64) (c : Nat) (hc : 8 ≤ c) (hc2 : c < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 c) c =
      memRegion (r - BitVec.ofNat 64 c) 8 ∗ memRegion (r - BitVec.ofNat 64 (c - 8)) (c - 8) := by
  have h := memRegion_split (r - BitVec.ofNat 64 c) 8 (c - 8) (by lia)
  rw [show 8 + (c - 8) = c by lia] at h
  rw [h]
  congr 2
  apply BitVec.eq_of_toNat_eq
  have := r.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

/-- **The stack area at the frame** of four pushed words and 40 bytes (`[r - 72, r)`, `r` the entry's `rsp`). -/
theorem frame9 {lo r : BitVec 64} (h : lo.toNat + 72 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 72#64) 8 ∗ (memRegion (r - 64#64) 8 ∗
      (memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
          (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 72#64).toNat - lo.toNat))))))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 72) h]
  rw [step8 r 72 (by decide) (by decide), step8 r 64 (by decide) (by decide), step8 r 56 (by decide) (by decide),
    step8 r 48 (by decide) (by decide), step8 r 40 (by decide) (by decide), step8 r 32 (by decide) (by decide),
    step8 r 24 (by decide) (by decide), step8 r 16 (by decide) (by decide)]
  have e : r.toNat - 72 - lo.toNat = (r - 72#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e]
  simp only [sepConj_assoc]

/-- The return cell, the four saved words and the 40-byte frame (`t` the entry): slots 0 `R`, 8 `base`, 16 `d`. -/
def FrameCells (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8 ∗
    memRegion (t.regs.rsp.toBitVec - 48#64) 8 ∗ ((t.regs.rsp.toBitVec - 56#64) ↦₆₄ t.regs.rcx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 64#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ ((t.regs.rsp.toBitVec - 72#64) ↦₆₄ t.regs.rdi.toBitVec)

/-- The same frame relative to the body's stack pointer `b` (`b = t.rsp - 72`). -/
def FrameS (ra : Int64) (t : MachineData) (b : BitVec 64) : SepProp :=
  ((b + 72#64) ↦₆₄ ra.toBitVec) ∗ ((b + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 24#64) 8 ∗
    ((b + 16#64) ↦₆₄ t.regs.rcx.toBitVec) ∗ ((b + 8#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ (b ↦₆₄ t.regs.rdi.toBitVec)

theorem frame_rel {ra : Int64} {t : MachineData} {b : BitVec 64} (hb : t.regs.rsp.toBitVec = b + 72#64) :
    FrameCells ra t = FrameS ra t b := by
  have e1 : b + 72#64 - 8#64 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 72#64 - 16#64 = b + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 72#64 - 24#64 = b + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 72#64 - 32#64 = b + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 72#64 - 40#64 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : b + 72#64 - 48#64 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : b + 72#64 - 56#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : b + 72#64 - 64#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e9 : b + 72#64 - 72#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [FrameCells, FrameS, hb, e1, e2, e3, e4, e5, e6, e7, e8, e9]

theorem t_of_s {s t : BitVec 64} (h : s = t - 72#64) : t = s + 72#64 := by
  rw [h]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem sub72_toNat {r : BitVec 64} (h : 72 ≤ r.toNat) : (r - 72#64).toNat = r.toNat - 72 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

/-- **The memory at the return**, in the frame's `b`-relative form: the return cell, the four saved words and the
frame given back to the stack area. -/
theorem ret_mem {m : DataMem} {b lo ra v1 v2 v3 v4 w0 w1 w2 : BitVec 64} {A B C R : SepProp}
    (h72 : lo.toNat + 72 ≤ (b + 72#64).toNat)
    (hm : m ⊨ ((b + 72#64) ↦₆₄ ra) ∗ ((b + 64#64) ↦₆₄ v1) ∗ ((b + 56#64) ↦₆₄ v2) ∗ ((b + 48#64) ↦₆₄ v3) ∗
      ((b + 40#64) ↦₆₄ v4) ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 24#64) 8 ∗ ((b + 16#64) ↦₆₄ w2) ∗
      ((b + 8#64) ↦₆₄ w1) ∗ (b ↦₆₄ w0) ∗ memRegion lo (b.toNat - lo.toNat) ∗ A ∗ B ∗ C ∗ R) :
    m ⊨ memRegion (b + 72#64) 8 ∗ ((A ∗ B ∗ C ∗ memRegion lo ((b + 72#64).toNat - lo.toNat)) ∗ R) := by
  rw [frame9 h72]
  have e1 : b + 72#64 - 8#64 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 72#64 - 16#64 = b + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 72#64 - 24#64 = b + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 72#64 - 32#64 = b + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 72#64 - 40#64 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : b + 72#64 - 48#64 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : b + 72#64 - 56#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : b + 72#64 - 64#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e9 : b + 72#64 - 72#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
          (sepConj_mono_left (pointsTo64_memRegion _ _))))))))))) ?_
  xent

/-! ## Store facts -/

theorem appFnS_ext {st st' : Store} (hx : st.Ext st') :
    ∀ (h : Handle) {r : Handle}, Red.appFnS st h = some r → Red.appFnS st' h = some r := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro r hr
    rw [Red.appFnS] at hr ⊢
    cases hv : st.viewE? h with
    | none => rw [hv] at hr; cases hr
    | some v =>
      rw [hv] at hr
      rw [hx.viewE? hv]
      cases v with
      | app f a =>
        dsimp only at hr ⊢
        split at hr
        · rename_i hf
          rw [if_pos hf]
          exact ih f hf hr
        · cases hr
      | _ => exact hr

theorem isName_ext {st st' : Store} (hx : st.Ext st') {h : Handle} (hn : IotaB.IsName st h) :
    IotaB.IsName st' h := by
  obtain ⟨v, hv⟩ := hn
  exact ⟨v, hx.node? hv⟩

/-! ## The recursor's CREC word 0 (`testl $256, 0(%rdi)`) -/

/-- The eight state words of the environment's cells. -/
def EnvW (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb)

/-- **A found CREC's word 0 as a cell**: the environment's cells are the cell at the CREC's address and the rest. -/
theorem crec_cell (S : BitVec 64) {st : Store} {fe : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH}
    {R base : BitVec 64} (hr : EnvRep st fe img e) (h : CRecAt e c R base) :
    ∃ (w0 : BitVec 64) (Rest : SepProp), EnvCells S e = (R ↦₆₄ w0) ∗ Rest ∧
      ∃ (ws : List (BitVec 64)) (lim o : Nat), ws.getD o 0#64 = w0 ∧ CRecOK ws lim o c := by
  obtain ⟨o, ⟨h1, -, hc⟩ | ⟨h1, -, hc⟩⟩ := h
  · have ho : o < e.ews.length := by have := hc.1; have := hr.et_le; lia
    refine ⟨e.ews.getD o 0#64, EnvW S e ∗ ((e.eb ↦₆₄* e.ews.take o) ∗
      ((e.eb + BitVec.ofNat 64 (8 * o) + 8#64) ↦₆₄* e.ews.drop (o + 1))) ∗ (e.ob ↦₆₄* e.ows) ∗
      (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws), ?_, e.ews, e.et, o, rfl, hc⟩
    simp only [EnvCells, EnvW]
    rw [words_cell e.eb e.ews o ho, h1]
    ac_rfl
  · have ho : o < e.rws.length := by have := hc.1; have := hr.rt_le; lia
    refine ⟨e.rws.getD o 0#64, EnvW S e ∗ (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗
      ((e.rb ↦₆₄* e.rws.take o) ∗ ((e.rb + BitVec.ofNat 64 (8 * o) + 8#64) ↦₆₄* e.rws.drop (o + 1))), ?_,
      e.rws, e.rt, o, rfl, hc⟩
    simp only [EnvCells, EnvW]
    rw [words_cell e.rb e.rws o ho, h1]
    ac_rfl

theorem crec_rd [XHost] {st : Store} {fe : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH}
    {R base : BitVec 64} (hr : EnvRep st fe img e) (ha : EnvAcc e) (h : CRecAt e c R base) : RdOK R 8 := by
  obtain ⟨o, ⟨h1, -, hc⟩ | ⟨h1, -, hc⟩⟩ := h
  · have ho : o < e.ews.length := by have := hc.1; have := hr.et_le; lia
    subst h1
    refine RdOK.within_wr ha.1 ?_
    rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat]
    have := Nat.mod_le (8 * o) (2 ^ 64); lia
  · have ho : o < e.rws.length := by have := hc.1; have := hr.rt_le; lia
    subst h1
    refine RdOK.within_wr ha.2.2.2 ?_
    rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat]
    have := Nat.mod_le (8 * o) (2 ^ 64); lia

/-- `testl $256, 0(%rdi)`: bit 8 of the word. -/
theorem and256 (w : BitVec 64) : (BitVec.setWidth 32 w &&& 256#32).toNat = Store.fld w 8 1 * 256 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [land_shifted_mask _ 1 8 (by decide)]
  simp only [X86WP.Heap.fld, Store.fld]
  lia

theorem bit8_ne0 {w : BitVec 64} {v : Bool} (hv : BitIs w 8 v)
    (h : (BitVec.setWidth 32 w &&& 256#32 == 0#32) = false) : v = true := by
  unfold BitIs at hv
  have e := and256 w
  cases v
  · exfalso
    have : BitVec.setWidth 32 w &&& 256#32 = 0#32 := by
      apply BitVec.eq_of_toNat_eq; rw [e, hv]; rfl
    rw [this] at h; simp at h
  · rfl

theorem bit8_eq0 {w : BitVec 64} {v : Bool} (hv : BitIs w 8 v)
    (h : BitVec.setWidth 32 w &&& 256#32 = 0#32) : v = false := by
  unfold BitIs at hv
  have e := and256 w
  rw [h, hv] at e
  cases v
  · rfl
  · simp at e

/-- The recursor's isK bit in its CREC word 0. -/
theorem rec_bit {ws : List (BitVec 64)} {lim o : Nat} {cv : CValH} {mI rP : Nat} {isK : Bool}
    {rules : List RecRuleH} (hc : CRecOK ws lim o (.recInfo cv mI rP isK rules)) : BitIs (ws.getD o 0#64) 8 isK :=
  hc.2.2.2.2.2.1

/-! ## The answer in three registers -/

def MR3 (v : MajorViewH × EnvImg) (σ' : RState) (a dx cx : BitVec 64) : Prop :=
  a.toNat = v.1.expr ∧ LiveE σ'.store v.1.expr ∧
    match v.1 with
    | .ctor e cj usj cvj nP nF ind =>
      CRecAt v.2 (.ctorInfo cvj nP nF ind) dx cx ∧
        (∃ h, Red.appFnS σ'.store e = some h ∧ σ'.store.viewE? h = some (.const cj usj)) ∧
        IotaB.IsName σ'.store ind ∧ ∀ p ∈ cvj.lps, IotaB.IsName σ'.store p
    | .stuck _ => dx = 0#64

theorem MR3.ext {v : MajorViewH × EnvImg} {σ σ' : RState} {a dx cx : BitVec 64} (hx : σ.store.Ext σ'.store)
    (h : MR3 v σ a dx cx) : MR3 v σ' a dx cx := by
  obtain ⟨v1, en⟩ := v
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2.ext hx, ?_⟩
  cases v1 with
  | ctor e cj usj cvj nP nF ind =>
    obtain ⟨hc, ⟨hh, hf, hv⟩, hi, hp⟩ := h3
    exact ⟨hc, ⟨hh, appFnS_ext hx e hf, hx.viewE? hv⟩, isName_ext hx hi, fun p hp' => isName_ext hx (hp p hp')⟩
  | stuck _ => exact h3

/-! ## The cut table -/

/-! ### The arena reads of the `Nat.succ` test -/

theorem live_of_decodeE {st : Store} {h : Handle} {e} (hd : st.decodeE h = some e) : LiveE st h := by
  unfold LiveE
  cases hv : st.viewE? h with
  | none => rw [ConLecheX86.Model.Store.decodeE.eq_def, hv] at hd; exact absurd hd (by simp)
  | some _ => rfl

theorem app_live {st : Store} (hwf : st.WF) {h f a : Handle} (hv : st.viewE? h = some (.app f a)) :
    LiveE st f := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  have hd := ConLecheX86.Link.decodeE_of_view hwf hv
  dsimp only at hd
  rw [hd] at hs
  cases hf : st.decodeE f with
  | none => rw [hf] at hs; simp [opt2] at hs
  | some _ => exact live_of_decodeE hf

theorem const_ls {st : Store} (hwf : st.WF) {h cn us : Handle} (hv : st.viewE? h = some (.const cn us)) :
    ∃ l, st.viewLs? us = some l := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  have hd := ConLecheX86.Link.decodeE_of_view hwf hv
  dsimp only at hd
  rw [hd] at hs
  cases hl : st.decodeLs us with
  | none => rw [hl] at hs; simp [opt2] at hs
  | some _ =>
    obtain ⟨l, hl', -⟩ := ConLecheX86.Link.decodeLs_inv hl
    exact ⟨l, hl'⟩

/-- The low byte of unit `h` of a live expression node is its tag. -/
theorem tag8u {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 8 (img.us.getD h 0#32) = BitVec.ofNat 8 (tagOf (.e e)) := by
  have ht := (ConLecheX86.Prove.Store.live_facts2 hok hv).1
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]
  apply BitVec.eq_of_toNat_eq
  have h1 := ConLecheX86.Prove.Store.tag32u img.us h
  rw [ht, BitVec.toNat_setWidth] at h1
  have h8 := (BitVec.setWidth 8 (img.us.getD h 0#32)).isLt
  rw [BitVec.toNat_ofNat]
  lia

/-- A level list node: its units end inside the arena, its length is below `2 ^ 32` and sits in unit `h + 2`. -/
theorem ls_facts2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {l : List Handle}
    (hl : st.viewLs? h = some l) :
    h + 4 ≤ img.us.length ∧ l.length < 2 ^ 32 ∧ img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 l.length := by
  have hn := ConLecheX86.Link.node?_of_viewLs hl
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have hs := hok.wf2.span h ent he
  have hs2 : (h : Nat) + ent.node.units ≤ st.top := hs.2
  have h2 : 2 ≤ ent.node.words := by rw [hnode]; simp only [Node.words]; lia
  have hu : ent.node.units = 2 * ent.node.words := by rw [hnode]; rfl
  have h3 := hok.wf2.top_le
  have h4 := hok.arena.len
  have hf := hok.wf2.fits h ent he
  rw [hnode] at hf
  have hL : l.length < 2 ^ 32 := by simpa [Node.fits] using hf
  have hF := (hok.arena.node h ent he).2
  rw [hnode] at hF
  have hlo := ConLecheX86.Prove.Store.u64At_low img.us (h + 2)
  rw [hF.1, BitVec.toNat_ofNat] at hlo
  refine ⟨by lia, hL, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [show (0#32 : BitVec 32) = 0 from rfl, ← hlo, BitVec.toNat_ofNat]
  lia

/-- An application's function: unit `h + 1`. -/
theorem app_unit1 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h f a : Handle}
    (hv : st.viewE? h = some (.app f a)) : img.us.getD (h + 1) 0#32 = BitVec.ofNat 32 f :=
  (ConLecheX86.Prove.Store.live_facts2 hok hv).2.1.1

/-- A constant's name and level list: units `h + 2` and `h + 3`. -/
theorem const_units {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h cn us : Handle}
    (hv : st.viewE? h = some (.const cn us)) (hcn : cn < 2 ^ 32) (hus : us < 2 ^ 32) :
    img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 cn ∧ img.us.getD (h + 3) 0#32 = BitVec.ofNat 32 us :=
  ConLecheX86.Prove.Store.u64At_pack (live_facts2 hok hv).2.1 hcn hus

theorem app_of_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (ht : BitVec.setWidth 8 (img.us.getD h 0#32) = 5#8) :
    ∃ f a, e = .app f a := by
  rw [tag8u hok hv] at ht
  cases e <;> simp [tagOf] at ht ⊢

theorem not_app_of_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (ht : (BitVec.setWidth 8 (img.us.getD h 0#32) == 5#8) = false) :
    ∀ f a, e ≠ .app f a := by
  rw [tag8u hok hv] at ht
  intro f a he
  subst he
  simp [tagOf] at ht

theorem const_of_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (ht : BitVec.setWidth 8 (img.us.getD h 0#32) = 4#8) :
    ∃ c us, e = .const c us := by
  rw [tag8u hok hv] at ht
  cases e <;> simp [tagOf] at ht ⊢

theorem not_const_of_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (ht : (BitVec.setWidth 8 (img.us.getD h 0#32) == 4#8) = false) :
    ∀ c us, e ≠ .const c us := by
  rw [tag8u hok hv] at ht
  intro c us he
  subst he
  simp [tagOf] at ht

/-- Slot 5 of the H area (`8212(%r14)`) is readable. -/
theorem rd_h5 [XHost] {r : BitVec 64} {L : Nat} (h : RdOK (r + 8192#64) (4 * L)) (hL : L = 4096) :
    RdOK (r + 8212#64) 4 := by
  refine RdOK.within h ?_
  rw [hL, show r + 8212#64 - (r + 8192#64) = 20#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  decide

/-- A unit read zero-extended into a 64-bit register: its number. -/
theorem unit_val' {u : BitVec 32} {a : Nat} (hf : u = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 u).toNat = a := by
  rw [BitVec.toNat_setWidth, hf, BitVec.toNat_ofNat]
  lia

/-- A constant node's name and level list lie below it. -/
theorem const_lt {st : Store} (hwf : st.WF) {h cn us : Handle} (hv : st.viewE? h = some (.const cn us)) :
    cn < h ∧ us < h := by
  have hd := ConLecheX86.Link.decodeE_of_view hwf hv
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  dsimp only at hd
  cases h1 : st.decodeN cn with
  | none => rw [hd, h1] at hs; simp [opt2] at hs
  | some nm =>
    cases h2 : st.decodeLs us with
    | none => rw [hd, h1, h2] at hs; simp [opt2] at hs
    | some lus =>
      have hd' : st.decodeE h = some (.const nm lus) := by rw [hd, h1, h2]; rfl
      obtain ⟨nh, ush, hv', hlt1, hlt2, -⟩ := ConLecheX86.Link.decodeE_const_inv hd'
      rw [hv] at hv'
      cases hv'
      exact ⟨hlt1, hlt2⟩

theorem lvl_ne0 {u : BitVec 32} {L : Nat} (hw : u = BitVec.ofNat 32 L) (hL : L < 2 ^ 32)
    (h : (u == 0#32) = false) : L ≠ 0 := by
  rintro rfl
  rw [hw] at h
  simp at h

theorem lvl_eq0 {u : BitVec 32} {L : Nat} (hw : u = BitVec.ofNat 32 L) (hL : L < 2 ^ 32)
    (h : u = 0#32) : L = 0 := by
  rw [hw] at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  lia

/-- `cmpl 8212(%r14), %edx` on a constant's name unit: the name handle against H slot 5. -/
theorem name_cmp {cn : Nat} {u h5 : BitVec 32} (hw : u = BitVec.ofNat 32 cn) (hc : cn < 2 ^ 32) :
    u = h5 ↔ cn = h5.toNat := by
  subst hw
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    lia
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    lia

theorem bit8_ne0' {w : BitVec 64} {v : Bool} (hv : BitIs w 8 v)
    (h : ¬ BitVec.setWidth 32 w &&& 256#32 = 0#32) : v = true := by
  cases v
  · exact absurd (by
      apply BitVec.eq_of_toNat_eq; unfold BitIs at hv; rw [and256 w, hv]; rfl) h
  · rfl

section Cuts

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

inductive Cut (V : KView) where
  | entry
  /-- `prepare_major__proof`: the view `vE` in `rbx` / `rbp` / `r12`, the model state, the image, `S_FUEL` -/
  | proof (vE : MajorViewH) (σp : RState) (xp : KImg V) (φp : Nat)
  /-- `prepare_major__m2c`: the major `m'` in `rdx`, `R` / `base` / `d` in `rdi` / `rsi` / `rcx` -/
  | m2c (m' : Handle) (σc : RState) (xc : KImg V) (φc : Nat)
  /-- `prepare_major__out`: the answer `vE` in `rbx` / `rbp` / `r12` -/
  | out (vE : MajorViewH) (σo : RState) (xo : KImg V) (φo : Nat)

/-- The model's run of the function at the call's arguments. -/
noncomputable abbrev PM (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MTA) : RM MajorViewH :=
  prepareMajorHF2 x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.isK x.a.rules x.a.m

/-- What every cut inside the frame keeps: the frame's place, the entry's facts. -/
def FPre (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MTA) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.φ ≤ n ∧ x.φ ≤ fuelTop ∧
  t.regs.rdi.toBitVec = x.a.R ∧ t.regs.rsi.toBitVec = x.a.base ∧ t.regs.rcx.toBitVec.toNat = x.a.d ∧
  MTA.xi W x.a x.x ∧ KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∧ (∀ rl ∈ x.a.rules, IotaB.IsName x.σ.store rl.ctor)

/-- The state reached: its image stands for it, the geometry kept, the store grew, the fuel did not rise. -/
def SPre (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MTA) (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) : Prop :=
  KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe xc σc ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x xc ∧ x.σ.store.Ext σc.store ∧ φc ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σc.store x.x.img xc.img

/-- The memory inside the frame. -/
def FMem (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MTA) (R : SepProp) (ra : Int64) (t : MachineData)
    (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) : SepProp :=
  FrameCells ra t ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B xc ∗ KnotWords x.S x.lim φc x.e ∗
    memRegion x.lo ((t.regs.rsp.toBitVec - 72#64).toNat - x.lo.toNat)) ∗ R)

def cuts2 (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MTA) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut (ConLecheX86.F2.Prove.F7.KView.withEnv W)) where
  lab
    | .entry => "prepare_major"
    | .proof .. => "prepare_major__proof"
    | .m2c .. => "prepare_major__m2c"
    | .out .. => "prepare_major__out"
  pre
    | .entry => fun s => s = t ∧ s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (prepareMajorC W K n).args x s ∧ (prepareMajorC W K n).acc x s
    | .proof vE σp xp φp => fun s => FPre W n x t s ∧ SPre W x σp xp φp ∧
        MR3 (vE, x.a.en) σp s.regs.rbx.toBitVec s.regs.rbp.toBitVec s.regs.r12.toBitVec ∧ x.a.isK = false ∧
        PM W K n x x.σ = proofRest x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.isK x.a.rules vE σp
    | .m2c m' σc xc φc => fun s => FPre W n x t s ∧ SPre W x σc xc φc ∧
        s.regs.rdi.toBitVec = x.a.R ∧ s.regs.rsi.toBitVec = x.a.base ∧ s.regs.rcx.toBitVec.toNat = x.a.d ∧
        s.regs.rdx.toBitVec.toNat = m' ∧ LiveE σc.store m' ∧
        PM W K n x x.σ = majorToCtorHF2 x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.isK x.a.rules m' σc
    | .out vE σo xo φo => fun s => FPre W n x t s ∧ SPre W x σo xo φo ∧
        MR3 (vE, x.a.en) σo s.regs.rbx.toBitVec s.regs.rbp.toBitVec s.regs.r12.toBitVec ∧
        PM W K n x x.σ = .ok (vE, σo)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗
          KnotWords x.S x.lim x.φ x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .proof _ _ xp φp => fun _ => SepProp.Satisfies (FMem W x R ra t xp φp)
    | .m2c _ _ xc φc => fun _ => SepProp.Satisfies (FMem W x R ra t xc φc)
    | .out _ _ xo φo => fun _ => SepProp.Satisfies (FMem W x R ra t xo φo)
  meas
    | .entry => fun _ => 3
    | .proof .. => fun _ => 2
    | .m2c .. => fun _ => 1
    | .out .. => fun _ => 0

/-- **A return through the frame** (`b` the body's stack pointer). -/
theorem ret_out {n : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MTA} {R : SepProp} {ra : Int64} {t st : MachineData}
    {b : BitVec 64} (v : MajorViewH × EnvImg) (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat)
    (hb : t.regs.rsp.toBitVec = b + 72#64) (hlo1 : x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = b + 80#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : withEn x.a.en (PM W K n x) x.σ = .ok (v, σ') ∧ MajorRes v σ' st.noMem ∧
      KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x' σ' ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x' ∧ x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    {P : SepProp} (hm : st.dmem ⊨ P)
    (hP : P ⊢ ((b + 72#64) ↦₆₄ ra.toBitVec) ∗ ((b + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((b + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((b + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 24#64) 8 ∗
      ((b + 16#64) ↦₆₄ t.regs.rcx.toBitVec) ∗ ((b + 8#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ (b ↦₆₄ t.regs.rdi.toBitVec) ∗
      memRegion x.lo (b.toNat - x.lo.toNat) ∗
      KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ emp ∗ R) :
    (prepareMajorC W K n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  unfold prepareMajorC
  rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret _ v σ' x' φ' (by rw [hrsp, hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf hsaved hkept hres ?_
  rw [hb]
  exact ret_mem (by rw [← hb]; unfold cStackSlack at hlo1; lia) (SepProp.Satisfies.mono hP hm)

/-! ## `prepare_major__out`: the view in `rbx` / `rbp` / `r12` is the answer -/

set_option maxHeartbeats 4000000 in
theorem r_out {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MTA) (R : SepProp)
    (ra : Int64) (t : MachineData) (vE : MajorViewH) (σo : RState) (xo : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φo : Nat) :
    (cuts2 W K n x R ra t).Region ((prepareMajorC W K n).Outcome 0 x R ra t) (.out vE σo xo φo) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hS14, hB15, hal, hlo1, harea, hlo, hφn, hφt, hdi0, hsi0, hcx0, hxi, hacc,
    hnm⟩, ⟨hrep, hgeo, hext, hφo, hext_pk⟩, hmr, hmod⟩ := hpre
  have hb := t_of_s hsp
  refine wpS_ent (P' := FrameS ra t s.regs.rsp.toBitVec ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B xo ∗
      KnotWords x.S x.lim φo x.e ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) ?_ ?_
  · unfold FMem
    rw [frame_rel hb, ← hsp]
    exact fun _ h => h
  simp only [FrameS]
  obtain ⟨hsr, hsw⟩ : StackAt 72 t.regs.rsp.toBitVec := harea.guard (by unfold cStackSlack at hlo1; lia)
  rw [hb] at hsr hsw
  xrun hk
  xend
  refine ret_out W K (vE, x.a.en) σo xo φo hb hlo1 ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨withEn_ok.mpr ⟨hmod, rfl⟩, hmr, hrep, hgeo, hext, hφo, hext_pk⟩ hm ?_
  · rfl
  · simp only [KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xent

/-- The arguments of a callee: the caller's `S`, `B`, `fe`, tower, stack area; a new image, state, fuel, own part. -/
def re {V : KView} {α β : Type} (x : KArgs V α) (xi : KImg V) (σ : RState) (φ : Nat) (a : β) : KArgs V β :=
  { S := x.S, B := x.B, fe := x.fe, x := xi, σ := σ, φ := φ, e := x.e, lo := x.lo, lim := x.lim, a := a }

/-! ## `prepare_major__m2c`: the rescue on the prepared major, in tail position -/

set_option maxHeartbeats 4000000 in
theorem r_m2c {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (hmtc : (majorToCtorC W K n).Meets 0 (Kraken.Labels.label! "major_to_ctor"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MTA) (R : SepProp)
    (ra : Int64) (t : MachineData) (m' : Handle) (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) :
    (cuts2 W K n x R ra t).Region ((prepareMajorC W K n).Outcome 0 x R ra t) (.m2c m' σc xc φc) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hS14, hB15, hal, hlo1, harea, hlo, hφn, hφt, hdi0, hsi0, hcx0, hxi, hacc,
    hnm⟩, ⟨hrep, hgeo, hext, hφc, hext_pk⟩, hdi, hsi, hcx, hdx, hlm, hmod⟩ := hpre
  have hb := t_of_s hsp
  have ht72 : 72 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 72 := by rw [hsp]; exact sub72_toNat ht72
  have hS : x.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : x.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  refine wpS_ent (P' := FrameS ra t s.regs.rsp.toBitVec ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B xc ∗
      KnotWords x.S x.lim φc x.e ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) ?_ ?_
  · unfold FMem
    rw [frame_rel hb, ← hsp]
    exact fun _ h => h
  simp only [FrameS]
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 80) (by unfold cStackSlack at hlo1; lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hneed0 : x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; lia
  obtain ⟨hsr, hsw⟩ : StackAt 72 t.regs.rsp.toBitVec := harea.guard (by unfold cStackSlack at hlo1; lia)
  rw [hb] at hsr hsw
  have hm32 : m' < 2 ^ 32 := hlm.lt32 hrep.1.wf
  xrun hk
  xcallKX2 hmtc with (re x xc σc φc { x.a with m := m' }) (frame := F1)
  case hmem =>
    simp only [KAt, re, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs => exact ⟨hdi, hsi, hdx, hcx, hlm, fun rl hr => isName_ext hext (hnm rl hr)⟩
  case hxi => exact ⟨hxi.1.trans hgeo.2.2.1.symm, hgeo.2.2.1 ▸ hxi.2⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφc hφn
  case htop => exact Nat.le_trans hφc hφt
  case hlo => exact hlo
  case hneed => exact hneed0
  case hacc => exact hacc.of_geom hgeo
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (by
      unfold prepareMajorC
      rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
      exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 v σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    obtain ⟨v1, en'⟩ := v
    obtain ⟨hm1', hen⟩ := withEn_ok.mp hm1
    subst hen
    simp only [KAt, re, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xrun hk
    xend
    refine ret_out W K (v1, x.a.en) σ1 x1 φ1 hb hlo1 ?_ (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨withEn_ok.mpr ⟨hmod.trans hm1', rfl⟩, hres1, hrep1, hgeo.trans hgeo1, hext.trans hext1,
        Nat.le_trans hφ1 hφc, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)⟩ hm ?_
    · rfl
    · simp only [KAt, re, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      xent

/-! ## `prepare_major__proof`: the proof test, then whnf, the literal, the rescue -/

set_option maxHeartbeats 8000000 in
theorem r_proof {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (hmip : (majorIsProofC W K n).Meets 0 (Kraken.Labels.label! "major_is_proof"))
    (hwhnf : (whnfC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf"))
    (hlm : (litMajorC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "lit_major_to_ctor"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MTA) (R : SepProp)
    (ra : Int64) (t : MachineData) (vE : MajorViewH) (σp : RState) (xp : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φp : Nat) :
    (cuts2 W K n x R ra t).Region ((prepareMajorC W K n).Outcome 0 x R ra t) (.proof vE σp xp φp) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hS14, hB15, hal, hlo1, harea, hlo, hφn, hφt, hdi0, hsi0, hcx0, hxi, hacc,
    hnm⟩, ⟨hrep, hgeo, hext, hφp, hext_pk⟩, hmr, hK, hmod⟩ := hpre
  have hb := t_of_s hsp
  have ht72 : 72 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 72 := by rw [hsp]; exact sub72_toNat ht72
  have hS : x.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : x.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  refine wpS_ent (P' := FrameS ra t s.regs.rsp.toBitVec ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B xp ∗
      KnotWords x.S x.lim φp x.e ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) ?_ ?_
  · unfold FMem
    rw [frame_rel hb, ← hsp]
    exact fun _ h => h
  simp only [FrameS]
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 80) (by unfold cStackSlack at hlo1; lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hneed0 : x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; lia
  obtain ⟨hsr, hsw⟩ : StackAt 72 t.regs.rsp.toBitVec := harea.guard (by unfold cStackSlack at hlo1; lia)
  rw [hb] at hsr hsw
  have hbx : s.regs.rbx.toBitVec.toNat = vE.expr := hmr.1
  have hlv : LiveE σp.store vE.expr := hmr.2.1
  have he32 : vE.expr < 2 ^ 32 := hlv.lt32 hrep.1.wf
  have hd' : t.regs.rcx.toBitVec.toNat = x.a.d := hcx0
  xrun hk
  xcallKX2 hmip with (re x xp σp φp
      (⟨vE.expr, x.a.R, x.a.base, x.a.d, x.a.cv, x.a.mI, x.a.rP, x.a.isK, x.a.rules⟩ : MIP)) (frame := F1)
  case hmem =>
    simp only [KAt, re, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs => exact ⟨zext32 hbx he32, hdi0, hsi0, hd', hlv, fun rl hr => isName_ext hext (hnm rl hr)⟩
  case hxi => show CRecAt xp.env _ _ _; rw [hgeo.2.2.1]; exact hxi.2
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφp hφn
  case htop => exact Nat.le_trans hφp hφt
  case hlo => exact hlo
  case hneed => exact hneed0
  case hacc => exact hacc.of_geom hgeo
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (by
      unfold prepareMajorC
      rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
      exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 b12 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hip : majorIsProofHF2 x.fe x.e (K x.fe n x.e) x.a.d x.a.rules vE.expr σp = .ok (b12, σ1) := hm1
    have hG1 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x1 := hgeo.trans hgeo1
    have hX1 : x.σ.store.Ext σ1.store := hext.trans hext1
    have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
    have hΦ1 : φ1 ≤ x.φ := Nat.le_trans hφ1 hφp
    simp only [KAt, re, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xrun hk
    ·
      rename_i hb1
      have hv1 := resB_true hres1 hb1
      subst hv1
      xcut (.out vE σ1 x1 φ1)
      · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, hS14, hB15, hal, hlo1, harea, hlo, hφn, hφt, hdi0, hsi0, hcx0, hxi, hacc,
          hnm⟩, ⟨hrep1, hG1, hX1, hΦ1, hX1_pk⟩, MR3.ext hext1 hmr, hmod.trans (pr_true _ _ _ _ _ _ _ hip)⟩
      · unfold FMem
        rw [frame_rel hb, ← hsp]
        simp only [FrameS, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
        xsep hm
    rename_i hb1
    have hv1 := resB_false hres1 hb1
    subst hv1
    xcallK2 hwhnf with (re x x1 σ1 φ1 (⟨vE.expr, x.a.d⟩ : HD)) (frame := F2)
    case hmem =>
      simp only [KAt, re, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs => exact ⟨zext32 hbx he32, hd', hlv.ext hext1⟩
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hΦ1 hφn
    case htop => exact Nat.le_trans hΦ1 hφt
    case hlo => exact hlo
    case hneed => exact hneed0
    case hacc => exact hacc.of_geom hG1
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (by
        unfold prepareMajorC
        rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
        exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s2 m0 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      have hw : (K x.fe n x.e).whnf x.a.d vE.expr σ1 = .ok (m0, σ2) := hm2
      have hG2 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x2 := hG1.trans hgeo2
      have hX2 : x.σ.store.Ext σ2.store := hX1.trans hext2
      have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk)
      have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ1
      have hm0 : m0 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep2.1.wf2 hres2.2
      simp only [KAt, re, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      xrun hk
      xcallK2 hlm with (re x x2 σ2 φ2 (⟨m0, x.a.d⟩ : HD)) (frame := F3)
      case hmem =>
        simp only [KAt, re, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
        xent
      case h14 => exact hS.symm
      case h15 => exact hB.symm
      case hregs => exact ⟨zext32 hres2.1 hm0, hd', hres2.2⟩
      case hrep => exact hrep2
      case hn => exact Nat.le_trans hΦ2 hφn
      case htop => exact Nat.le_trans hΦ2 hφt
      case hlo => exact hlo
      case hneed => exact hneed0
      case hacc => exact hacc.of_geom hG2
      case hxacc => trivial
      case harea => exact harea8
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (by
          unfold prepareMajorC
          rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
          exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
      case hret =>
        intro s3 m1 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        have hl : litToCtorIfNatHF2 x.fe x.e m0 σ2 = .ok (m1, σ3) := hm3
        have hm1' : m1 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep3.1.wf2 hres3.2
        simp only [KAt, re, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
        xrun hk
        xcut (.m2c m1 σ3 x3 φ3)
        · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, hS14, hB15, hal, hlo1, harea, hlo, hφn, hφt, hdi0, hsi0, hcx0, hxi, hacc,
            hnm⟩, ⟨hrep3, hG2.trans hgeo3, hX2.trans hext3, Nat.le_trans hφ3 hΦ2, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)⟩, hdi0, hsi0, hd',
            zext32 hres3.1 hm1', hres3.2, hmod.trans (pr_false _ _ _ _ _ _ _ hip hw hl)⟩
        · unfold FMem
          rw [frame_rel hb, ← hsp]
          simp only [FrameS, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          xsep hm

/-! ## The entry: the guard, the frame, the K bit, the first rescue, `Nat.succ` -/

set_option maxHeartbeats 16000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (n : Nat) (hns : NatSuccSlot (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hnh : ∀ (s : RState) (nm : ConLeche.Name) (h : Handle), s.store.WF → s.store.decodeN h = some nm →
      (Red.nameHF2 nm).run s = .ok (h, s))
    (hmtc : (majorToCtorC W K n).Meets 0 (Kraken.Labels.label! "major_to_ctor"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MTA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 W K n x R ra t).Region ((prepareMajorC W K n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨rfl, hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hlive, hnm⟩, hrep, hφn, hφt, hlo, -⟩, hxi⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  rw [← h14]
  xrun hk
  case ht =>
    xend
    unfold prepareMajorC
    rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (end_any hm (by xent))
  case h.hf =>
    rename_i hguard
    have hlim : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hguard; exact hguard
    have h72 : x.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
    obtain ⟨hsr, hsw⟩ : StackAt 72 s.regs.rsp.toBitVec := harea.guard h72
    rw [frame9 h72]
    obtain ⟨w0, Rest, hES, ws0, lim0, o0, hw0, hcr0⟩ :=
      crec_cell s.regs.r14.toBitVec hrep.2.2.1.1 hxi.2
    have hbit : BitIs w0 8 x.a.isK := hw0 ▸ rec_bit hcr0
    have hrd : RdOK s.regs.rdi.toBitVec 8 := hdi ▸ crec_rd hrep.2.2.1.1 hacc.2.2.1 hxi.2
    simp only [KCells]
    rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells s.regs.r14.toBitVec x.B x.x.env = EnvCells s.regs.r14.toBitVec x.x.env
      from rfl, hES, ← hdi]
    have hF0 : ∀ s' : MachineData, s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 72#64 → s'.df = false →
        Kept s s' → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → FPre W n x s s' :=
      fun s' a b c d e => ⟨a, b, c, d, e, h14, h15, hal, by lia, harea, hlo, hφn, hφt, hdi, hsi, hcx, hxi, hacc,
        hnm⟩
    have hSP : SPre W x x.σ x.x x.φ := ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩
    xrun hk
    ·
      rename_i hnz
      have hK : x.a.isK = true := by
        first | exact bit8_ne0' hbit hnz | exact bit8_ne0 hbit hnz | exact bit8_ne0' hbit (by simpa using hnz)
      xcut (.m2c x.a.m x.σ x.x x.φ)
      · exact ⟨hF0 _ rfl (by first | rfl | exact hdf) hkept rfl rfl, hSP, hdi, hsi, hcx, hdx, hlive,
          by unfold PM; rw [hK]; rfl⟩
      · unfold FMem
        simp only [FrameCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
        rw [← h14, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells s.regs.r14.toBitVec x.B x.x.env =
          EnvCells s.regs.r14.toBitVec x.x.env from rfl, hES, ← hdi]
        xsep hm
    rename_i hz
    have hK : x.a.isK = false := bit8_eq0 hbit hz
    have hsn : (s.regs.rsp.toBitVec - 72#64).toNat = s.regs.rsp.toBitVec.toNat - 72 := sub72_toNat (by lia)
    have hal0 : (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0 := by lia
    have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 72#64 - 8#64) := by
      have := harea.below (n := 80) (by unfold cStackSlack at hlo; lia)
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 72#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    have hneed0 : x.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 72#64).toNat := by unfold cStackSlack at hlo; lia
    ·
      simp only [StoreCells2]
      rw [show (s.regs.rdi.toBitVec ↦₆₄ w0 ∗ Rest) = (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells
          s.regs.r14.toBitVec x.B x.x.env by rw [hdi, ← hES]; rfl, ← h15]
      xcallKX2 hmtc with (re x x.x x.σ x.φ x.a) (frame := F1)
      case hmem =>
        simp only [KAt, re, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
        rw [← h14, ← h15]
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs => exact ⟨hdi, hsi, hdx, hcx, hlive, hnm⟩
      case hxi => exact hxi
      case hrep => exact hrep
      case hn => exact hφn
      case htop => exact hφt
      case hlo => exact hlo
      case hneed => exact hneed0
      case hacc => exact hacc
      case hxacc => trivial
      case harea => exact harea8
      case hal => exact hal0
      case hdf => exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (by
          unfold prepareMajorC
          rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
          exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (end_any hm' (by xent))))
      case hret =>
        intro s1 v σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
        obtain ⟨v1, en'⟩ := v
        obtain ⟨hm1', hen⟩ := withEn_ok.mp hm1
        subst hen
        have hm1k : majorToCtorHF2 x.fe x.e (K x.fe n x.e) x.a.d x.a.c false x.a.rules x.a.m x.σ = .ok (v1, σ1) := by
          rw [← hK]; exact hm1'
        have hen1 : x.a.en = x1.env := hxi.1.trans hgeo1.2.2.1.symm
        have hres1' : MR3 (v1, x.a.en) σ1 s1.regs.rax.toBitVec s1.regs.rdx.toBitVec s1.regs.rcx.toBitVec := hres1
        have hP1 : SPre W x σ1 x1 φ1 := ⟨hrep1, hgeo1, hext1, hφ1, hext1_pk⟩
        simp only [KAt, re, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
        xrun hk
        ·
          rename_i hz1
          cases v1 with
          | ctor e cj usj cvj nP nF ind =>
            exfalso
            exact ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero hrep1.2.2.1.1 (hen1 ▸ hres1'.2.2.1) hz1
          | stuck e =>
            xcut (.proof (.stuck e) σ1 x1 φ1)
            · exact ⟨hF0 _ rfl (by first | rfl | exact hdf) hkept rfl rfl, hP1, hres1', hK,
                by unfold PM; rw [hK]; exact pm_stuck _ _ _ _ _ _ hm1k⟩
            · unfold FMem
              simp only [FrameCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
              xsep hm
        rename_i hnz1
        cases v1 with
        | stuck e =>
          have h0 : s1.regs.rdx.toBitVec = 0#64 := hres1'.2.2
          rw [h0] at hnz1; simp at hnz1
        | ctor e cj usj cvj nP nF ind =>
          have he1 : s1.regs.rax.toBitVec.toNat = e := hres1'.1
          have hlv1 : LiveE σ1.store e := hres1'.2.1
          have hok1 := hrep1.1
          obtain ⟨ve, hve⟩ := Option.isSome_iff_exists.1 hlv1
          have he3 : (e : Nat) + 3 ≤ x1.img.us.length := viewE_span hok1 hve
          have hacc1 := hacc.of_geom hgeo1
          have hBr1 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := h15 ▸ hacc1.1.2.1
          have hel0 : s1.regs.rax.toBitVec.toNat < x1.img.us.length := by
            rw [he1]; exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) he3
          have hel1 : s1.regs.rax.toBitVec.toNat + 1 < x1.img.us.length := by
            rw [he1]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) he3
          rw [← h14, ← h15]
          simp only [KCells, StoreCells2]
          refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x1.img.us) (by xent) hBr1 (fun hU => ?_)
          obtain ⟨re0, ae0⟩ := hU.tag s1.regs.rax.toBitVec hel0
          obtain ⟨re1, ae1⟩ := hU.unit s1.regs.rax.toBitVec 4 1 rfl hel1
          xstep 3
          ·
            rename_i htag5
            rw [he1] at htag5
            have hna := not_app_of_tag hok1 hve htag5
            xcut (.out (.ctor e cj usj cvj nP nF ind) σ1 x1 φ1)
            · exact ⟨hF0 _ rfl (by first | rfl | exact hdf) hkept rfl rfl, hP1, hres1',
                by unfold PM; rw [hK]; exact pm_ctor_out _ _ _ _ _ _ hm1k rfl (nsa_notapp hve hna)⟩
            · unfold FMem
              simp only [FrameCells, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
              rw [← h14, ← h15]
              xsep hm
          rename_i htag5
          rw [he1] at htag5
          obtain ⟨f, a, rfl⟩ := app_of_tag hok1 hve htag5
          have hw1 := app_unit1 hok1 hve
          have hlf : LiveE σ1.store f := app_live hok1.wf hve
          obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.1 hlf
          have hf32 : f < 2 ^ 32 := (live_facts2 hok1 hvf).2.2.2.2
          have hf3 : (f : Nat) + 3 ≤ x1.img.us.length := viewE_span hok1 hvf
          have hRC : (BitVec.setWidth 64 (x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 1) 0#32)).toNat = f := by
            rw [he1, hw1]; exact unit_val' rfl hf32
          have hfl : (BitVec.setWidth 64 (x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 1) 0#32)).toNat <
              x1.img.us.length := by
            rw [hRC]; exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hf3
          clear re0 ae0 re1 ae1
          obtain ⟨rf0, af0⟩ := hU.tag (BitVec.setWidth 64 (x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 1) 0#32)) hfl
          xstep 2
          ·
            rename_i htag4
            rw [hRC] at htag4
            have hnc := not_const_of_tag hok1 hvf htag4
            xcut (.out (.ctor e cj usj cvj nP nF ind) σ1 x1 φ1)
            · exact ⟨hF0 _ rfl (by first | rfl | exact hdf) hkept rfl rfl, hP1, hres1',
                by unfold PM; rw [hK]; exact pm_ctor_out _ _ _ _ _ _ hm1k rfl (nsa_notconst hve hvf hnc)⟩
            · unfold FMem
              simp only [FrameCells, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
              rw [← h14, ← h15]
              xsep hm
          rename_i htag4
          rw [hRC] at htag4
          obtain ⟨cn, us, rfl⟩ := const_of_tag hok1 hvf htag4
          obtain ⟨hcn, hus⟩ := const_lt hok1.wf hvf
          have hcn32 : cn < 2 ^ 32 := Nat.lt_trans hcn hf32
          have hus32 : us < 2 ^ 32 := Nat.lt_trans hus hf32
          obtain ⟨hcnu, husu⟩ := const_units hok1 hvf hcn32 hus32
          have hfend := (live_facts2 hok1 hvf).2.2.2.1
          have hcu : 4 ≤ (Node.e (NodeE.const cn us)).units := by simp [Node.units, Node.small, Node.words]
          obtain ⟨l, hl⟩ := const_ls hok1.wf hvf
          obtain ⟨hus4, hL32, hlu⟩ := ls_facts2 hok1 hl
          have hf3' : (BitVec.setWidth 64 (x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 1) 0#32)).toNat + 3 <
              x1.img.us.length := by rw [hRC]; lia
          have hf2' : (BitVec.setWidth 64 (x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 1) 0#32)).toNat + 2 <
              x1.img.us.length := by rw [hRC]; lia
          have hRD : (BitVec.setWidth 64 (x1.img.us.getD
              ((BitVec.setWidth 64 (x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 1) 0#32)).toNat + 3) 0#32)).toNat = us := by
            rw [hRC, husu]; exact unit_val' rfl hus32
          have hus2' : (BitVec.setWidth 64 (x1.img.us.getD
              ((BitVec.setWidth 64 (x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 1) 0#32)).toNat + 3) 0#32)).toNat + 2 <
              x1.img.us.length := by rw [hRD]; lia
          have hlsl : σ1.store.lsLen? us = some l.length := by simp [Store.lsLen?, hl]
          obtain ⟨hlenH, hdec⟩ := hns _ _ _ hrep1.2.2.2.1
          have hH : RdOK (s.regs.r14.toBitVec + 8212#64) 4 := rd_h5 (h14 ▸ hacc1.2.2.2.1) hlenH
          have hLU : x1.img.us.getD ((BitVec.setWidth 64 (x1.img.us.getD ((BitVec.setWidth 64 (x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 1) 0#32)).toNat + 3) 0#32)).toNat + 2) 0#32 = BitVec.ofNat 32 l.length := by
            rw [hRD]; exact hlu
          have hNU : x1.img.us.getD ((BitVec.setWidth 64 (x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 1) 0#32)).toNat + 2) 0#32 = BitVec.ofNat 32 cn := by
            rw [hRC]; exact hcnu
          have hcases : l.length ≠ 0 ∨ l.length = 0 := by lia
          clear rf0 af0
          obtain ⟨rf3, af3⟩ := hU.unit (BitVec.setWidth 64 (x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 1) 0#32)) 12 3 rfl hf3'
          obtain ⟨rf2, af2⟩ := hU.unit (BitVec.setWidth 64 (x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 1) 0#32)) 8 2 rfl hf2'
          obtain ⟨rl2, al2⟩ := hU.unit
            (BitVec.setWidth 64 (x1.img.us.getD ((BitVec.setWidth 64 (x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 1) 0#32)).toNat + 3) 0#32)) 8 2 rfl hus2'
          xrun hk
          all_goals first
            |
              have hl0 : (x1.img.us.getD ((BitVec.setWidth 64 (x1.img.us.getD ((BitVec.setWidth 64 (x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 1) 0#32)).toNat + 3) 0#32)).toNat + 2) 0#32 == 0#32) = false := by assumption
              rw [hLU] at hl0
              have hL0 : l.length ≠ 0 := lvl_ne0 rfl hL32 hl0
              xcut (.out (.ctor e cj usj cvj nP nF ind) σ1 x1 φ1)
              · exact ⟨hF0 _ rfl (by first | rfl | exact hdf) hkept rfl rfl, hP1, hres1',
                  by unfold PM; rw [hK]; exact pm_ctor_out _ _ _ _ _ _ hm1k rfl (nsa_lvls hve hvf hlsl hL0)⟩
              · unfold FMem
                simp only [FrameCells, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
                rw [← h14, ← h15]
                xsep hm
            |
              have hl0 : x1.img.us.getD ((BitVec.setWidth 64 (x1.img.us.getD ((BitVec.setWidth 64 (x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 1) 0#32)).toNat + 3) 0#32)).toNat + 2) 0#32 = 0#32 := by assumption
              have hne : (x1.img.us.getD ((BitVec.setWidth 64 (x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 1) 0#32)).toNat + 2) 0#32 == x1.hs.getD 5 0#32) = false := by assumption
              rw [hLU] at hl0
              rw [hNU] at hne
              have hL0 : l.length = 0 := lvl_eq0 rfl hL32 hl0
              have hh := hnh σ1 _ _ hrep1.1.wf hdec
              have hl00 : σ1.store.lsLen? us = some 0 := by rw [hlsl, hL0]
              have hnsa := nsa_name hve hvf hl00 hh
              have hb : (cn == (x1.hs.getD 5 0#32).toNat) = false := by
                have : ¬ cn = (x1.hs.getD 5 0#32).toNat := fun h => by
                  rw [← name_cmp rfl hcn32] at h; rw [h] at hne; simp at hne
                simpa using this
              xcut (.out (.ctor e cj usj cvj nP nF ind) σ1 x1 φ1)
              · exact ⟨hF0 _ rfl (by first | rfl | exact hdf) hkept rfl rfl, hP1, hres1',
                  by unfold PM; rw [hK]; exact pm_ctor_out _ _ _ _ _ _ hm1k rfl (by show isNatSuccAppHF2 e σ1 = _; rw [hnsa, hb])⟩
              · unfold FMem
                simp only [FrameCells, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
                rw [← h14, ← h15]
                xsep hm
            |
              have hl0 : x1.img.us.getD ((BitVec.setWidth 64 (x1.img.us.getD ((BitVec.setWidth 64 (x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 1) 0#32)).toNat + 3) 0#32)).toNat + 2) 0#32 = 0#32 := by assumption
              have heq : x1.img.us.getD ((BitVec.setWidth 64 (x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 1) 0#32)).toNat + 2) 0#32 = x1.hs.getD 5 0#32 := by assumption
              rw [hLU] at hl0
              rw [hNU] at heq
              have hL0 : l.length = 0 := lvl_eq0 rfl hL32 hl0
              have hh := hnh σ1 _ _ hrep1.1.wf hdec
              have hl00 : σ1.store.lsLen? us = some 0 := by rw [hlsl, hL0]
              have hnsa := nsa_name hve hvf hl00 hh
              have hb : (cn == (x1.hs.getD 5 0#32).toNat) = true := by
                rw [(name_cmp rfl hcn32).mp heq]; simp
              xcut (.proof (.ctor e cj usj cvj nP nF ind) σ1 x1 φ1)
              · exact ⟨hF0 _ rfl (by first | rfl | exact hdf) hkept rfl rfl, hP1, hres1', hK,
                  by unfold PM; rw [hK]; exact pm_ctor_succ _ _ _ _ _ _ hm1k rfl (by show isNatSuccAppHF2 e σ1 = _; rw [hnsa, hb])⟩
              · unfold FMem
                simp only [FrameCells, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
                rw [← h14, ← h15]
                xsep hm

/-! ## The contract -/

theorem prepare_major_meets_code {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (hns : NatSuccSlot (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hnh : ∀ (s : RState) (nm : ConLeche.Name) (h : Handle), s.store.WF → s.store.decodeN h = some nm →
      (Red.nameHF2 nm).run s = .ok (h, s))
    (hmtc : (majorToCtorC W K n).Meets 0 (Kraken.Labels.label! "major_to_ctor"))
    (hmip : (majorIsProofC W K n).Meets 0 (Kraken.Labels.label! "major_is_proof"))
    (hwhnf : (whnfC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf"))
    (hlm : (litMajorC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "lit_major_to_ctor")) :
    (prepareMajorC W K n).Meets 0 (Kraken.Labels.label! "prepare_major") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts2 W K n x R ra t).runs_label
    (fun
      | .entry => r_entry W K hk n hns hnh hmtc x R ra t
      | .proof vE σp xp φp => r_proof W K hk n hmip hwhnf hlm x R ra t vE σp xp φp
      | .m2c m' σc xc φc => r_m2c W K hk n hmtc x R ra t m' σc xc φc
      | .out vE σo xo φo => r_out W K hk n x R ra t vE σo xo φo)
    .entry rfl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end Cuts

end ConLecheX86.F2.Prove.F7.PrepareMajor
