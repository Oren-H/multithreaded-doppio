import ConLecheX86.F2.Prove.F9.Sg.Reads
import ConLecheX86.F2.Prove.F9.Sg.TryModel
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclRd DeclCells DeclImg)
open ConLecheX86.Model.StrGate

namespace ConLecheX86.F2.Prove.F9.Sg.Try

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

/-! ## The code -/

def b0 : Program := ⸨prog|
sg_try:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rsi, %rbx
  movq %rdi, %rbp
  movq %rdx, %r13
  movl 12(%rbx), %eax
  movq 8(%rbp), %rcx
  cmpq %rcx, %rax
  cmovaq %rcx, %rax
  movl %eax, (%rsp)
  xorl %r12d, %r12d⸩

def b1 : Program := ⸨prog|
sg_try__cg:
  cmpl (%rsp), %r12d
  jae sg_try__pins
  movl (%r13,%r12,8), %edi
  movq %r12, %rsi
  shlq $6, %rsi
  addq 16(%rbx), %rsi
  movl (%rbx), %edx
  movl 4(%rbx), %ecx
  callq sg_cert_guard
  testl %eax, %eax
  je sg_try__no
  addq $1, %r12
  jmp sg_try__cg⸩

def b2 : Program := ⸨prog|
sg_try__pins:
  movq %rbp, %rdi
  callq dm_tp_guard
  testl %eax, %eax
  je sg_try__no
  cmpl $0, 8(%rbx)
  je sg_try__types
  movl 0(%rbp), %edi
  callq pin_term_guard
  testl %eax, %eax
  je sg_try__no⸩

def b3 : Program := ⸨prog|
sg_try__types:
  movq %rbp, %rdi
  callq dm_tp_check
  testl %eax, %eax
  je sg_try__no
  movl 8(%rbx), %edi
  testl %edi, %edi
  je sg_try__certs
  movl 0(%rbp), %esi
  xorl %edx, %edx
  callq defeq
  testl %eax, %eax
  je sg_try__no⸩

def b4 : Program := ⸨prog|
sg_try__certs:
  xorl %r12d, %r12d⸩

def b5 : Program := ⸨prog|
sg_try__cc:
  cmpl (%rsp), %r12d
  jae sg_try__len
  movl (%r13,%r12,8), %edi
  movq %r12, %rsi
  shlq $6, %rsi
  addq 16(%rbx), %rsi
  movl (%rbx), %edx
  movl 4(%rbx), %ecx
  callq sg_cert_check
  testl %eax, %eax
  je sg_try__no
  addq $1, %r12
  jmp sg_try__cc⸩

def b6 : Program := ⸨prog|
sg_try__len:
  movl 12(%rbx), %eax
  cmpq 8(%rbp), %rax
  jne sg_try__no
  movl $1, %eax
  jmp sg_try__out⸩

def b7 : Program := ⸨prog|
sg_try__no:
  xorl %eax, %eax⸩

def b8 : Program := ⸨prog|
sg_try__out:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- **The text of `sg_try`.** -/
def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8

/-! ## The facts of a call, by name -/

/-- The data of the attempt that a call asks for. -/
def dOf [XHost] (A : ArmsIR) (x : AArgsR A TryA) : GD where
  V := fvxR A x
  fl := x.a.b.fl
  s := x.a.k.s
  Q := x.a.k.Q
  up := upOf x.a.k x.a.b.q
  tps := ConLecheX86.Prove.F9.PinsC.C16.tpsOf x.a.b.q x.a.b.f
  ps := x.a.sps

/-- The address of the op block. -/
abbrev blk (W : BitVec 64) (a : TryA) : BitVec 64 := ConLecheX86.Prove.F9.PinsC.C16.blkAddr W a.b.k a.b.f

/-- The number of pairs the two loops go over. -/
abbrev mOf (a : TryA) : Nat := min a.k.Q.length a.sps.length

variable [XHost] (A : ArmsIR) (W S : BitVec 64)

/-- **What a call of `sg_try` gives**, by name. -/
structure ArgOK (x : AArgsR A TryA) (t : MachineData) : Prop where
  hS : x.S = S
  r14 : t.regs.r14.toBitVec = x.S
  r15 : t.regs.r15.toBitVec = x.B
  rdi : t.regs.rdi.toBitVec = blk W x.a
  rsi : t.regs.rsi.toBitVec = x.a.T
  rdx : t.regs.rdx.toBitVec = x.a.P
  k8 : x.a.b.k < 8
  f11 : x.a.b.f < opN
  par : x.σ.pst.parsed[x.a.b.k]? = some x.a.b.q
  ff : x.a.b.f = x.a.k.f
  task : TaskOK A x.σ x.a.k
  flo : FlOK (stOR A x.σ) (fvxR A x) x.a.b.fl
  spL : ∀ h ∈ x.a.sps, LiveER A x.σ h
  sp8 : x.a.sps.length ≤ 8
  spn : x.a.sps.length = (x.a.b.q.proofs.getD x.a.b.f []).length
  own : x.a.own = false → x.a.sps = x.a.b.q.proofs.getD x.a.b.f [] ∧ x.a.P = blk W x.a + 32#64
  lo : A.LoOK x.g x.lo
  room : x.lo.toNat + 1280 ≤ t.regs.rsp.toBitVec.toNat
  acc : A.Acc x.S x.B ∧ DeclRd x.S x.d
  rdT : RdOK x.a.T 32
  rdP : x.a.own = true → RdOK x.a.P (8 * x.a.sps.length)
  area : StackArea x.lo t.regs.rsp.toBitVec
  al : t.regs.rsp.toBitVec.toNat % 16 = 8

theorem argOK {x : AArgsR A TryA} {t : MachineData} (hargs : (tryA A W S).args x t.noMem)
    (hacc : (tryA A W S).acc x t.noMem) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) : ArgOK A W S x t := by
  obtain ⟨h14, h15, ⟨hS, ⟨h1, h2, h3, h4⟩, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, hlo, hn⟩ := hargs
  obtain ⟨ha, ⟨hT, hP⟩, hsa⟩ := hacc
  exact ⟨hS, h14, h15, h1, h5, h6, h2, h3, h4, h7, h8, h9, h10, h11, h12, h13, hlo, hn, ha, hT, hP, hsa, hal⟩

/-! ## The cuts -/

/-- **What every cut keeps of the state**: only the core changed, grown from the call's, the layout admits the stack
bottom and presents the call's view. -/
structure Keep (x : AArgsR A TryA) (σ : DS A.C) (g : A.G) : Prop where
  same : σ = { x.σ with core := σ.core }
  grows : A.Grows x.σ x.g σ g
  lo : A.LoOK g x.lo
  fv : A.fv σ g = fvxR A x

/-- **The registers at every cut after the entry.** -/
structure Regs (x : AArgsR A TryA) (t s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec + 40#64 = t.regs.rsp.toBitVec
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  df : s.df = false
  kept : Kept t s
  rbx : s.regs.rbx.toBitVec = x.a.T
  rbp : s.regs.rbp.toBitVec = blk W x.a
  r13 : s.regs.r13.toBitVec = x.a.P

/-- **The memory at every cut after the entry.** -/
def MemF (x : AArgsR A TryA) (R : SepProp) (ra : Int64) (t : MachineData) (σ : DS A.C) (g : A.G) (r : BitVec 64) :
    SepProp :=
  ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    (r ↦₃₂ BitVec.ofNat 32 (mOf x.a)) ∗ memRegion (r + 4#64) 4 ∗ memRegion x.lo (r.toNat - x.lo.toNat) ∗
    ((ACellsR A x.S x.B x.d σ g ∗ TryX S x.a) ∗ R)

/-- The cuts of `sg_try`: a state and a layout, and the loops' index. -/
inductive Cut (D G : Type) where
  | entry
  | cg (σ : D) (g : G) (i : Nat)
  | pins (σ : D) (g : G)
  | types (σ : D) (g : G)
  | cc (σ : D) (g : G) (i : Nat)

/-- **The cut table of `sg_try`.** -/
def cuts (x : AArgsR A TryA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut (DS A.C) A.G) where
  lab
    | .entry => "sg_try"
    | .cg .. => "sg_try__cg"
    | .pins .. => "sg_try__pins"
    | .types .. => "sg_try__types"
    | .cc .. => "sg_try__cc"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx
    | .cg σ g i => fun s => Regs A W x t s ∧ Keep A x σ g ∧ s.regs.r12.toBitVec = BitVec.ofNat 64 i ∧ i ≤ mOf x.a ∧
        rCg A.C (dOf A x) 0 x.σ.core = rCg A.C (dOf A x) i σ.core
    | .pins σ g => fun s => Regs A W x t s ∧ Keep A x σ g ∧
        rCg A.C (dOf A x) 0 x.σ.core = aCg A.C (dOf A x) true σ.core
    | .types σ g => fun s => Regs A W x t s ∧ Keep A x σ g ∧
        rCg A.C (dOf A x) 0 x.σ.core = aPg A.C (dOf A x) true σ.core
    | .cc σ g i => fun s => Regs A W x t s ∧ Keep A x σ g ∧ s.regs.r12.toBitVec = BitVec.ofNat 64 i ∧ i ≤ mOf x.a ∧
        rCg A.C (dOf A x) 0 x.σ.core = rCc A.C (dOf A x) i σ.core
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((tryA A W S).pre x t.noMem ∗ R))
    | .cg σ g _ => fun s => SepProp.Satisfies (MemF A S x R ra t σ g s.regs.rsp.toBitVec)
    | .pins σ g => fun s => SepProp.Satisfies (MemF A S x R ra t σ g s.regs.rsp.toBitVec)
    | .types σ g => fun s => SepProp.Satisfies (MemF A S x R ra t σ g s.regs.rsp.toBitVec)
    | .cc σ g _ => fun s => SepProp.Satisfies (MemF A S x R ra t σ g s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 100
    | .cg _ _ i => fun _ => 90 - i
    | .pins .. => fun _ => 60
    | .types .. => fun _ => 50
    | .cc _ _ i => fun _ => 40 - i

/-! ## What the cuts' facts give -/

variable {A W S} {x : AArgsR A TryA} {t : MachineData}

theorem ArgOK.ns8 (h : ArgOK A W S x t) : x.a.k.Q.length ≤ 8 := h.task.2.2.1

theorem ArgOK.m8 (h : ArgOK A W S x t) : mOf x.a ≤ 8 := by
  exact Nat.le_trans (Nat.min_le_right _ _) h.sp8

/-- The entry's state. -/
theorem Keep.init (h : ArgOK A W S x t) : Keep A x x.σ x.g := ⟨rfl, A.grows_refl _ _, h.lo, rfl⟩

/-- **A step of the core's state.** -/
theorem Keep.step (hFL : DmCertCheck.FvLiftR A) {σ σ' : DS A.C} {g g' : A.G} (h : Keep A x σ g)
    (hs : σ' = { σ with core := σ'.core }) (hg : A.Grows σ g σ' g') : Keep A x σ' g' := by
  refine ⟨?_, A.grows_trans h.grows hg, A.lo_grows _ _ _ _ _ hg h.lo, (core_fv hFL hs hg).trans h.fv⟩
  rw [hs, h.same]

theorem Keep.ans {σ σ' : DS A.C} {g : A.G} (h : Keep A x σ g) (m : EnvV → WM A.C.CS Bool) {b : Bool}
    (hm : coreM A (m (A.fv σ g)) σ = .ok (b, σ')) :
    m (fvxR A x) σ.core = .ok (b, σ'.core) ∧ σ' = { σ with core := σ'.core } := by
  rw [← h.fv]; exact liftC_ok hm

theorem Keep.pst {σ : DS A.C} {g : A.G} (h : Keep A x σ g) : σ.pst = x.σ.pst := by rw [h.same]

theorem Keep.blk (ha : ArgOK A W S x t) {σ : DS A.C} {g : A.G} (h : Keep A x σ g) :
    BlkOK A W σ x.a.b.k x.a.b.f x.a.b.q (blk W x.a) :=
  ⟨rfl, ha.k8, ha.f11, by rw [h.pst]; exact ha.par⟩

theorem Keep.flo (hGE : DivModPin.GrowsExt A) (ha : ArgOK A W S x t) {σ : DS A.C} {g : A.G} (h : Keep A x σ g) :
    FlOK (stOR A σ) (A.fv σ g) x.a.b.fl := by
  rw [h.fv]; exact FlOK.grows hGE h.grows ha.flo

theorem Keep.task (ha : ArgOK A W S x t) {σ : DS A.C} {g : A.G} (h : Keep A x σ g) : TaskOK A σ x.a.k :=
  TaskOK.grows h.grows ha.task

theorem Keep.prf (ha : ArgOK A W S x t) {σ : DS A.C} {g : A.G} (h : Keep A x σ g) {i : Nat}
    (hi : i < x.a.sps.length) : LiveER A σ x.a.sps[i] :=
  LiveER.grows A h.grows (ha.spL _ (List.getElem_mem hi))

/-- The stack at a cut: the frame may be read and written, the callees' area is below it. -/
theorem stk (h : ArgOK A W S x t) {r : BitVec 64} (hr : r + 40#64 = t.regs.rsp.toBitVec) :
    RdOK r 48 ∧ WrOK r 48 ∧ StackArea x.lo r ∧ r.toNat % 16 = 0 ∧ x.lo.toNat + 1240 ≤ r.toNat ∧
      r.toNat + 48 ≤ 2 ^ 64 := by
  have hrt := t.regs.rsp.toBitVec.isLt
  have hroom := h.room
  have hal := h.al
  have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = r := by rw [← hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hn : r.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [← e]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hg := h.area.guard (slack := 40) (by lia)
  unfold StackAt at hg
  rw [e] at hg
  have hb := h.area.below (n := 40) (by lia)
  rw [e] at hb
  exact ⟨hg.1, hg.2, hb, by lia, by lia, by have := h.area.2.1; lia⟩

/-- The attempt's stored value and pin: none where the task has no stored value. -/
theorem up_none (hu : x.a.k.u = none) : (dOf A x).up = none :=
  (congrArg (Option.map fun u => (u, x.a.b.q.pins.getD x.a.k.f 0)) hu).trans rfl

/-- The attempt's stored value and pin. -/
theorem up_some (ha : ArgOK A W S x t) {u : Handle} (hu : x.a.k.u = some u) :
    (dOf A x).up = some (u, x.a.b.q.pins.getD x.a.b.f 0) := by
  rw [ha.ff]
  exact (congrArg (Option.map fun u => (u, x.a.b.q.pins.getD x.a.k.f 0)) hu).trans rfl

/-- The checks' loop at its end: the answer is whether the two lengths agree. -/
theorem cc_end {i : Nat} (h : i = mOf x.a) {c : A.C.CS} :
    rCc A.C (dOf A x) i c = .ok (decide (x.a.k.Q.length = x.a.sps.length), c) := cc_stop (d := dOf A x) h

/-- The rests of the model at a state give the contract's model run. -/
theorem model_of {σ : DS A.C} {g : A.G} (h : Keep A x σ g) {b : Bool}
    (hm : rCg A.C (dOf A x) 0 x.σ.core = .ok (b, σ.core)) :
    coreM A (gateTryHF2 A.C (fvxR A x) x.a.b.fl x.a.k.s x.a.k.Q (upOf x.a.k x.a.b.q)
      (ConLecheX86.Prove.F9.PinsC.C16.tpsOf x.a.b.q x.a.b.f) x.a.sps) x.σ = .ok (b, σ) := by
  have h1 := liftC_of (σ := x.σ) ((congrFun (rCg_zero (C := A.C) (d := dOf A x)) x.σ.core).trans hm)
  rw [← h.same] at h1
  exact h1

/-! ## What the code reads -/

omit [XHost] in
theorem zero64 : (0 : BitVec 64) = 0#64 := rfl

omit [XHost] in
/-- The low half of a handle's word. -/
theorem lo32 {h : Nat} : ((BitVec.ofNat 64 h >>> (8 * 0)).setWidth 32 : BitVec 32) = BitVec.ofNat 32 h := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- A 32-bit word, zero-extended, is its handle. -/
theorem zx32 {h : Nat} (hh : h < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 h)).toNat = h := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

/-- **The words of the op block through a cut's view**: the block may be read; its word 0 is the pin, its word 1 the
number of proofs, its words from 4 on the proofs. -/
theorem blk_words {T2 : Tables2} (hV : PinsVIR A T2 W) (ha : ArgOK A W S x t) {σ : DS A.C} {g : A.G}
    (hk : Keep A x σ g) (hH : VHeldR A x.S x.B σ g) :
    RdOK (blk W x.a) 128 ∧ ∀ (P R : SepProp), (P ⊢ A.V x.S x.B σ g ∗ R) →
      MemRd (Satisfies P) (blk W x.a) .W32 (BitVec.ofNat 32 (x.a.b.q.pins.getD x.a.b.f 0)) ∧
      MemRd (Satisfies P) (blk W x.a + 8#64) .W64 (BitVec.ofNat 64 x.a.sps.length) ∧
      ∀ i (h : i < (x.a.b.q.proofs.getD x.a.b.f []).length),
        MemRd (Satisfies P) (blk W x.a + 32#64 + BitVec.ofNat 64 (8 * i)) .W32
          (BitVec.ofNat 32 (x.a.b.q.proofs.getD x.a.b.f [])[i]) := by
  obtain ⟨recs, hr, hW, hrd, hmr⟩ := blk_rd hV hk.lo hH
  obtain ⟨w0, w1, -, hl8, -, w4, -⟩ := blk_ok hr (hk.blk ha)
  rw [zero64] at w0 w1
  have hk8 := ha.k8
  have hf : x.a.b.f < 11 := Nat.lt_of_lt_of_le ha.f11 (by decide)
  refine ⟨?_, fun P R hP => ⟨?_, ?_, fun i hi => ?_⟩⟩
  · have h := (hrd ha.acc.1).sub (2048 * x.a.b.k + 128 + 128 * x.a.b.f) 128 (by lia)
    exact h
  · have h := hmr P R (256 * x.a.b.k + 16 + 16 * x.a.b.f) 0 .W32 (by lia) (by decide) hP
    rw [w0] at h
    have e := blkAddr_word W x.a.b.k x.a.b.f 0
    rw [Nat.add_zero] at e
    rw [← e, lo32] at h
    simpa only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h
  · have h := hmr P R (256 * x.a.b.k + 16 + 16 * x.a.b.f + 1) 0 .W64 (by lia) (by decide) hP
    rw [w1, ← ha.spn, ← blkAddr_word W x.a.b.k x.a.b.f 1] at h
    simpa using h
  · have h := hmr P R (256 * x.a.b.k + 16 + 16 * x.a.b.f + 4 + i) 0 .W32 (by lia) (by decide) hP
    have w := w4 i hi
    rw [zero64] at w
    rw [w] at h
    have e := blkAddr_word W x.a.b.k x.a.b.f (4 + i)
    rw [← Nat.add_assoc] at e
    rw [← e, lo32] at h
    have e2 : ConLecheX86.Prove.F9.PinsC.C16.blkAddr W x.a.b.k x.a.b.f + BitVec.ofNat 64 (8 * (4 + i)) +
        BitVec.ofNat 64 0 = blk W x.a + 32#64 + BitVec.ofNat 64 (8 * i) := by
      rw [show 8 * (4 + i) = 32 + 8 * i from by lia, BitVec.add_assoc, BitVec.add_assoc]
      congr 1
      rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat,
        Nat.add_zero]
    rwa [e2] at h

/-- **The word of the proof `i`**, in the caller's frame or in the op block. -/
theorem prf_rd {T2 : Tables2} (hV : PinsVIR A T2 W) (ha : ArgOK A W S x t) {σ : DS A.C} {g : A.G}
    (hk : Keep A x σ g) (hH : VHeldR A x.S x.B σ g) {i : Nat} (hi : i < x.a.sps.length) :
    RdOK (x.a.P + BitVec.ofNat 64 (8 * i)) 4 ∧ ∀ (P R : SepProp), (P ⊢ A.V x.S x.B σ g ∗ TryX S x.a ∗ R) →
      MemRd (Satisfies P) (x.a.P + BitVec.ofNat 64 (8 * i)) .W32 (BitVec.ofNat 32 x.a.sps[i]) := by
  cases ho : x.a.own with
  | true =>
    refine ⟨(ha.rdP ho).sub (8 * i) 4 (by lia), fun P R hP => ?_⟩
    have h1 : P ⊢ (x.a.P ↦₆₄* prfWords x.a.sps) ∗ (A.V x.S x.B σ g ∗ TaskCells x.a.T S x.a.k ∗ R) := by
      refine entails_trans hP (Entails.of_eq ?_)
      unfold TryX
      rw [ho]
      simp only [↓reduceIte]
      ac_rfl
    have h2 := MemRd.of_words64_word (w := .W32) (o := 0) (j := i) h1 (by decide)
      (by rw [List.length_map]; exact hi)
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      Option.getD_some, lo32] at h2
    simpa using h2
  | false =>
    obtain ⟨e1, e2⟩ := ha.own ho
    obtain ⟨h1, h2⟩ := blk_words hV ha hk hH
    have hi' : i < (x.a.b.q.proofs.getD x.a.b.f []).length := by rw [← ha.spn]; exact hi
    have h8 := ha.sp8
    refine ⟨?_, fun P R hP => ?_⟩
    · have h := h1.sub (32 + 8 * i) 4 (by lia)
      rw [e2, BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, BitVec.ofNat_add_ofNat]
      exact h
    · have h := (h2 P _ hP).2.2 i hi'
      rw [e2]
      have e3 : x.a.sps[i] = (x.a.b.q.proofs.getD x.a.b.f [])[i] := by
        congr 1
      rw [e3]; exact h

/-- **The pin of the block is a live term** of a cut's state. -/
theorem pin_live {T2 : Tables2} (hP : PinsCIR A T2) (hV : PinsVIR A T2 W) (ha : ArgOK A W S x t) {σ : DS A.C}
    {g : A.G} (hk : Keep A x σ g) (hH : VHeldR A x.S x.B σ g) : LiveER A σ (x.a.b.q.pins.getD x.a.b.f 0) := by
  obtain ⟨recs, hr, -, -, -⟩ := blk_rd hV hk.lo hH
  have hq : σ.pst.parsed[x.a.b.k]? = some x.a.b.q := (hk.blk ha).2.2.2
  obtain ⟨ps, -, hd⟩ := blk_dec hV hk.lo hH hq
  have hpk : x.a.b.k < σ.pst.parsed.size := by
    rcases Nat.lt_or_ge x.a.b.k σ.pst.parsed.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hq; cases hq
  have he : σ.pst.parsed[x.a.b.k] = x.a.b.q := by
    rw [Array.getElem?_eq_getElem hpk] at hq; exact Option.some.inj hq
  have hl := (hr.2.2 _ hpk).2.1
  rw [he] at hl
  have hf := ha.f11
  simp only [Pins.decSet, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
  obtain ⟨-, -, lp, hp, -⟩ := hd
  have hll := ConLecheX86.Prove.F9.Pin.mapM_some_length hp
  have h1 := DivModPinModel.mapM_getD hp 0 (.bvar 0) (i := x.a.b.f) (by simp only [opN] at hf; lia)
  exact live_of_dec hP (wf_of_held hP hk.lo hH) h1

omit [XHost] in
/-- The address of the statement record `i`. -/
theorem rec_addr {S : BitVec 64} {i0 i : Nat} {r : BitVec 64} (h : r = BitVec.ofNat 64 i) :
    slotAddr S i0 + r <<< 6 = slotAddr S (i0 + 16 * i) := by
  subst h
  unfold slotAddr
  have e : (BitVec.ofNat 64 i) <<< 6 = BitVec.ofNat 64 (64 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    lia
  rw [e, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 2; lia

/-- **The substitution in the registers** that the task's words load. -/
theorem sb_regs {σ : DS A.C} {k : Task} (h : TaskOK A σ k) :
    SbRegs A σ k.s (BitVec.setWidth 64 (BitVec.ofNat 32 (sbC k.s)))
      (BitVec.setWidth 64 (BitVec.ofNat 32 (sbV k.s))) := by
  have h1 := h.1
  cases hs : k.s with
  | none => rfl
  | some cv =>
    rw [hs] at h1
    exact ⟨zx32 (A.live_lt h1.2.1.1), zx32 (A.live_lt h1.2.2.1), h1.1, h1.2.1, h1.2.2⟩

omit [XHost] in
/-- The loops' compare: both numbers are small. -/
theorem ult_lt {a b : Nat} (hA : a ≤ 8) (hb : b ≤ 8) :
    ((BitVec.setWidth 32 (BitVec.ofNat 64 a)).ult (BitVec.ofNat 32 b)) = decide (a < b) := by
  have ea : (BitVec.setWidth 32 (BitVec.ofNat 64 a)).toNat = a := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  have eb : (BitVec.ofNat 32 b).toNat = b := by
    simp only [BitVec.toNat_ofNat]; lia
  simp only [BitVec.ult, ea, eb]

omit [XHost] in
/-- The address of the proof's word as the code forms it. -/
theorem prf_addr {P r : BitVec 64} {i : Nat} (h : r = BitVec.ofNat 64 i) :
    P + r * 8#64 = P + BitVec.ofNat 64 (8 * i) := by
  rw [h]; congr 1; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
/-- The loops' index after its step. -/
theorem idx_succ {r : BitVec 64} {i : Nat} (h : r = BitVec.ofNat 64 i) : r + 1#64 = BitVec.ofNat 64 (i + 1) := by
  rw [h, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]

omit [XHost] in
/-- An answer 0 is `false`. -/
theorem ans_false {b : Bool} {w : BitVec 32} (h : w ≠ 0#32 ↔ b = true) (h0 : w = 0#32) : b = false := by
  cases b with
  | false => rfl
  | true => exact absurd h0 (h.mpr rfl)

omit [XHost] in
/-- An answer that is not 0 is `true`. -/
theorem ans_true {b : Bool} {w : BitVec 32} (h : w ≠ 0#32 ↔ b = true) (h0 : (w == 0#32) = false) : b = true :=
  h.mp (by simpa using h0)

omit [XHost] in
/-- The answer 0 in the return register. -/
theorem res_no : (BitVec.setWidth 32 (0#64 : BitVec 64) ≠ 0#32) ↔ false = true := by decide

omit [XHost] in
/-- The answer 1 in the return register. -/
theorem res_yes : (BitVec.setWidth 32 (1#64 : BitVec 64) ≠ 0#32) ↔ true = true := by decide

omit [XHost] in
/-- The word `m`: the smaller of the two lengths. -/
theorem min_word {ns np : Nat} (h1 : ns ≤ 8) (h2 : np ≤ 8) :
    BitVec.setWidth 32 (if (BitVec.ofNat 64 np).ult (BitVec.setWidth 64 (BitVec.ofNat 32 ns)) = true then
      BitVec.ofNat 64 np else BitVec.setWidth 64 (BitVec.ofNat 32 ns)) = BitVec.ofNat 32 (min ns np) := by
  have ea : (BitVec.setWidth 64 (BitVec.ofNat 32 ns)).toNat = ns := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  have eb : (BitVec.ofNat 64 np).toNat = np := by
    simp only [BitVec.toNat_ofNat]; lia
  have e : (BitVec.ofNat 64 np).ult (BitVec.setWidth 64 (BitVec.ofNat 32 ns)) = decide (np < ns) := by
    simp only [BitVec.ult, ea, eb]
  rw [e]
  apply BitVec.eq_of_toNat_eq
  by_cases h : np < ns
  · rw [decide_eq_true h, ite_eq_left rfl, Nat.min_eq_right (Nat.le_of_lt h), BitVec.toNat_setWidth, eb,
      BitVec.toNat_ofNat]
  · rw [decide_eq_false h, ite_eq_right (by decide), Nat.min_eq_left (Nat.le_of_not_lt h), BitVec.toNat_setWidth, ea,
      BitVec.toNat_ofNat]

/-- The stored value in the register that the task's word 8 loads. -/
theorem u_reg {σ : DS A.C} {k : Task} {u : Handle} (hu : k.u = some u) (hl : LiveER A σ u) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 (k.u.getD 0))).toNat = u := by
  rw [hu, Option.getD_some]
  exact zx32 (A.live_lt hl.1)

/-- The task's word 8 is 0: the task has no stored value. -/
theorem u_none {σ : DS A.C} {k : Task} (h : TaskOK A σ k) (h0 : BitVec.ofNat 32 (k.u.getD 0) = 0#32) :
    k.u = none := by
  cases hu : k.u with
  | none => rfl
  | some u =>
    obtain ⟨h1, h2⟩ := h.2.1 u hu
    have h3 := A.live_lt h2.1
    rw [hu, Option.getD_some] at h0
    have h4 := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h4
    exact absurd ((Nat.mod_eq_of_lt h3).symm.trans h4) h1

omit [XHost] in
/-- The task's word 8 is not 0: it is the stored value. -/
theorem u_some {k : Task} (h0 : (BitVec.ofNat 32 (k.u.getD 0) == 0#32) = false) : ∃ u, k.u = some u := by
  cases hu : k.u with
  | none => rw [hu] at h0; cases h0
  | some u => exact ⟨u, rfl⟩

omit [XHost] in
/-- The compare of the two lengths. -/
theorem len_eq {a b : Nat} (hA : a ≤ 8) (hb : b ≤ 8) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 a) = BitVec.ofNat 64 b) ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
    lia
  · intro h
    subst h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    lia

/-! ## The frame -/

omit [XHost] in
/-- The stack area at the call: what the frame takes of it, and the callees' part. -/
theorem frame_area {lo r u : BitVec 64} (hr : r + 40#64 = u) (h : lo.toNat + 40 ≤ u.toNat) :
    memRegion lo (u.toNat - lo.toNat) =
      memRegion lo (r.toNat - lo.toNat) ∗ memRegion r 4 ∗ memRegion (r + 4#64) 4 ∗ memRegion (r + 8#64) 8 ∗
        memRegion (r + 16#64) 8 ∗ memRegion (r + 24#64) 8 ∗ memRegion (r + 32#64) 8 := by
  rw [ConLecheX86.Prove.F9.Decl.stack_split (n := 40) h]
  have e : u - BitVec.ofNat 64 40 = r := by rw [← hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, memRegion_split r 4 36 (by lia), memRegion_split _ 4 32 (by lia), memRegion_split _ 8 24 (by lia),
    memRegion_split _ 8 16 (by lia), memRegion_split _ 8 8 (by lia)]
  have e1 : r + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 8#64 + BitVec.ofNat 64 8 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 16#64 + BitVec.ofNat 64 8 = r + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r + 24#64 + BitVec.ofNat 64 8 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4]

omit [XHost] in
/-- The same split, from the call's stack pointer down (the addresses the pushes write). -/
theorem frame_top {lo u : BitVec 64} (h : lo.toNat + 40 ≤ u.toNat) :
    memRegion lo (u.toNat - lo.toNat) =
      memRegion lo ((u - 40#64).toNat - lo.toNat) ∗ memRegion (u - 40#64) 4 ∗ memRegion (u - 36#64) 4 ∗
        memRegion (u - 32#64) 8 ∗ memRegion (u - 24#64) 8 ∗ memRegion (u - 16#64) 8 ∗ memRegion (u - 8#64) 8 := by
  rw [frame_area (r := u - 40#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) h]
  have e1 : u - 40#64 + 4#64 = u - 36#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : u - 40#64 + 8#64 = u - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : u - 40#64 + 16#64 = u - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : u - 40#64 + 24#64 = u - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : u - 40#64 + 32#64 = u - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5]

/-- The memory of a call. -/
theorem try_pre (x : AArgsR A TryA) (t : MachineData) :
    (tryA A W S).pre x t = ((ACellsR A x.S x.B x.d x.σ x.g ∗ TryX S x.a) ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) := rfl

omit [XHost] in
/-- The room of a callee below the frame. -/
theorem need_ok {lo r n : Nat} (h : lo + 1240 ≤ r) (hn : n ≤ 1232) : lo + (n + 8) ≤ r := by lia

omit [XHost] in
theorem noMem_rsp (t : MachineData) : t.noMem.regs.rsp = t.regs.rsp := rfl

/-! ## A call and a return -/

/-- **A call of a test of `sg_try`** from a cut's registers and memory: the answer `b` in `rax`, the grown state, the
same registers and frame. -/
theorem wpS_try {α : Type} {sig : ASigR A α Bool} {m : AArgsR A α → Except Exit (Bool × DS A.C)} {e : Int64}
    (hc : (amCR A sig m).Meets 0 e) {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {s : MachineData} {P R : SepProp} {ra : Int64} {n : Nat} {σ : DS A.C} {g : A.G}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    (ha : ArgOK A W S x t) (hr : Regs A W x t s) (hk : Keep A x σ g) (hn : sig.need ≤ 1232)
    (hres : ∀ v σ' s, sig.res v σ' s → resZ v σ' s) (a : α)
    (hregs : sig.regs ⟨x.S, x.B, x.d, σ, g, x.lo, a⟩ (callEntry s 0).noMem)
    (hmem : P ⊢ MemF A S x R ra t σ g s.regs.rsp.toBitVec)
    (hret : ∀ (s' : MachineData) (b : Bool) (σ' : DS A.C) (g' : A.G),
      m ⟨x.S, x.B, x.d, σ, g, x.lo, a⟩ = .ok (b, σ') →
      ((BitVec.setWidth 32 s'.regs.rax.toBitVec ≠ 0#32) ↔ b = true) → A.Grows σ g σ' g' →
      VHeldR A x.S x.B σ' g' →
      wpS rest Q (fun a s' => Runs a s' ((cuts A W S x R ra t).Tgt ((tryA A W S).Outcome 0 x R ra t) n))
        (afterCall s s') (Satisfies (MemF A S x R ra t σ' g' s.regs.rsp.toBitVec))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun a s' => Runs a s' ((cuts A W S x R ra t).Tgt ((tryA A W S).Outcome 0 x R ra t) n)) s (Satisfies P) := by
  obtain ⟨hrd, hwr, hsa, hal, hroom, h48⟩ := stk ha hr.rsp
  refine wpS_callA A hc htgt ⟨x.S, x.B, x.d, σ, g, x.lo, a⟩ ?Fr ?hmem hal hr.df (by rw [hr.r14]; exact ha.r14)
    (by rw [hr.r15]; exact ha.r15) hregs hk.lo ?need ha.acc hsa ?hend ?hret
  case hmem =>
    refine entails_trans hmem ?_
    simp only [MemF]
    xent
  case need => exact need_ok hroom hn
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans hr.r14 hr.r15 hr.kept, by xdrop hm'⟩))
  case hret =>
    intro s' v σ' g' hm hv hg hlo
    refine fun mm hmm => hret s' v σ' g' hm (hres v σ' (afterCall s s').noMem hv) hg ?_ mm
      (Satisfies.mono ?_ hmm)
    · simp only [ACellsR] at hmm
      exact vheld_ofR A hmm (by xent)
    · simp only [MemF]
      xent

/-- **A return of `sg_try`** with the answer `b` of the whole model run. -/
theorem ret_try {R : SepProp} {ra : Int64} {σ : DS A.C} {g : A.G} {st : MachineData} {b : Bool} {r : BitVec 64}
    (ha : ArgOK A W S x t) (hk : Keep A x σ g) (hm : rCg A.C (dOf A x) 0 x.σ.core = .ok (b, σ.core))
    (hr : r + 40#64 = t.regs.rsp.toBitVec) (hrsp : st.regs.rsp.toBitVec = r + 48#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : (BitVec.setWidth 32 st.regs.rax.toBitVec ≠ 0#32) ↔ b = true)
    (hmem : st.dmem ⊨ MemF A S x R ra t σ g r) : (tryA A W S).Outcome 0 x R ra t ⟨st, ra⟩ := by
  unfold tryA
  refine DmCertCheck.amXC_ret A (v := b) (σ' := σ) (g' := g) (by rw [hrsp, ← hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf hsaved hkept
    (model_of hk hm) hres hk.grows ?_
  have hroom := ha.room
  rw [frame_area hr (by lia), ← hr]
  simp only [MemF] at hmem
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (DmCertCheck.pointsTo32_memRegion _ _))))))) hmem
  xsep hm'

end

end ConLecheX86.F2.Prove.F9.Sg.Try
