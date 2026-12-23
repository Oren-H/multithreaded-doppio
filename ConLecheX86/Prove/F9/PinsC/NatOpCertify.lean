import ConLecheX86.Prove.F9.PinsC.Bridge
import ConLecheX86.Prove.F9.PinsC.NatOpCertifyModel
import ConLecheX86.Prove.F9.ArmsRead
import ConLecheX86Text.F9PinsC1
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import X86WP.Heap.Words

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F1.Decl (DeclCells DeclAcc)

namespace ConLecheX86.Prove.F9.PinsC.NatOpCertify

/-! ## The code -/

def b0 : Program := ⸨prog|
nat_op_certify:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $72, %rsp
  movl %edi, %ebx
  callq nat_op_guard
  testl %eax, %eax
  je cl_decline
  movl 12(%rdx), %r12d
  addq %r14, %r12
  movl (%r12), %r13d
  cmpl $7, %r13d
  ja cl_exhausted
  shlq $5, %rbx
  addq 1080(%r14), %rbx
  xorl %ebp, %ebp⸩

def b1 : Program := ⸨prog|
nat_op_certify__subst:
  cmpl %r13d, %ebp
  jae nat_op_certify__certs
  movl 8(%rbx), %edi
  movl 20(%rbx), %esi
  movl 4(%r12,%rbp,8), %edx
  callq subst_const0
  movl %eax, (%rsp,%rbp,8)
  movl 8(%rbx), %edi
  movl 20(%rbx), %esi
  movl 8(%r12,%rbp,8), %edx
  callq subst_const0
  movl %eax, 4(%rsp,%rbp,8)
  addl $1, %ebp
  jmp nat_op_certify__subst⸩

def b2 : Program := ⸨prog|
nat_op_certify__certs:
  xorl %ebp, %ebp⸩

def b3 : Program := ⸨prog|
nat_op_certify__cert:
  cmpl %r13d, %ebp
  jae nat_op_certify__done
  movl (%rsp,%rbp,8), %edi
  movl 4(%rsp,%rbp,8), %esi
  movl $2, %edx
  callq defeq
  testl %eax, %eax
  je cl_decline
  addl $1, %ebp
  jmp nat_op_certify__cert⸩

def b4 : Program := ⸨prog|
nat_op_certify__done:
  addq $72, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

/-- The blocks above are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F9PinsC1.fn.nat_op_certify := by rfl

/-! ## Hypotheses of the theorem that are not callee contracts -/

/-- A call that changes only the core's state keeps the layout's view. -/
def FvLiftQ [XHost] (A : ArmsI) : Prop :=
  ∀ (σ : DS A.C) (g : A.G) (c : A.C.CS) (g' : A.G), A.Grows σ g { σ with core := c } g' →
    A.fv { σ with core := c } g' = A.fv σ g

/-! ## Word lists and regions -/

theorem words_region (a : BitVec 64) (ws : List (BitVec 64)) (h : 8 * ws.length ≤ 2 ^ 64) :
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length) := by
  induction ws generalizing a with
  | nil => rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons w ws ih =>
    simp only [List.length_cons] at h ⊢
    rw [pointsToWords64_cons, show 8 * (ws.length + 1) = 8 + 8 * ws.length by omega,
      memRegion_split a 8 (8 * ws.length) (by omega)]
    exact sepConj_mono (pointsTo64_memRegion _ _) (ih _ (by omega))

theorem cells_words (a : BitVec 64) (k : Nat) :
    cells a k ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = k⌝ ∗ (a ↦₆₄* ws) := by
  induction k generalizing a with
  | zero =>
    rw [cells_zero]
    refine entails_trans ?_ (sepExists_intro [])
    rw [pointsToWords64_nil]
    exact pure_intro rfl
  | succ k ih =>
    rw [cells_succ]
    refine sepExists_elim (fun v => ?_)
    refine entails_trans (sepConj_mono_right (ih _)) ?_
    rw [sepConj_sepExists]
    refine sepExists_elim (fun ws => ?_)
    refine entails_trans ?_ (sepExists_intro (v :: ws))
    rw [pointsToWords64_cons, sepConj_left_comm, pure_sepConj, pure_sepConj]
    intro h ⟨hl, hh⟩
    exact ⟨by simp [hl], hh⟩

/-- A 72-byte region is 9 words. -/
theorem region_words (a : BitVec 64) (k : Nat) (h : 8 * k ≤ 2 ^ 64) :
    memRegion a (8 * k) ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = k⌝ ∗ (a ↦₆₄* ws) := by
  rw [memRegion_cells a k h]; exact cells_words a k

/-- The stack below the entry `rsp` of `nat_op_certify`: the area below the callees' return slot, the return slot,
the 72-byte frame, the four pushes. -/
theorem stack_layout (lo r : BitVec 64) (h : lo.toNat + 112 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion lo ((r - 112#64).toNat - lo.toNat) ∗ memRegion (r - 112#64) 8 ∗ memRegion (r - 104#64) 72 ∗
        memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  have hr := r.isLt
  rw [ConLecheX86.Prove.F9.Arms.stack_split lo r 112 h]
  congr 1
  rw [memRegion_split _ 8 104 (by omega), memRegion_split _ 72 32 (by omega), memRegion_split _ 8 24 (by omega),
    memRegion_split _ 8 16 (by omega), memRegion_split _ 8 8 (by omega)]
  have e1 : r - BitVec.ofNat 64 112 + BitVec.ofNat 64 8 = r - 104#64 := by bv_omega
  have e2 : r - 104#64 + BitVec.ofNat 64 72 = r - 32#64 := by bv_omega
  have e3 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by bv_omega
  have e4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by bv_omega
  have e5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by bv_omega
  rw [e1, e2, e3, e4, e5]

/-! ## The cut table -/

variable [XHost] (A : ArmsI)

def FrameOK (fw : List (BitVec 64)) (ps : List (Handle × Handle)) : Prop :=
  fw.length = 9 ∧ ∀ i, i < ps.length → (fw.getD i 0#64).toNat % 2 ^ 32 = (ps.getD i (0, 0)).1 ∧
    (fw.getD i 0#64).toNat / 2 ^ 32 = (ps.getD i (0, 0)).2

structure Keep (x : AArgs A RecK) (cv : CValH) (v : Handle) (hh : ReducibilityHint) (N : Name) (j : Nat)
    (σ : DS A.C) (g : A.G) : Prop where
  j7 : j < 7
  dN : (stO A x.σ).decodeN cv.name = some N
  nN : N = natOpNames.getD j .anonymous
  guard : guardM A.C (fvx A x) (.defnInfo cv v hh) N cv.name x.σ.core = .ok (true, x.σ.core)
  core : σ = { x.σ with core := σ.core }
  grows : A.Grows x.σ x.g σ g
  lo : A.LoOK g x.lo
  fv : A.fv σ g = fvx A x

/-- The registers at both loop heads. -/
def HeadRegs (x : AArgs A RecK) (j : Nat) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec + 104#64 = t.regs.rsp.toBitVec ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧ s.regs.rbx.toBitVec = x.d.db + BitVec.ofNat 64 (32 * x.a.k) ∧
    s.regs.r12.toBitVec = x.S + BitVec.ofNat 64 (14336 + 64 * j)

inductive Cut (St G : Type)
  | entry
  | subst (N : Name) (j : Nat) (σ : St) (g : G) (ps : List (Handle × Handle)) (fw : List (BitVec 64))
  | cert (N : Name) (j : Nat) (σ1 σ : St) (g : G) (ps : List (Handle × Handle)) (e : Nat) (fw : List (BitVec 64))

def cuts (x : AArgs A RecK) (cv : CValH) (v : Handle) (hh : ReducibilityHint) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts (Cut (DS A.C) A.G) where
  lab
    | .entry => "nat_op_certify"
    | .subst .. => "nat_op_certify__subst"
    | .cert .. => "nat_op_certify__cert"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧
        Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8
    | .subst N j σ g ps fw => fun s => HeadRegs A x j t s ∧ Keep A x cv v hh N j σ g ∧
        s.regs.rbp.toBitVec = BitVec.ofNat 64 ps.length ∧
        s.regs.r13.toBitVec = BitVec.ofNat 64 (natOpEquations 0 N).length ∧
        ps.length ≤ (natOpEquations 0 N).length ∧
        SubInv A.C N cv.name v x.σ.core ps.length ps σ.core ∧
        (∀ p ∈ ps, (A.LiveH σ p.1 ∧ ((A.C.store σ.core).decodeE p.1).isSome) ∧
          (A.LiveH σ p.2 ∧ ((A.C.store σ.core).decodeE p.2).isSome)) ∧ FrameOK fw ps ∧
        (∃ w, (stO A σ).node? v = some (.e w))
    | .cert N j σ1 σ g ps e fw => fun s => HeadRegs A x j t s ∧ Keep A x cv v hh N j σ g ∧
        s.regs.rbp.toBitVec = BitVec.ofNat 64 e ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 ps.length ∧
        e ≤ ps.length ∧ ps.length ≤ 7 ∧
        NatPins.natEqsH A.C N cv.name v x.σ.core = .ok (ps, σ1.core) ∧
        CertInv A.C (fvx A x) ps σ1.core e σ.core ∧
        (∀ p ∈ ps, (A.LiveH σ p.1 ∧ ((A.C.store σ.core).decodeE p.1).isSome) ∧
          (A.LiveH σ p.2 ∧ ((A.C.store σ.core).decodeE p.2).isSome)) ∧ FrameOK fw ps
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((natOpC A).pre x t.noMem ∗ R))
    | .subst _ _ σ g _ fw => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 104#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 88#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 80#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄* fw) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗
        (ACells A x.S x.B x.d σ g ∗ R))
    | .cert _ _ _ σ g _ _ fw => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 104#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 88#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 80#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄* fw) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗
        (ACells A x.S x.B x.d σ g ∗ R))
  meas
    | .entry => fun _ => 100
    | .subst _ _ _ _ ps _ => fun _ => 20 - ps.length
    | .cert _ _ _ _ _ _ e _ => fun _ => 8 - e

/-! ## Small facts -/

omit [XHost] in
theorem core_trans {C : CoreI} {σ0 σ σ' : DS C} (h1 : σ = { σ0 with core := σ.core })
    (h2 : σ' = { σ with core := σ'.core }) : σ' = { σ0 with core := σ'.core } := by
  have h3 : ({ σ with core := σ'.core } : DS C) = { σ0 with core := σ'.core } := by rw [h1]
  exact h2.trans h3

omit [XHost] in
theorem lo_half (w : BitVec 64) : (BitVec.setWidth 64 (w.setWidth 32)).toNat = w.toNat % 2 ^ 32 := by
  simp only [BitVec.toNat_setWidth]; omega

omit [XHost] in
theorem hi_half (w : BitVec 64) : (BitVec.setWidth 64 ((w >>> 32).setWidth 32)).toNat = w.toNat / 2 ^ 32 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
  have := w.isLt
  rw [Nat.shiftRight_eq_div_pow]; omega

omit [XHost] in
theorem getD_mem {ps : List (Handle × Handle)} {e : Nat} (he : e < ps.length) : ps.getD e (0, 0) ∈ ps := by
  rw [getD_of_lt _ _ he]; exact List.getElem_mem he

omit [XHost] in
/-- A frame word after the two u32 stores of one pair: its low half the first, its high half the second. -/
theorem putW_pair (w0 : BitVec 64) (u0 u1 : BitVec 32) :
    (putW (putW w0 0 .W32 u0) 4 .W32 u1).toNat % 2 ^ 32 = u0.toNat ∧
    (putW (putW w0 0 .W32 u0) 4 .W32 u1).toNat / 2 ^ 32 = u1.toNat := by
  have h1 := toNat_putW w0 0 .W32 u0 (by decide)
  have h2 := toNat_putW (putW w0 0 .W32 u0) 4 .W32 u1 (by decide)
  have hb : Width.bytes .W32 = 4 := rfl
  rw [hb] at h1 h2
  have hP := (putW w0 0 .W32 u0).isLt
  have h0 := u0.isLt
  have h1' := u1.isLt
  have hw := w0.isLt
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.mul_one, Nat.zero_add] at h1 h2
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reducePow] at h1 h2 hP h0 h1' hw ⊢
  constructor <;> omega

omit [XHost] in
/-- The frame after the pair `(a, b)` is stored at index `ps.length`. -/
theorem frameOK_snoc {fw : List (BitVec 64)} {ps : List (Handle × Handle)} (h : FrameOK fw ps)
    (hp : ps.length < 9) (u0 u1 : BitVec 32) (a b : Handle) (ha : u0.toNat = a) (hb : u1.toNat = b) :
    FrameOK (fw.set ps.length (putW (putW (fw.getD ps.length 0#64) 0 .W32 u0) 4 .W32 u1)) (ps ++ [(a, b)]) := by
  obtain ⟨hl, hf⟩ := h
  refine ⟨by rw [List.length_set, hl], fun i hi => ?_⟩
  rw [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_ge i ps.length with hlt | hge
  · have hne : ps.length ≠ i := by omega
    have := hf i hlt
    simp only [List.getD_eq_getElem?_getD] at this ⊢
    rw [List.getElem?_set_ne hne, List.getElem?_append_left hlt]
    exact this
  · have he : i = ps.length := by omega
    subst he
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_self (by omega), Option.getD_some, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self]
    simp only [List.getElem?_cons_zero, Option.getD_some]
    obtain ⟨h1, h2⟩ := putW_pair (fw.getD ps.length 0#64) u0 u1
    exact ⟨h1.trans ha, h2.trans hb⟩

/-! ## Windows into word lists -/

/-- Two u32 cells as one 64-bit word (little-endian). -/
def pack : List (BitVec 32) → List (BitVec 64)
  | u0 :: u1 :: rest => BitVec.ofNat 64 (u0.toNat + u1.toNat * 2 ^ 32) :: pack rest
  | _ => []

omit [XHost] in
theorem pack_lo (u0 u1 : BitVec 32) :
    (BitVec.ofNat 64 (u0.toNat + u1.toNat * 2 ^ 32)).extractLsb' 0 32 = u0 := by
  apply BitVec.eq_of_toNat_eq
  have h0 := u0.isLt; have h1 := u1.isLt
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  have e : (u0.toNat + u1.toNat * 2 ^ 32) % 2 ^ 64 = u0.toNat + u1.toNat * 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
  rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h0]

omit [XHost] in
theorem pack_hi (u0 u1 : BitVec 32) :
    (BitVec.ofNat 64 (u0.toNat + u1.toNat * 2 ^ 32)).extractLsb' 32 32 = u1 := by
  apply BitVec.eq_of_toNat_eq
  have h0 := u0.isLt; have h1 := u1.isLt
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have e : (u0.toNat + u1.toNat * 2 ^ 32) % 2 ^ 64 = u0.toNat + u1.toNat * 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
  rw [e, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt h0, Nat.zero_add, Nat.mod_eq_of_lt h1]

omit [XHost] in
theorem words32_pack (a : BitVec 64) (us : List (BitVec 32)) (h : us.length % 2 = 0) :
    X86WP.Heap.pointsToWords32 a us = (a ↦₆₄* pack us) := by
  induction us using pack.induct generalizing a with
  | case1 u0 u1 rest ih =>
    simp only [List.length_cons] at h
    rw [X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_cons, pack, pointsToWords64_cons,
      pointsTo64_halves, pack_lo, pack_hi, ← ih (a + 8#64) (by omega), sepConj_assoc]
    congr 3
    bv_omega
  | case2 us hne =>
    cases us with
    | nil => rfl
    | cons u rest =>
      cases rest with
      | nil => simp at h
      | cons u1 rest => exact absurd rfl (hne u u1 rest)

omit [XHost] in
theorem pack_length (us : List (BitVec 32)) : (pack us).length = us.length / 2 := by
  induction us using pack.induct with
  | case1 u0 u1 rest ih => simp only [pack, List.length_cons, ih]; omega
  | case2 us hne =>
    cases us with
    | nil => rfl
    | cons u rest =>
      cases rest with
      | nil => simp [pack]
      | cons u1 rest => exact absurd rfl (hne u u1 rest)

omit [XHost] in
theorem pack_getD (us : List (BitVec 32)) (m : Nat) (hm : 2 * m + 1 < us.length) :
    ((pack us).getD m 0#64).toNat = (us.getD (2 * m) 0#32).toNat + (us.getD (2 * m + 1) 0#32).toNat * 2 ^ 32 := by
  induction us using pack.induct generalizing m with
  | case1 u0 u1 rest ih =>
    cases m with
    | zero =>
      have := u0.isLt; have := u1.isLt
      simp only [pack, List.getD_cons_zero, Nat.mul_zero, Nat.zero_add, List.getD_cons_succ, BitVec.toNat_ofNat]
      omega
    | succ m =>
      simp only [List.length_cons] at hm
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
      simp only [pack, List.getD_cons_succ]
      exact ih m (by omega)
  | case2 us hne =>
    cases us with
    | nil => simp at hm
    | cons u rest =>
      cases rest with
      | nil => simp at hm
      | cons u1 rest => exact absurd rfl (hne u u1 rest)

omit [XHost] in
theorem words32_window (a : BitVec 64) (hs : List (BitVec 32)) (b n : Nat) (h : b + 2 * n ≤ hs.length)
    (w : BitVec 64) (hw : a + BitVec.ofNat 64 (4 * b) = w) :
    X86WP.Heap.pointsToWords32 a hs = X86WP.Heap.pointsToWords32 a (hs.take b) ∗
      (w ↦₆₄* pack ((hs.drop b).take (2 * n))) ∗
      X86WP.Heap.pointsToWords32 (w + BitVec.ofNat 64 (8 * n)) (hs.drop (b + 2 * n)) := by
  have hsplit : hs = hs.take b ++ ((hs.drop b).take (2 * n) ++ hs.drop (b + 2 * n)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  conv => lhs; rw [hsplit]
  rw [X86WP.Heap.WordList.words32_append, X86WP.Heap.WordList.words32_append,
    List.length_take_of_le (by omega), List.length_take_of_le (by rw [List.length_drop]; omega), hw,
    words32_pack w ((hs.drop b).take (2 * n)) (by rw [List.length_take_of_le (by rw [List.length_drop]; omega)]; omega),
    show 4 * (2 * n) = 8 * n by omega]

omit [XHost] in
theorem words64_window (a : BitVec 64) (ws : List (BitVec 64)) (i n : Nat) (h : i + n ≤ ws.length)
    (w : BitVec 64) (hw : a + BitVec.ofNat 64 (8 * i) = w) :
    (a ↦₆₄* ws) = (a ↦₆₄* ws.take i) ∗ (w ↦₆₄* (ws.drop i).take n) ∗
      ((w + BitVec.ofNat 64 (8 * n)) ↦₆₄* ws.drop (i + n)) := by
  have hsplit : ws = ws.take i ++ ((ws.drop i).take n ++ ws.drop (i + n)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  conv => lhs; rw [hsplit]
  rw [WordList.words_append, WordList.words_append, List.length_take_of_le (by omega),
    List.length_take_of_le (by rw [List.length_drop]; omega), hw]

omit [XHost] in
theorem nodeE_of_decodeE {st : Store} {h : Handle} {e : Expr} (hd : st.decodeE h = some e) :
    ∃ w, st.node? h = some (.e w) := by
  rw [Store.decodeE] at hd
  cases hv : st.viewE? h with
  | none => simp [hv] at hd
  | some w =>
    refine ⟨w, ?_⟩
    simp only [Store.viewE?] at hv
    split at hv
    · rename_i v hn
      simp only [Option.some.injEq] at hv
      rw [hn, hv]
    · simp at hv

omit [XHost] in
theorem node_of_decodeE {st : Store} {h : Handle} {e : Expr} (hd : st.decodeE h = some e) :
    ∃ ent, st.nodes[h]? = some ent := by
  obtain ⟨w, hw⟩ := nodeE_of_decodeE hd
  obtain ⟨ent, he, -⟩ := ConLecheX86.Prove.Store.node?_eq_some hw
  exact ⟨ent, he⟩

omit [XHost] in
theorem getD_take_drop {α : Type} (l : List α) (i n m : Nat) (d : α) (hm : m < n) (hl : i + n ≤ l.length) :
    ((l.drop i).take n).getD m d = l.getD (i + m) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hm, List.getElem?_drop]

omit [XHost] in
theorem node?_ext {st st' : Store} (hx : st.Ext st') {h : Handle} {n : Node} (hn : st.node? h = some n) :
    st'.node? h = some n := by
  obtain ⟨ent, he, rfl⟩ := ConLecheX86.Prove.Store.node?_eq_some hn
  simp only [Store.node?, hx.nodes h ent he, Option.map_some]

/-! ## Opening the word list a region stands for -/

omit [XHost] in
/-- `sat_open1` with the opened part FIRST in the heap: the 72-byte frame of the prologue stands for nine
words, and the cut names them. -/
theorem sat_open0 {α : Type} {φ : α → Prop} {C : α → SepProp} {F : SepProp} {m : Mem 64}
    (hm : m ⊨ (∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F) : ∃ a, φ a ∧ m ⊨ C a ∗ F := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

/-- `sat_open0` under a WP judgement. -/
theorem wpS_open0 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → X86WP.wpS p Q E s (Satisfies (C a ∗ F))) :
    X86WP.wpS p Q E s (Satisfies ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) :=
  fun m hm => let ⟨a, hφ, hm'⟩ := sat_open0 hm; h a hφ m hm'

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (h : P ⊢ P') (k : X86WP.wpS p Q E s (Satisfies P')) :
    X86WP.wpS p Q E s (Satisfies P) :=
  fun m hm => k m (Satisfies.mono h hm)

omit [XHost] in
/-- **No structural operation has more than seven equations.** The seven names' lists have lengths
`[2, 2, 2, 2, 2, 4, 3]`, so the text's `cmpl $7, %r13d` never gives up on them; the give-up is still proved
for every H area the statement admits. -/
theorem eqs_le7 {j : Nat} (hj : j < 7) : (natOpEquations 0 (natOpNames.getD j .anonymous)).length ≤ 7 := by
  revert j; decide

omit [XHost] in
/-- **The `dat` slot of the entry `j < 7`** (u32 word `12 j + 3` of `nat_op_tbl`, the one `movl 12(%rdx), %r12d`
reads): the byte offset from `S` of the op's EQN area, `14336 + 64 j`. -/
theorem tbl_dat {j : Nat} (hj : j < 7) : (natOpWords.getD (12 * j + 3) 0#32).toNat = 14336 + 64 * j := by
  revert j; decide +kernel

/-! ## The regions -/

section Regions

variable {A} {T : Tables} {k : Nat} (hk : XInfixAt code k)
  (hK : ∀ wk V ci, A.K.natOpArmH wk V ci = NatPins.natOpArmH A.C V ci ci.cv.name)
  (hP : PinsCI A T) (hL : CoreLaws A.C) (hFL : FvLiftQ A) (hGS : GuardSpec A.C T)
  (hVal : ∀ x : AArgs A RecK, RecOK A x.d x.σ x.a → ∀ cv v hh, x.a.r = .defnDecl cv v hh →
    ((stO A x.σ).decodeE v).isSome)
  (hG : (natOpGuardC T).Meets 0 (Kraken.Labels.label! "nat_op_guard"))
  (hS : (substConst0C T).Meets 0 (Kraken.Labels.label! "subst_const0"))
  (hD : (defeqDC A).Meets 0 (Kraken.Labels.label! "defeq"))
  (x : AArgs A RecK) (cv : CValH) (v : Handle) (hh : ReducibilityHint) (hrec : x.a.r = .defnDecl cv v hh)
  (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (natOpC A).args x t) (hacc : (natOpC A).acc x t)
  (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (htr : RdOK tblAddr (4 * natOpWords.length))

include hk hK hFL hD hrec hargs hacc hal in
/-- The certification loop, the epilogue and the return. -/
theorem r_cert (N : Name) (j : Nat) (σ1 σ : DS A.C) (g : A.G) (ps : List (Handle × Handle)) (e : Nat)
    (fw : List (BitVec 64)) :
    (cuts A x cv v hh R ra t).Region ((natOpC A).Outcome 0 x R ra t) (.cert N j σ1 σ g ps e fw) := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf, hkept, hbx, h12⟩, hkp, hbp, h13, hle, h7, hsub, hcert, hlive, hfw⟩ := hpre
  obtain ⟨h14t, h15t, -, hlo0, hneed⟩ := hargs
  obtain ⟨⟨hA, hdacc⟩, hsa⟩ := hacc
  simp only [calleeNeed] at hneed
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15B : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  have hrt := t.regs.rsp.toBitVec.isLt
  have hrsp8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 112 := by rw [← hsp]; bv_omega
  have hroom : x.lo.toNat + 112 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsa8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by rw [hrsp8]; exact hsa.below hroom
  have hstk8 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) := hsa8.guard (by have := hsa8.1; omega)
  have hsr : X86WP.RdOK s.regs.rsp.toBitVec 112 := by
    have h := (hsa.guard (slack := 112) hroom).1
    refine h.within ?_
    rw [show s.regs.rsp.toBitVec - (t.regs.rsp.toBitVec - BitVec.ofNat 64 112) = 8#64 by rw [← hsp]; bv_omega]
    decide
  have hfl := hfw.1
  have he9 : e < 2 ^ 32 := by omega
  have hbpn : s.regs.rbp.toBitVec.toNat = e := by rw [hbp, BitVec.toNat_ofNat]; omega
  xrun hk
  ·
    rename_i hlt
    have hlt' : e < ps.length := by
      rw [h13, hbp] at hlt
      simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_true_eq] at hlt
      omega
    have hidx : BitVec.toNat (s.regs.rbp.toBitVec * 8#64) / 8 = s.regs.rbp.toBitVec.toNat := by
      rw [BitVec.toNat_mul, hbpn]; simp only [BitVec.toNat_ofNat]; omega
    obtain ⟨hfa, hfb⟩ := hfw.2 e hlt'
    have hla := (hlive _ (getD_mem hlt')).1
    have hlb := (hlive _ (getD_mem hlt')).2
    xcallHe hD with (⟨x.S, x.B, x.d, σ, g, x.lo, ⟨2, (ps.getD e (0, 0)).1, (ps.getD e (0, 0)).2⟩⟩ :
      AArgs A DArgs) (frame := F)
    case hd => decide
    case hmem =>
      simp only [defeqDC, amC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
      xnormt
      xent
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      have := hal; rw [← hsp] at this; bv_omega
    case hdf => exact hdf
    case hargs =>
      simp only [defeqDC, amC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨h14S, h15B, ⟨?_, ?_, rfl, hla, hlb⟩, hkp.lo, by rw [Nat.add_zero]; exact hsa8.1⟩
      · rw [hidx, lo_half, hbpn]; exact hfa
      · rw [hi_half, hbpn]; exact hfb
    case hacc =>
      simp only [defeqDC, amC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨⟨hA, hdacc⟩, hsa8⟩
    case hstk => simp only [Reg64s.get64]; exact hstk8
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
    case hret =>
    intro s2 _
    simp only [defeqDC, amC]
    refine wpS_open2 (fun bv p hp => ?_)
    obtain ⟨hm1, hres1, hg1⟩ := hp
    xrun hk
    ·
      xend
      exact Or.inr ⟨giveUpAt_of GiveUp.decline h14 h15 rfl hkept, by xdrop hm⟩
    ·
      rename_i _ hnz
      have hb : bv = true := by
        apply hres1.mp
        simp only [afterCall]
        exact beq_eq_false_iff_ne.mp hnz
      obtain ⟨hd1, hp1⟩ := ConLecheX86.Prove.F9.Arms.liftC_ok hm1
      have hd2 : A.C.defeq (fvx A x) 2 (ps.getD e (0, 0)).1 (ps.getD e (0, 0)).2 σ.core = .ok (true, p.1.core) := by
        rw [← hb, ← hkp.fv]; exact hd1
      have hg1' : A.Grows σ g { σ with core := p.1.core } p.2 := by
        have h := hg1; rw [hp1] at h; exact h
      have hfv1 := hFL σ g p.1.core p.2 hg1'
      xcut (.cert N j σ1 p.1 p.2 ps (e + 1) fw)
      · refine ⟨⟨hsp, h14, h15, rfl, hkept, hbx, h12⟩, ⟨hkp.j7, hkp.dN, hkp.nN, hkp.guard, core_trans hkp.core hp1,
          A.grows_trans hkp.grows hg1, A.lo_grows _ _ _ _ _ hg1 hkp.lo, ?_⟩, ?_, h13, by omega, h7, hsub,
          certInv_step hcert hlt' hd2,
          fun q hq => ⟨⟨A.live_grows hg1 (hlive q hq).1.1, A.dec_grows hg1 (hlive q hq).1.2⟩,
            ⟨A.live_grows hg1 (hlive q hq).2.1, A.dec_grows hg1 (hlive q hq).2.2⟩⟩, hfw⟩
        · rw [hp1, hfv1, hkp.fv]
        · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec + 1#32) = _
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, hbpn]
          omega
      · xnorm_at hm
        xsep hm
      · omega
  ·
    rename_i hge
    have hge' : ps.length ≤ e := by
      rw [h13, hbp] at hge
      simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hge
      omega
    xend
    have hc := certInv_stop hcert hge'
    have hrun := natOpArmH_run hkp.dN hkp.guard hsub hc
    unfold natOpC
    refine amC_ret A (v := ()) (σ' := σ) (g' := g) ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ?_ trivial
      hkp.grows ?_
    · show s.regs.rsp.toBitVec + 112#64 = _
      rw [← hsp]; bv_omega
    · simp only [hrec, defnCI]
      rw [hK]
      unfold liftC
      rw [show (CInfoH.defnInfo cv v hh).cv.name = cv.name from rfl, hrun]
      exact congrArg (fun c => (Except.ok ((), c) : Except Exit (Unit × DS A.C))) hkp.core.symm
    · rw [stack_layout x.lo t.regs.rsp.toBitVec hroom, ← hsp]
      have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (words_region _ fw (by omega)))))))) hm
      rw [hfl] at hm'
      xnormt
      xsep hm'

set_option maxHeartbeats 8000000 in
include hk hP hL hS hrec hargs hacc hal in
/-- The substitution loop. -/
theorem r_subst (N : Name) (j : Nat) (σ : DS A.C) (g : A.G) (ps : List (Handle × Handle))
    (fw : List (BitVec 64)) :
    (cuts A x cv v hh R ra t).Region ((natOpC A).Outcome 0 x R ra t) (.subst N j σ g ps fw) := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf, hkept, hbx, h12⟩, hkp, hbp, h13, hle, hsub, hlive, hfw, hvE⟩ := hpre
  obtain ⟨h14t, h15t, ⟨⟨-, hk32, hkn, hshape, hrecat, hreclive⟩, -⟩, hlo0, hneed⟩ := hargs
  obtain ⟨⟨hA, hdacc⟩, hsa⟩ := hacc
  simp only [calleeNeed] at hneed
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15B : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  have hrt := t.regs.rsp.toBitVec.isLt
  have hrsp8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 112 := by rw [← hsp]; bv_omega
  have hroom : x.lo.toNat + 112 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsa8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by rw [hrsp8]; exact hsa.below hroom
  have hstk8 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) := hsa8.guard (by have := hsa8.1; omega)
  have hfl := hfw.1
  rw [hrec] at hrecat hreclive
  obtain ⟨-, ⟨hnm, -, -⟩, hvv, -⟩ := hrecat
  have hnl : A.LiveH σ cv.name := A.live_grows hkp.grows hreclive.1.1.1
  have hvl : A.LiveH σ v := A.live_grows hkp.grows hreclive.2.1
  have hn32 := A.live_lt hnl
  have hv32 := A.live_lt hvl
  have hdw : 4 * x.a.k + 4 ≤ x.d.dw.length := by obtain ⟨h1, h2, h3⟩ := hshape; omega
  have hwin := words64_window x.d.db x.d.dw (4 * x.a.k) 4 hdw s.regs.rbx.toBitVec (by
    rw [hbx, show 8 * (4 * x.a.k) = 32 * x.a.k by omega])
  have hH : VHeld A x.S x.B σ g := by
    have h := hmem
    simp only [ACells] at h
    exact vheld_of A h (by xent)
  obtain ⟨x1, F1, hV1, hS1, hB1, hst1, hfv1, hlo1, hrep1, hacc1, hchk1, hmk1⟩ :=
    hP.split x.S x.B σ g x.lo hkp.lo hH
  have hpins := hrep1.pins
  have hea := slots.eqn x1.st x1.hs hpins j hkp.j7
  rw [sl_dat hkp.j7, ← hkp.nN] at hea
  obtain ⟨hcount, hdecs⟩ := hea
  have hn7 := (dec_eqnArea hpins (eqn_area (natOpNames_some hkp.j7))).1
  rw [← hkp.nN] at hn7
  have hhl : x1.hs.length = 4096 := hpins.1
  have hj7 := hkp.j7
  have hr12 : x1.S + 8192#64 + BitVec.ofNat 64 (4 * eqnBase j) = s.regs.r12.toBitVec := by
    rw [h12, hS1, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [eqnBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hwinH := words32_window (x1.S + 8192#64) x1.hs (eqnBase j) 8 (by simp only [eqnBase]; omega)
    s.regs.r12.toBitVec hr12
  have hrb : X86WP.RdOK s.regs.rbx.toBitVec 32 := by
    rw [hbx]; exact X86WP.RdOK.of_wr (hdacc.2.1.sub (32 * x.a.k) 32 (by omega))
  have hQA := hacc1 hA
  have hrH : X86WP.RdOK s.regs.r12.toBitVec 64 := by
    rw [← hr12]; exact hQA.2.2.2.1.sub (4 * eqnBase j) 64 (by rw [hhl]; simp only [eqnBase]; omega)
  have hsw : X86WP.WrOK s.regs.rsp.toBitVec 112 := by
    have h := (hsa.guard (slack := 112) hroom).2
    refine h.within ?_
    rw [show s.regs.rsp.toBitVec - (t.regs.rsp.toBitVec - BitVec.ofNat 64 112) = 8#64 by rw [← hsp]; bv_omega]
    decide
  have he9 : ps.length < 2 ^ 32 := by omega
  have hbpn : s.regs.rbp.toBitVec.toNat = ps.length := by rw [hbp, BitVec.toNat_ofNat]; omega
  simp only [Nat.reduceMul] at hwinH hwin
  have hwl : (List.take 4 (List.drop (4 * x.a.k) x.d.dw)).length = 4 := by
    rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
  have hpl : (pack (List.take 16 (List.drop (eqnBase j) x1.hs))).length = 8 := by
    rw [pack_length, List.length_take_of_le (by rw [List.length_drop]; simp only [eqnBase]; omega)]
  rw [show ACells A x.S x.B x.d σ g = DeclCells x.S x.d ∗ A.V x.S x.B σ g from rfl]
  simp only [DeclCells]
  rw [hwin]
  refine wpS_conseq (fun m hm => Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (sepConj_mono_right hV1)))))))))) hm) ?_
  simp only [QCells, ConLecheX86.Prove.F9.PinsB.HCells]
  rw [hwinH]
  xrun hk
  · rename_i hlt
    have hlt' : ps.length < (natOpEquations 0 N).length := by
      rw [h13, hbp] at hlt
      simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_true_eq] at hlt
      omega
    xrun hk
    have hw1 : (List.take 4 (List.drop (4 * x.a.k) x.d.dw)).getD 1 0#64 = x.d.dw.getD (4 * x.a.k + 1) 0#64 :=
      getD_take_drop _ _ _ _ _ (by decide) hdw
    have hw2 : (List.take 4 (List.drop (4 * x.a.k) x.d.dw)).getD 2 0#64 = x.d.dw.getD (4 * x.a.k + 2) 0#64 :=
      getD_take_drop _ _ _ _ _ (by decide) hdw
    have hus : (List.take 16 (List.drop (eqnBase j) x1.hs)).length = 16 :=
      List.length_take_of_le (by rw [List.length_drop]; simp only [eqnBase]; omega)
    have hpw : ∀ m, m < 8 → ((pack (List.take 16 (List.drop (eqnBase j) x1.hs))).getD m 0#64).toNat =
        (x1.hs.getD (eqnBase j + 2 * m) 0#32).toNat + (x1.hs.getD (eqnBase j + (2 * m + 1)) 0#32).toNat * 2 ^ 32 := by
      intro m hm
      rw [pack_getD _ _ (by rw [hus]; omega), getD_take_drop _ _ _ _ _ (by omega) (by simp only [eqnBase]; omega),
        getD_take_drop _ _ _ _ _ (by omega) (by simp only [eqnBase]; omega)]
    have hlhs : ((pack (List.take 16 (List.drop (eqnBase j) x1.hs))).getD ps.length 0#64).toNat / 2 ^ 32 =
        hslot x1.hs (eqnBase j + 1 + 2 * ps.length) := by
      rw [hpw _ (by omega)]; unfold hslot
      have := (x1.hs.getD (eqnBase j + 2 * ps.length) 0#32).isLt
      rw [show eqnBase j + 1 + 2 * ps.length = eqnBase j + (2 * ps.length + 1) by omega]
      omega
    have hrhs : ((pack (List.take 16 (List.drop (eqnBase j) x1.hs))).getD (ps.length + 1) 0#64).toNat % 2 ^ 32 =
        hslot x1.hs (eqnBase j + 2 + 2 * ps.length) := by
      rw [hpw _ (by omega)]; unfold hslot
      have := (x1.hs.getD (eqnBase j + 2 * (ps.length + 1)) 0#32).isLt
      rw [show eqnBase j + 2 + 2 * ps.length = eqnBase j + 2 * (ps.length + 1) by omega]
      omega
    obtain ⟨hdl, hdr⟩ := hdecs ps.length hlt'
    obtain ⟨entl, hentl⟩ := node_of_decodeE hdl
    obtain ⟨entr, hentr⟩ := node_of_decodeE hdr
    have hvE1 : ∃ w, x1.st.node? v = some (.e w) := by rw [hst1]; exact hvE
    xcallHe hS with (⟨x1, ⟨cv.name, v, hslot x1.hs (eqnBase j + 1 + 2 * ps.length)⟩⟩ : QArgs T SC0Args)
      (frame := F)
    case hd => decide
    case hmem =>
      simp only [substConst0C, sC, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
        QCells, ConLecheX86.Prove.F9.PinsB.HCells]
      rw [hwinH, hlo1]
      xnormt
      xent
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      have := hal; rw [← hsp] at this; bv_omega
    case hdf => exact hdf
    case hargs =>
      simp only [substConst0C, sC, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨by rw [h14S, hS1], by rw [h15B, hB1], ⟨?_, ?_, ?_, hn32, hv32, ⟨entl, hentl⟩, hvE1⟩, hrep1,
        by rw [Nat.add_zero, hlo1]; exact hsa8.1⟩
      · rw [hw1, lo_half]; exact hnm
      · rw [hw2, hi_half]; exact hvv
      · rw [hi_half, hbpn]; exact hlhs
    case hacc =>
      simp only [substConst0C, sC, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hQA, trivial, by rw [hlo1]; exact hsa8⟩
    case hstk => simp only [Reg64s.get64]; exact hstk8
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
    case hret =>
    intro s2 _
    simp only [substConst0C, sC]
    refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun x1' hp => ?_)
    obtain ⟨hmk, hrep1', hm1⟩ := hp
    have hmk0 := hmk
    obtain ⟨hS1', hB1', hstep1, hV1', henv1, he1, hhs1, hf1, hlim1, hwb1, hlo1', hTacc1⟩ := hmk0
    simp only [QCells, ConLecheX86.Prove.F9.PinsB.HCells]
    rw [hS1', hhs1, hwinH]
    xrun hk
    obtain ⟨g1, hcl1, hgr1, hfvg1, hlog1⟩ := hmk1 x1' hmk hrep1'
    refine wpS_held_ent (W := QCells x1' ∗ F1) (Rest := ?restH2) ?entH2 hcl1 (fun hH2 => ?_)
    case entH2 =>
      simp only [QCells, ConLecheX86.Prove.F9.PinsB.HCells]
      rw [hS1', hhs1, hwinH]
      xnormt
      xent
    obtain ⟨x2, F2, hV2, hS2, hB2, hst2, hfv2, hlo2, hrep2, hacc2, -, hmk2⟩ :=
      hP.split x.S x.B (withSt A σ x1'.st) g1 x.lo hlog1 hH2
    have hst2' : x2.st = x1'.st := by rw [hst2]; exact hL.sw _ _
    have hidx1 : (s.regs.rbp.toBitVec * 8#64 + 8#64).toNat / 8 = ps.length + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_mul, hbpn]; simp only [BitVec.toNat_ofNat]; omega
    have hvE2 : ∃ w, x2.st.node? v = some (.e w) := by
      obtain ⟨w, hw⟩ := hvE1; exact ⟨w, by rw [hst2']; exact node?_ext hstep1.1 hw⟩
    xcallHe hS with (⟨x2, ⟨cv.name, v, hslot x1.hs (eqnBase j + 2 + 2 * ps.length)⟩⟩ : QArgs T SC0Args)
      (frame := F')
    case hd => decide
    case hmem =>
      simp only [substConst0C, sC, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
      rw [hlo2]
      refine entails_trans (Q := (QCells x1' ∗ F1) ∗ ?oFr) ?oH1 ?oH2
      case oH1 =>
        simp only [QCells, ConLecheX86.Prove.F9.PinsB.HCells]
        rw [hS1', hhs1, hwinH]
        xnormt
        xent
      case oH2 =>
        refine entails_trans (sepConj_mono_left (entails_trans hcl1 hV2)) ?_
        try simp only [hlo1]
        xnormt
        xent
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      have := hal; rw [← hsp] at this; bv_omega
    case hdf => rfl
    case hargs =>
      simp only [substConst0C, sC, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨by rw [h14S, hS2], by rw [h15B, hB2], ⟨?_, ?_, ?_, hn32, hv32,
        ⟨entr, by rw [hst2']; exact hstep1.1.nodes _ _ hentr⟩, hvE2⟩, hrep2, by rw [Nat.add_zero, hlo2]; exact hsa8.1⟩
      · rw [hw1, lo_half]; exact hnm
      · rw [hw2, hi_half]; exact hvv
      · rw [hidx1, lo_half]; exact hrhs
    case hacc =>
      simp only [substConst0C, sC, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hacc2 hA, trivial, by rw [hlo2]; exact hsa8⟩
    case hstk => simp only [Reg64s.get64]; exact hstk8
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
    case hret =>
    intro s3 _
    simp only [substConst0C, sC]
    refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun x2' hp => ?_)
    obtain ⟨hmk', hrep2', hm2⟩ := hp
    xrun hk
    obtain ⟨g2, hcl2, hgr2, hfvg2, hlog2⟩ := hmk2 x2' hmk' hrep2'
    have h1 : NatPins.substConst0H cv.name v x1.st (hslot x1.hs (eqnBase j + 1 + 2 * ps.length)) =
        some (s2.regs.rax.toBitVec.toNat, x1'.st) := hm1
    have h2 : NatPins.substConst0H cv.name v x1'.st (hslot x1.hs (eqnBase j + 2 + 2 * ps.length)) =
        some (s3.regs.rax.toBitVec.toNat, x2'.st) := by rw [← hst2']; exact hm2
    have hwf1' := hrep1'.img.wf
    have hwf2' := hrep2'.img.wf
    have hstA : stO A (withSt A σ x1'.st) = x1'.st := hL.sw _ _
    have hstB : stO A (withSt A (withSt A σ x1'.st) x2'.st) = x2'.st := hL.sw _ _
    have hgr12 := A.grows_trans hgr1 hgr2
    have hla : A.LiveH (withSt A (withSt A σ x1'.st) x2'.st) s2.regs.rax.toBitVec.toNat := by
      rcases substConst0H_node h1 hwf1' with h | h | ⟨ent, he⟩
      · rw [h]; exact A.live_grows hgr12 hvl
      · rw [h]; exact A.live_grows hgr12 (hP.live_mpr σ _ (by rw [← hst1]; exact hrep1.img.wf) ⟨entl, by rw [← hst1]; exact hentl⟩)
      · exact A.live_grows hgr2 (hP.live_mpr _ _ (by rw [hstA]; exact hwf1') ⟨ent, by rw [hstA]; exact he⟩)
    have hlb : A.LiveH (withSt A (withSt A σ x1'.st) x2'.st) s3.regs.rax.toBitVec.toNat := by
      rcases substConst0H_node h2 hwf2' with h | h | ⟨ent, he⟩
      · rw [h]; exact A.live_grows hgr12 hvl
      · rw [h]; exact A.live_grows hgr12 (hP.live_mpr σ _ (by rw [← hst1]; exact hrep1.img.wf) ⟨entr, by rw [← hst1]; exact hentr⟩)
      · exact hP.live_mpr _ _ (by rw [hstB]; exact hwf2') ⟨ent, by rw [hstB]; exact he⟩
    have hvdσ : ((A.C.store σ.core).decodeE v).isSome := A.dec_grows hkp.grows hreclive.2.2
    have hdlσ : ((A.C.store σ.core).decodeE (hslot x1.hs (eqnBase j + 1 + 2 * ps.length))).isSome := by
      show ((stO A σ).decodeE _).isSome
      rw [← hst1]; exact Option.isSome_iff_exists.2 ⟨_, hdl⟩
    have hdrσ : ((A.C.store σ.core).decodeE (hslot x1.hs (eqnBase j + 2 + 2 * ps.length))).isSome := by
      show ((stO A σ).decodeE _).isSome
      rw [← hst1]; exact Option.isSome_iff_exists.2 ⟨_, hdr⟩
    have hda : ((A.C.store (withSt A (withSt A σ x1'.st) x2'.st).core).decodeE
        s2.regs.rax.toBitVec.toNat).isSome := by
      rcases substConst0H_node_e h1 hwf1' with h | h | ⟨w, hw⟩
      · rw [h]; exact A.dec_grows hgr12 hvdσ
      · rw [h]; exact A.dec_grows hgr12 hdlσ
      · refine A.dec_grows hgr2 ?_
        show ((stO A (withSt A σ x1'.st)).decodeE _).isSome
        rw [hstA]
        exact ConLecheX86.Link.decodeE_isSome_of_view hwf1' (ConLecheX86.Link.viewE_of_node hw)
    have hdb : ((A.C.store (withSt A (withSt A σ x1'.st) x2'.st).core).decodeE
        s3.regs.rax.toBitVec.toNat).isSome := by
      rcases substConst0H_node_e h2 hwf2' with h | h | ⟨w, hw⟩
      · rw [h]; exact A.dec_grows hgr12 hvdσ
      · rw [h]; exact A.dec_grows hgr12 hdrσ
      · show ((stO A (withSt A (withSt A σ x1'.st) x2'.st)).decodeE _).isSome
        rw [hstB]
        exact ConLecheX86.Link.decodeE_isSome_of_view hwf2' (ConLecheX86.Link.viewE_of_node hw)
    have hsub' : SubInv A.C N cv.name v x.σ.core
        (ps ++ [(s2.regs.rax.toBitVec.toNat, s3.regs.rax.toBitVec.toNat)]).length
        (ps ++ [(s2.regs.rax.toBitVec.toNat, s3.regs.rax.toBitVec.toNat)])
        (withSt A (withSt A σ x1'.st) x2'.st).core := by
      rw [List.length_append, List.length_singleton]
      have hwf : (A.C.store σ.core).WF := by have := hrep1.img.wf; rw [hst1] at this; exact this
      have hdl' : (A.C.store σ.core).decodeE (hslot x1.hs (eqnBase j + 1 + 2 * ps.length)) =
          some ((natOpEquations 0 N).getD ps.length (default, default)).1 := by
        have := hdl; rw [hst1] at this; exact this
      have hdr' : (A.C.store σ.core).decodeE (hslot x1.hs (eqnBase j + 2 + 2 * ps.length)) =
          some ((natOpEquations 0 N).getD ps.length (default, default)).2 := by
        have := hdr; rw [hst1] at this; exact this
      have h1' : NatPins.substConst0H cv.name v (A.C.store σ.core) (hslot x1.hs (eqnBase j + 1 + 2 * ps.length)) =
          some (s2.regs.rax.toBitVec.toNat, x1'.st) := by
        have := h1; rw [hst1] at this; exact this
      exact subInv_step hL hsub hlt' hwf hdl' hdr' h1' h2
    have hfw' := frameOK_snoc hfw (by omega) (BitVec.setWidth 32 s2.regs.rax.toBitVec)
      (BitVec.setWidth 32 s3.regs.rax.toBitVec) s2.regs.rax.toBitVec.toNat s3.regs.rax.toBitVec.toNat
      (by rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (A.live_lt hla))
      (by rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (A.live_lt hlb))
    have hvE' : ∃ w, (stO A (withSt A (withSt A σ x1'.st) x2'.st)).node? v = some (.e w) := by
      obtain ⟨w, hw⟩ := hvE2; exact ⟨w, by rw [hstB]; exact node?_ext hmk'.2.2.1.1 hw⟩
    xcut (.subst N j (withSt A (withSt A σ x1'.st) x2'.st) g2
      (ps ++ [(s2.regs.rax.toBitVec.toNat, s3.regs.rax.toBitVec.toNat)])
      (fw.set ps.length (putW (putW (fw.getD ps.length 0#64) 0 .W32 (BitVec.setWidth 32 s2.regs.rax.toBitVec)) 4
        .W32 (BitVec.setWidth 32 s3.regs.rax.toBitVec))))
    · refine ⟨⟨hsp, h14, h15, rfl, hkept, hbx, h12⟩, ⟨hkp.j7, hkp.dN, hkp.nN, hkp.guard,
        core_trans (core_trans hkp.core rfl) rfl, A.grows_trans hkp.grows hgr12, hlog2, ?_⟩, ?_, h13, ?_, hsub',
        ?_, hfw', hvE'⟩
      · rw [hfvg2, hfvg1, hkp.fv]
      · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec + 1#32) = _
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, hbpn, List.length_append,
          List.length_singleton]
        omega
      · rw [List.length_append, List.length_singleton]; omega
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact ⟨⟨A.live_grows hgr12 (hlive p hp).1.1, A.dec_grows hgr12 (hlive p hp).1.2⟩,
            ⟨A.live_grows hgr12 (hlive p hp).2.1, A.dec_grows hgr12 (hlive p hp).2.2⟩⟩
        · rw [List.mem_singleton] at hp; subst hp; exact ⟨⟨hla, hda⟩, ⟨hlb, hdb⟩⟩
    · rw [hbpn, hlo2] at hm
      try simp only [sigSC0] at hm
      refine Satisfies.mono (entails_trans (Q := (QCells x2' ∗ F2) ∗ ?mFr) ?mA ?mB) hm
      case mA => xnormt; xent
      case mB =>
        refine entails_trans (sepConj_mono_left hcl2) ?_
        rw [show ACells A x.S x.B x.d (withSt A (withSt A σ x1'.st) x2'.st) g2 =
          DeclCells x.S x.d ∗ A.V x.S x.B (withSt A (withSt A σ x1'.st) x2'.st) g2 from rfl]
        simp only [DeclCells]
        rw [hwin]
        xnormt
        xent
    · simp only [List.length_append, List.length_singleton]; omega
  ·
    rename_i hge _
    have hge' : (natOpEquations 0 N).length ≤ ps.length := by
      rw [h13, hbp] at hge
      simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hge
      omega
    have hpl' : ps.length = (natOpEquations 0 N).length := by omega
    obtain ⟨g', hcl, hgr, hfvg, hlog⟩ :=
      hchk1 x1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl⟩ hrep1
    xcut (.cert N j σ σ g' ps 0 fw)
    · refine ⟨⟨hsp, h14, h15, hdf, hkept, hbx, h12⟩, ⟨hkp.j7, hkp.dN, hkp.nN, hkp.guard, hkp.core,
        A.grows_trans hkp.grows hgr, hlog, by rw [hfvg, hkp.fv]⟩, ?_, h13.trans (by rw [hpl']), Nat.zero_le _,
        by omega, subInv_stop hsub hge', certInv_start _ _ _,
        fun q hq => ⟨⟨A.live_grows hgr (hlive q hq).1.1, A.dec_grows hgr (hlive q hq).1.2⟩,
          ⟨A.live_grows hgr (hlive q hq).2.1, A.dec_grows hgr (hlive q hq).2.2⟩⟩, hfw⟩
      first | rfl | bv_omega | (apply BitVec.eq_of_toNat_eq; simp)
    · refine Satisfies.mono (entails_trans (Q := (QCells x1 ∗ F1) ∗ ?cFr) ?cA ?cB) hm
      case cA =>
        simp only [QCells, ConLecheX86.Prove.F9.PinsB.HCells]
        rw [hwinH]
        xnormt
        xent
      case cB =>
        refine entails_trans (sepConj_mono_left hcl) ?_
        rw [show ACells A x.S x.B x.d σ g' = DeclCells x.S x.d ∗ A.V x.S x.B σ g' from rfl]
        simp only [DeclCells]
        rw [hwin]
        xnormt
        xent
    · omega

include hk hP hL hGS hVal hG hrec hargs hacc hal htr in
/-- The entry: the guard, the op's EQN area, into the substitution loop. The table `nat_op_tbl` is the caller's,
lent in the frame (`natOpXC`, route B). -/
theorem r_entry : (cuts A x cv v hh (NatOpTblCells ∗ R) ra t).Region
    ((natOpXC A).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hdi, ⟨hbxt, hbpt, h12t', h13t', h14t', h15t'⟩, hdf, hkept, hal'⟩ := hpre
  obtain ⟨h14t, h15t, ⟨⟨hdi0, hk32, hkn, hshape, hrecat, hreclive⟩, hnames⟩, hlo0, hneed⟩ := hargs
  obtain ⟨⟨hA, hdacc⟩, hsa⟩ := hacc
  simp only [calleeNeed] at hneed
  have hrok : RecOK A x.d x.σ x.a := ⟨hkn, hshape, hrecat, hreclive⟩
  have hrt := t.regs.rsp.toBitVec.isLt
  have hrt' := s.regs.rsp.toBitVec.isLt
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat := by rw [hsp]
  have hroom : x.lo.toNat + 112 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hr112 : (s.regs.rsp.toBitVec - 112#64).toNat = s.regs.rsp.toBitVec.toNat - 112 := by bv_omega
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14t']; exact h14t
  have h15B : s.regs.r15.toBitVec = x.B := by rw [h15t']; exact h15t
  have hdiS : s.regs.rdi.toBitVec = BitVec.ofNat 64 x.a.k := by rw [hdi]; exact hdi0
  have hstk112 : StackAt 112 s.regs.rsp.toBitVec := by rw [hsp]; exact hsa.guard (by omega)
  have hsw : X86WP.WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 112) 120 := hstk112.2
  have hsr : X86WP.RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 112) 120 := hstk112.1
  have hsa8 : StackArea x.lo (s.regs.rsp.toBitVec - 112#64) := by rw [hsp]; exact hsa.below (by omega)
  have hcall8 : s.regs.rsp.toBitVec - 104#64 - 8#64 = s.regs.rsp.toBitVec - 112#64 := by bv_omega
  have hstk8 : StackAt 0 (s.regs.rsp.toBitVec - 104#64 - 8#64) := by
    rw [hcall8]; exact hsa8.guard (by have := hsa8.1; omega)
  rw [hrec] at hreclive
  obtain ⟨⟨hnl, htl⟩, hvl0⟩ := hreclive
  have hH : VHeld A x.S x.B x.σ x.g := by
    have h := hmem
    simp only [natOpC, amC, ACells, MachineData.noMem] at h
    exact vheld_of A h (by xent)
  obtain ⟨x1, F1, hV1, hS1, hB1, hst1, hfv1, hlo1, hrep1, hacc1, hchk1, -⟩ :=
    hP.split x.S x.B x.σ x.g x.lo hlo0 hH
  have hQA := hacc1 hA
  have hhl : x1.hs.length = 4096 := hrep1.pins.1
  have hopen : NatOpTblCells ∗ A.V x.S x.B x.σ x.g ⊢ NatOpTblCells ∗ (QCells x1 ∗ F1) :=
    sepConj_mono_right hV1
  have hnn : ∃ ent, x1.st.nodes[cv.name]? = some ent := by
    rw [hst1]; exact hP.live_mp x.σ cv.name hnl.1
  have hnt : ∃ ent, x1.st.nodes[cv.type]? = some ent := by
    rw [hst1]; exact hP.live_mp x.σ cv.type htl.1
  have hsa8' : StackArea x1.lo (s.regs.rsp.toBitVec - 104#64 - 8#64) := by
    rw [hlo1, hcall8]; exact hsa8
  have hrw : memRegion (s.regs.rsp.toBitVec - 104#64) 72 ⊢
      ∃∗ fw : List (BitVec 64), ⌜fw.length = 9⌝ ∗ ((s.regs.rsp.toBitVec - 104#64) ↦₆₄* fw) :=
    region_words (s.regs.rsp.toBitVec - 104#64) 9 (by omega)
  simp only [natOpC, amC, ACells, MachineData.noMem]
  rw [← hsp, stack_layout x.lo s.regs.rsp.toBitVec hroom]
  refine wpS_ent (P' := (NatOpTblCells ∗ (QCells x1 ∗ F1)) ∗
      ((∃∗ fw : List (BitVec 64), ⌜fw.length = 9⌝ ∗ ((s.regs.rsp.toBitVec - 104#64) ↦₆₄* fw)) ∗
        ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ DeclCells x.S x.d ∗
          memRegion x.lo ((s.regs.rsp.toBitVec - 112#64).toNat - x.lo.toNat) ∗
          memRegion (s.regs.rsp.toBitVec - 112#64) 8 ∗
          memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗
          memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ R)))
    (entails_trans (Entails.of_eq (by ac_rfl)) (sepConj_mono hopen (sepConj_mono_left hrw))) ?_
  refine ConLecheX86.Prove.F9.Decl.wpS_open1r (fun fw hfwl => ?_)
  xrun hk
  xcallHe hG with (⟨x1, ⟨x.S, x.d, x.a.k, cv, v, hh⟩⟩ : QArgs T NOGArgs) (frame := F)
  case hd => decide
  case hmem =>
    simp only [natOpGuardC, qC, sigNOG, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      memRegion_zero]
    rw [hlo1]
    xnormt
    xent
  case hal =>
    show (s.regs.rsp.toBitVec - 104#64).toNat % 16 = 0
    have := hal'; bv_omega
  case hdf => exact hdf
  case hargs =>
    simp only [natOpGuardC, qC, sigNOG, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨by rw [h14S, hS1], by rw [h15B, hB1],
      ⟨hS1.symm, hdiS, hk32, hkn, hshape, by rw [hrec] at hrecat; exact hrecat, hnn, hnt,
        (by obtain ⟨-, hs, -, -⟩ := hrok; obtain ⟨-, -, -, -, ht, -, -⟩ := hs; exact ht)⟩, hrep1, ?_⟩
    show x1.lo.toNat + nogNeed ≤ (s.regs.rsp.toBitVec - 104#64 - 8#64).toNat
    rw [hlo1, nogNeed, hcall8, hr112]
    omega
  case hacc =>
    simp only [natOpGuardC, qC, sigNOG, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hQA, ⟨hdacc, htr⟩, hsa8'⟩
  case hstk => simp only [Reg64s.get64]; exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14t' h15t' hkept, by xdrop hm'⟩))
  case hret =>
  intro s2 hres
  obtain ⟨⟨b, hmodel, hb⟩, j, hidx, hrdx⟩ := hres
  simp only [natOpGuardC, qC]
  refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun x1' hp => ?_)
  obtain ⟨hcs, hrep1'⟩ := hp
  obtain ⟨cv', v', hh', hrec', hnm0⟩ := hnames
  rw [hrec, DeclH.defnDecl.injEq] at hrec'
  obtain ⟨rfl, rfl, rfl⟩ := hrec'
  have hnmx : natOpNamesH x1.V.wk cv.name = true := by rw [hfv1]; exact hnm0
  obtain ⟨hj7, hdN⟩ := op_of_idx hrep1.pins hrep1.okv.wk hidx hnmx
  have hrdx2 : s2.regs.rdx.toBitVec = tblAddr + BitVec.ofNat 64 (48 * j) := hrdx
  have hoff : s2.regs.rdx.toBitVec + 12#64 - tblAddr = BitVec.ofNat 64 (48 * j + 12) := by
    rw [hrdx2, BitVec.add_assoc, X86WP.bv_add_sub_cancel_left]
    change BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 12 = BitVec.ofNat 64 (48 * j + 12)
    rw [BitVec.ofNat_add_ofNat]
  have htrd : X86WP.RdOK (s2.regs.rdx.toBitVec + 12#64) 4 := by
    refine htr.within ?_
    rw [hoff, natOpWords_length, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hent : tblAddr + BitVec.ofNat 64 (4 * (12 * j + 3)) = s2.regs.rdx.toBitVec + 12#64 := by
    rw [hrdx2, BitVec.add_assoc, show (4 * (12 * j + 3)) = 48 * j + 12 by omega]
    congr 1
    change BitVec.ofNat 64 (48 * j + 12) = BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 12
    rw [BitVec.ofNat_add_ofNat]
  have htblsplit : NatOpTblCells =
      ((s2.regs.rdx.toBitVec + 12#64) ↦₃₂ᵣ natOpWords.getD (12 * j + 3) 0#32) ∗
        ((tblAddr ↦₃₂ᵣ* natOpWords.take (12 * j + 3)) ∗
          ((s2.regs.rdx.toBitVec + 12#64 + 4#64) ↦₃₂ᵣ* natOpWords.drop (12 * j + 3 + 1))) := by
    simp only [NatOpTblCells]
    rw [words32RO_split tblAddr natOpWords (12 * j + 3) (by rw [natOpWords_length]; omega),
      ConLecheX86.Prove.F9.ofNat_mul4, hent]
    ac_rfl
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14t' h15t' (by first | rfl | exact hdf | assumption) hkept,
      by xdrop hm⟩
  ·
    rename_i haf hnz
    have hbt : b = true := by
      rcases b with _ | _
      · exfalso
        have h0 : s2.regs.rax.toBitVec = 0#64 := hb
        rw [h0] at hnz
        simp at hnz
      · rfl
    obtain ⟨g', hcl, hgr, hfvg, hlog⟩ := hchk1 x1' hcs hrep1'
    simp only [sigNOG]
    rw [htblsplit]
    xrun hk
    obtain ⟨hS1', hB1', hst1', himg1', htv1', hV1'', henv1', he1', hhs1', hf1', hlim1', hwb1', hlo1'⟩ := hcs
    have hr12 : x1'.S + 8192#64 + BitVec.ofNat 64 (4 * eqnBase j) =
        s.regs.r14.toBitVec + BitVec.setWidth 64 (natOpWords.getD (12 * j + 3) 0#32) := by
      rw [hS1', hS1, ← h14S, BitVec.add_assoc]
      congr 1
      rw [BitVec.ofNat_add_ofNat]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, tbl_dat hj7, BitVec.toNat_ofNat]
      simp only [eqnBase]
      omega
    have hrH : X86WP.RdOK
        (s.regs.r14.toBitVec + BitVec.setWidth 64 (natOpWords.getD (12 * j + 3) 0#32)) 4 := by
      rw [← hr12, hS1']
      exact hQA.2.2.2.1.sub (4 * eqnBase j) 4 (by rw [hhl]; simp only [eqnBase]; omega)
    have hdb : X86WP.RdOK (s.regs.r14.toBitVec + 1080#64) 8 := by
      rw [h14S]
      refine X86WP.RdOK.within_wr hdacc.1 ?_
      rw [X86WP.bv_add_sub_cancel_left]
      simp only [BitVec.toNat_ofNat]
      omega
    have hlen : eqnBase j < x1'.hs.length := by rw [hhs1', hhl]; simp only [eqnBase]; omega
    simp only [QCells, ConLecheX86.Prove.F9.PinsB.HCells, DeclCells]
    rw [X86WP.Heap.WordList.words32_cell (x1'.S + 8192#64) x1'.hs (eqnBase j) hlen, hr12,
      show x.S + 1080#64 = s.regs.r14.toBitVec + 1080#64 by rw [h14S]]
    have hea := slots.eqn x1'.st x1'.hs hrep1'.pins j hj7
    rw [sl_dat hj7] at hea
    obtain ⟨hcount, -⟩ := hea
    have hguard : guardM A.C (fvx A x) (.defnInfo cv v hh) (natOpNames.getD j Name.anonymous) cv.name
        x.σ.core = .ok (true, x.σ.core) := by
      have hg2 := hGS x1 ⟨x.S, x.d, x.a.k, cv, v, hh⟩ x.σ.core (natOpNames.getD j Name.anonymous)
        hst1.symm hrep1 hnn hnt hdN (by rw [← hbt]; exact hmodel)
      rw [hfv1] at hg2
      exact hg2
    obtain ⟨ev, hev⟩ := Option.isSome_iff_exists.mp (hVal x hrok cv v hh hrec)
    obtain ⟨wv, hwv⟩ := nodeE_of_decodeE hev
    xrun hk
    ·
      xend
      exact Or.inr ⟨giveUpAt_of GiveUp.exhausted h14t' h15t' (by first | rfl | exact hdf | assumption)
        hkept, by xdrop hm⟩
    ·
      xcut (.subst (natOpNames.getD j Name.anonymous) j x.σ g' [] fw)
      · refine ⟨⟨by rw [← hsp]; bv_omega, h14t', h15t',
            by first | rfl | exact hdf | assumption, hkept, ?_, ?_⟩,
          ⟨hj7, by rw [← hst1]; exact hdN, rfl, hguard, rfl, hgr, hlog, hfvg⟩, rfl, ?_,
          Nat.zero_le _, subInv_start _ _ _ _, by intro p hp; simp at hp,
          ⟨hfwl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩, ⟨wv, hwv⟩⟩
        ·
          show x.d.db + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) <<< 5 =
            x.d.db + BitVec.ofNat 64 (32 * x.a.k)
          congr 1
          apply BitVec.eq_of_toNat_eq
          rw [hdiS]
          simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          omega
        ·
          show s.regs.r14.toBitVec + BitVec.setWidth 64 (natOpWords.getD (12 * j + 3) 0#32) =
            x.S + BitVec.ofNat 64 (14336 + 64 * j)
          rw [h14S]
          congr 1
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, tbl_dat hj7, BitVec.toNat_ofNat]
        ·
          show BitVec.setWidth 64 (x1'.hs.getD (eqnBase j) 0#32) =
            BitVec.ofNat 64 (natOpEquations 0 (natOpNames.getD j Name.anonymous)).length
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, ← hcount]
          rfl
      · refine Satisfies.mono (entails_trans
          (Q := (NatOpTblCells ∗ (QCells x1' ∗ F1)) ∗ ?eFr) ?eA ?eB) hm
        case eA =>
          simp only [QCells, ConLecheX86.Prove.F9.PinsB.HCells]
          rw [htblsplit, X86WP.Heap.WordList.words32_cell (x1'.S + 8192#64) x1'.hs (eqnBase j) hlen,
            hr12]
          xnormt
          xent
        case eB =>
          refine entails_trans (sepConj_mono_left (sepConj_mono_right hcl)) ?_
          rw [htblsplit]
          rw [show ACells A x.S x.B x.d x.σ g' = DeclCells x.S x.d ∗ A.V x.S x.B x.σ g' from rfl]
          simp only [DeclCells]
          rw [hlo1, hbxt, hbpt, h12t', h13t', h14S]
          xnormt
          xent
      · decide

end Regions

omit [XHost] in
/-- A region is monotone in the function's end. -/
theorem region_mono [XHost] {ι : Type} {C : X86WP.Loop.Cuts ι} {post post' : MachineState → Prop} {i : ι}
    (h : C.Region post i) (hp : ∀ st, post st → post' st) : C.Region post' i :=
  fun s hs m hm => Runs.mono (h s hs m hm) (fun st hst => Or.imp (hp st) id hst)

theorem natOpCertify_meets_code {k : Nat} (T : Tables) (hk : XInfixAt code k)
    (hK : ∀ wk V ci, A.K.natOpArmH wk V ci = NatPins.natOpArmH A.C V ci ci.cv.name)
    (hP : PinsCI A T) (hL : CoreLaws A.C) (hFL : FvLiftQ A) (hGS : GuardSpec A.C T)
    (hVal : ∀ x : AArgs A RecK, RecOK A x.d x.σ x.a → ∀ cv v hh, x.a.r = .defnDecl cv v hh →
      ((stO A x.σ).decodeE v).isSome)
    (hG : (natOpGuardC T).Meets 0 (Kraken.Labels.label! "nat_op_guard"))
    (hS : (substConst0C T).Meets 0 (Kraken.Labels.label! "subst_const0"))
    (hD : (defeqDC A).Meets 0 (Kraken.Labels.label! "defeq")) :
    (natOpXC A).Meets 0 (Kraken.Labels.label! "nat_op_certify") := by
  refine amXC_meets_of A (fun x R ra t hcall hargs hacc htr _ => ?_)
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨cv, v, hh, hrec, -⟩ := hargs.2.2.1.2
  exact (cuts A x cv v hh (NatOpTblCells ∗ R) ra t).runs_label
    (fun
      | .entry => r_entry hk hP hL hGS hVal hG x cv v hh hrec R ra t hargs hacc hal htr
      | .subst N j σ g ps fw => region_mono (post := (natOpC A).Outcome 0 x (NatOpTblCells ∗ R) ra t)
        (r_subst hk hP hL hS x cv v hh hrec (NatOpTblCells ∗ R) ra t hargs hacc hal N j σ g ps fw)
        (fun _ h => amXC_outcome A h)
      | .cert N j σ1 σ g ps e fw => region_mono (post := (natOpC A).Outcome 0 x (NatOpTblCells ∗ R) ra t)
        (r_cert hk hK hFL hD x cv v hh hrec (NatOpTblCells ∗ R) ra t hargs hacc hal N j σ1 σ g ps e fw)
        (fun _ h => amXC_outcome A h))
    .entry rfl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal⟩ hmem

/-- **`nat_op_certify` meets `natOpXC A`**: the code the reader reads from the pinned text, placed anywhere. -/
theorem nat_op_certify_meets {k : Nat} (T : Tables)
    (hk : XInfixAt ConLecheX86.Text.F9PinsC1.fn.nat_op_certify k)
    (hK : ∀ wk V ci, A.K.natOpArmH wk V ci = NatPins.natOpArmH A.C V ci ci.cv.name)
    (hP : PinsCI A T) (hL : CoreLaws A.C) (hFL : FvLiftQ A) (hGS : GuardSpec A.C T)
    (hVal : ∀ x : AArgs A RecK, RecOK A x.d x.σ x.a → ∀ cv v hh, x.a.r = .defnDecl cv v hh →
      ((stO A x.σ).decodeE v).isSome)
    (hG : (natOpGuardC T).Meets 0 (Kraken.Labels.label! "nat_op_guard"))
    (hS : (substConst0C T).Meets 0 (Kraken.Labels.label! "subst_const0"))
    (hD : (defeqDC A).Meets 0 (Kraken.Labels.label! "defeq")) :
    (natOpXC A).Meets 0 (Kraken.Labels.label! "nat_op_certify") :=
  natOpCertify_meets_code A T (code_eq_text ▸ hk) hK hP hL hFL hGS hVal hG hS hD

end ConLecheX86.Prove.F9.PinsC.NatOpCertify
