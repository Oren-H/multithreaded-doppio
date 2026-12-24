import ConLecheX86.F2.Prove.F9.Sg.LoopModel
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclRd DeclCells DeclImg)
open ConLecheX86.Prove.Walk (MemoOK)
open ConLecheX86.Model.StrGate
open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin (CoreLaws GrowsExt SplitR scaList)

namespace ConLecheX86.F2.Prove.F9.Sg.Loop

/-! ## The code -/

def b0 : Program := ⸨prog|
sg_loop:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbx
  xorl %r13d, %r13d⸩

def b1 : Program := ⸨prog|
sg_loop__variant:
  movq %r13, %rdi
  callq pn_variant
  testq %rax, %rax
  je cl_decline
  addq 24(%rbx), %rax
  movq %rax, %rbp
  cmpq $8, 8(%rbp)
  ja cl_exhausted
  leaq 32(%rbp), %rdx
  cmpl $0, (%rbx)
  je sg_loop__try
  addl $1, 532(%r14)
  jb sg_loop__wrap⸩

def b2 : Program := ⸨prog|
sg_loop__walk:
  xorl %r12d, %r12d⸩

def b3 : Program := ⸨prog|
sg_loop__subst:
  cmpq 8(%rbp), %r12
  jae sg_loop__done
  movl (%rbx), %edi
  movl 4(%rbx), %esi
  movl 32(%rbp,%r12,8), %edx
  callq subst_const_all
  movl %eax, %eax
  movq %rax, 32(%rbx,%r12,8)
  addq $1, %r12
  jmp sg_loop__subst⸩

def b4 : Program := ⸨prog|
sg_loop__done:
  leaq 32(%rbx), %rdx⸩

def b5 : Program := ⸨prog|
sg_loop__try:
  movq %rbp, %rdi
  movq %rbx, %rsi
  callq sg_try
  testl %eax, %eax
  jne sg_loop__out
  addq $1, %r13
  jmp sg_loop__variant⸩

def b6 : Program := ⸨prog|
sg_loop__out:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def b7 : Program := ⸨prog|
sg_loop__wrap:
  callq walk_wrap
  jmp sg_loop__walk⸩

/-- `sg_loop`. -/
def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

/-! ## The frame -/

/-- The stack from the return cell (at `fp + 40`) down to `lo`, `fp` the frame's base. -/
def Stk (lo fp : BitVec 64) (ra : Int64) (t : MachineData) : SepProp :=
  ((fp + 40#64) ↦₆₄ ra.toBitVec) ∗ ((fp + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((fp + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((fp + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((fp + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion fp 8 ∗
    memRegion lo (fp.toNat - lo.toNat)

/-- The stack area below the entry's return cell in the prologue's pieces. -/
theorem stk_layout (lo r : BitVec 64) (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion lo ((r - 40#64).toNat - lo.toNat) ∗ memRegion (r - 40#64) 8 ∗ memRegion (r - 32#64) 8 ∗
        memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  have hr := r.isLt
  rw [F2.Prove.F9.Arms.stack_split lo r 40 h]
  congr 1
  rw [memRegion_split _ 8 32 (by lia), memRegion_split _ 8 24 (by lia), memRegion_split _ 8 16 (by lia),
    memRegion_split _ 8 8 (by lia)]
  have e1 : r - BitVec.ofNat 64 40 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4]

/-- The frame's cells are the stack area again, the return cell beside it. -/
theorem stk_back (lo fp : BitVec 64) (ra : Int64) (t : MachineData) (r : BitVec 64) (hr : fp + 40#64 = r)
    (h : lo.toNat + 40 ≤ r.toNat) :
    Stk lo fp ra t ⊢ (r ↦₆₄ ra.toBitVec) ∗ memRegion lo (r.toNat - lo.toNat) := by
  have e0 : fp = r - 40#64 := by rw [← hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : fp + 32#64 = r - 8#64 := by rw [← hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : fp + 24#64 = r - 16#64 := by rw [← hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : fp + 16#64 = r - 24#64 := by rw [← hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : fp + 8#64 = r - 32#64 := by rw [← hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [stk_layout lo r h]
  unfold Stk
  rw [hr, e1, e2, e3, e4, e0]
  refine sepConj_mono_right ?_
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))) ?_
  exact Entails.of_eq (by ac_rfl)

/-- The stack area below `r` in the form of a call with room for the callee. -/
theorem low_room (lo r : BitVec 64) (h : lo.toNat ≤ r.toNat) :
    memRegion (r - BitVec.ofNat 64 (r.toNat - lo.toNat)) (r.toNat - lo.toNat) = memRegion lo (r.toNat - lo.toNat) := by
  have e : r - BitVec.ofNat 64 (r.toNat - lo.toNat) = lo := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := r.isLt; have := lo.isLt; lia
  rw [e]

/-! ## Regions and words -/

/-- A region of `8 n` bytes is `n` words of any contents. -/
theorem region_w64 (a : BitVec 64) (n : Nat) (h : 8 * n ≤ 2 ^ 64) :
    memRegion a (8 * n) ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = n⌝ ∗ (a ↦₆₄* ws) := by
  induction n generalizing a with
  | zero =>
    rw [Nat.mul_zero, memRegion_zero]
    refine entails_trans ?_ (sepExists_intro [])
    exact pure_intro rfl
  | succ n ih =>
    rw [show 8 * (n + 1) = 8 + 8 * n by lia, memRegion_split a 8 (8 * n) (by lia), memRegion_eight,
      sepExists_sepConj_left]
    refine sepExists_elim (fun v => ?_)
    refine entails_trans (sepConj_mono_right (ih _ (by lia))) ?_
    rw [sepConj_sepExists]
    refine sepExists_elim (fun ws => ?_)
    refine entails_trans ?_ (sepExists_intro (v :: ws))
    rw [show (a ↦₆₄* (v :: ws)) = ((a ↦₆₄ v) ∗ ((a + 8#64) ↦₆₄* ws)) from rfl, sepConj_left_comm, pure_sepConj,
      pure_sepConj]
    intro h ⟨hl, hh⟩
    exact ⟨by simp [hl], hh⟩

/-- Words are a region again. -/
theorem w64_region (a : BitVec 64) (ws : List (BitVec 64)) (h : 8 * ws.length ≤ 2 ^ 64) :
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length) := by
  induction ws generalizing a with
  | nil => rw [List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons w ws ih =>
    simp only [List.length_cons] at h ⊢
    rw [show (a ↦₆₄* (w :: ws)) = ((a ↦₆₄ w) ∗ ((a + 8#64) ↦₆₄* ws)) from rfl,
      show 8 * (ws.length + 1) = 8 + 8 * ws.length by lia,
      memRegion_split a 8 (8 * ws.length) (by lia), memRegion_eight]
    exact sepConj_mono (sepExists_intro w) (ih _ (by lia))

/-! ## The cut table -/

variable [XHost] (A : ArmsIR)

/-- The model's data of the call. -/
def ldOf (x : AArgsR A LoopA) : LD := ⟨fvxR A x, x.a.fl, x.a.k.s, x.a.k.Q, x.a.k.u, x.a.fld, x.σ.inl⟩

/-- **The whole model run of the call.** -/
def Whole (x : AArgsR A LoopA) : Except Exit (Pins.PinSt × A.C.CS) :=
  gateLoopHF2 A.C (fvxR A x) x.a.fl x.a.k.s x.a.k.Q x.a.k.u x.a.fld x.σ.inl 0 x.σ.pst x.σ.pins x.σ.core

structure Keep (x : AArgsR A LoopA) (σ : DS A.C) (g : A.G) : Prop where
  same : σ = { x.σ with core := σ.core, pst := σ.pst }
  grows : A.Grows x.σ x.g σ g
  lo : A.LoOK g x.lo
  fv : A.fv σ g = fvxR A x

/-- The registers at every cut after the entry. -/
def Regs (x : AArgsR A LoopA) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec + 40#64 = t.regs.rsp.toBitVec ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧ s.regs.rbx.toBitVec = x.a.T

inductive Cut (St G Q : Type)
  /-- the entry -/
  | entry
  /-- the head of round `v`: every variant below `v` is refused -/
  | variant (σ : St) (g : G) (v : Nat) (spw : List (BitVec 64))
  /-- `i` proofs of round `v` are substituted (`sps`); the view is open: `x0 recs F` its split at the round's state,
  `xq` the cells' values now -/
  | subst (σ : St) (g : G) (v : Nat) (cv : Handle × Handle) (q : Pins.PinSetH) (x0 xq : Q) (recs : List (BitVec 64))
      (F : SepProp) (i : Nat) (sps : List Handle) (spw : List (BitVec 64))
  /-- the proofs `sps` of round `v` are ready, in the caller's words (`own`) or in the op block -/
  | att (σ : St) (g : G) (v : Nat) (q : Pins.PinSetH) (sps : List Handle) (own : Bool) (spw : List (BitVec 64))

/-- The caller's cells: the task record and its last eight words. -/
def TX (x : AArgsR A LoopA) (spw : List (BitVec 64)) : SepProp :=
  TaskCells x.a.T x.S x.a.k ∗ ((x.a.T + 32#64) ↦₆₄* spw)

/-- The memory of a cut with a closed view. -/
def MemC (x : AArgsR A LoopA) (R : SepProp) (ra : Int64) (t : MachineData) (σ : DS A.C) (g : A.G)
    (spw : List (BitVec 64)) (s : MachineData) : DataMem → Prop :=
  Satisfies (Stk x.lo s.regs.rsp.toBitVec ra t ∗ (ACellsR A x.S x.B x.d σ g ∗ (TX A x spw ∗ R)))

/-- The memory of the cut with the open view. -/
def MemO {T : Tables2} (W : BitVec 64) (x : AArgsR A LoopA) (R : SepProp) (ra : Int64) (t : MachineData) (xq : QX T)
    (recs : List (BitVec 64)) (F : SepProp) (spw : List (BitVec 64)) (s : MachineData) : DataMem → Prop :=
  Satisfies (Stk x.lo s.regs.rsp.toBitVec ra t ∗ ((DeclCells x.S x.d ∗ (QCells xq ∗ (W ↦₆₄* recs) ∗ F)) ∗
    (TX A x spw ∗ R)))

/-- **The cut table of `sg_loop`.** -/
def cuts (T : Tables2) (W : BitVec 64) (x : AArgsR A LoopA) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut (DS A.C) A.G (QX T)) where
  lab
    | .entry => "sg_loop"
    | .variant .. => "sg_loop__variant"
    | .subst .. => "sg_loop__subst"
    | .att .. => "sg_loop__try"
  pre
    | .entry => fun s => s = t ∧ s.df = false ∧ s.regs.rsp.toBitVec.toNat % 16 = 8
    | .variant σ g v spw => fun s => Regs A x t s ∧ Keep A x σ g ∧ v ≤ 8 ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 v ∧
        spw.length = 8 ∧ Whole A x = loopM A.C (ldOf A x) v σ.pst (x.σ.pins.drop v) σ.core
    | .subst σ g v cv q x0 xq recs F i sps spw => fun s => Regs A x t s ∧ Keep A x σ g ∧ v < 8 ∧
        s.regs.r13.toBitVec = BitVec.ofNat 64 v ∧ x.a.k.s = some cv ∧ σ.pst.parsed[v]? = some q ∧
        s.regs.rbp.toBitVec = ConLecheX86.Prove.F9.PinsC.C16.blkAddr W v x.a.k.f ∧ spw.length = 8 ∧
        (prfOf q x.a.k.f).length ≤ 8 ∧ s.regs.r12.toBitVec = BitVec.ofNat 64 i ∧ i ≤ (prfOf q x.a.k.f).length ∧
        sps.length = i ∧ spw.take i = prfWords sps ∧
        SplitR A T W x.S x.B σ g x.lo x0 recs F ∧ MakeStep x0 xq ∧ QRep xq ∧ (A.Acc x.S x.B → QAcc xq) ∧
        MemoOK (ScaP cv.1 cv.2 xq.st) ConLecheX86.Prove.F9.PinsC.kSall xq.gen xq.ws ∧
        scaList cv.1 cv.2 ((prfOf q x.a.k.f).take i) (stOR A σ) = some (sps, xq.st) ∧
        Whole A x = afterHits A.C (ldOf A x) (rdOf x.a.k v σ.pst (x.σ.pins.drop (v + 1)) q) (prfOf q x.a.k.f) σ.core ∧
        (∀ h ∈ sps, ∃ E, xq.st.decodeE h = some E) ∧ PinsDSOKR A σ
    | .att σ g v q sps own spw => fun s => Regs A x t s ∧ Keep A x σ g ∧ v < 8 ∧
        s.regs.r13.toBitVec = BitVec.ofNat 64 v ∧ σ.pst.parsed[v]? = some q ∧
        s.regs.rbp.toBitVec = ConLecheX86.Prove.F9.PinsC.C16.blkAddr W v x.a.k.f ∧ spw.length = 8 ∧
        (∀ h ∈ sps, LiveER A σ h) ∧ sps.length ≤ 8 ∧ sps.length = (prfOf q x.a.k.f).length ∧
        s.regs.rdx.toBitVec =
          (if own then x.a.T else ConLecheX86.Prove.F9.PinsC.C16.blkAddr W v x.a.k.f) + 32#64 ∧
        (own = true → spw.take sps.length = prfWords sps) ∧ (own = false → sps = prfOf q x.a.k.f) ∧
        Whole A x = afterSps A.C (ldOf A x) (rdOf x.a.k v σ.pst (x.σ.pins.drop (v + 1)) q) sps σ.core
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((loopA A x.S).pre x t.noMem ∗ R))
    | .variant σ g _ spw => fun s => MemC A x R ra t σ g spw s
    | .subst _ _ _ _ _ _ xq recs F _ _ spw => fun s => MemO A W x R ra t xq recs F spw s
    | .att σ g _ _ _ _ spw => fun s => MemC A x R ra t σ g spw s
  meas
    | .entry => fun _ => 10000
    | .variant _ _ v _ => fun _ => 100 * (9 - v) + 50
    | .subst _ _ v _ _ _ _ _ _ i _ _ => fun _ => 100 * (9 - v) + 40 - i
    | .att _ _ v _ _ _ _ => fun _ => 100 * (9 - v) + 10

/-! ## Facts of the call -/

/-- The registers and the stack of the call at a cut. -/
theorem call_facts {x : AArgsR A LoopA} {t s : MachineData} (hargs : (loopA A x.S).args x t.noMem)
    (hacc : (loopA A x.S).acc x t.noMem) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hr : Regs A x t s) :
    s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
      s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat ∧
      x.lo.toNat + 1496 ≤ s.regs.rsp.toBitVec.toNat ∧ StackArea x.lo s.regs.rsp.toBitVec ∧
      WrOK s.regs.rsp.toBitVec 48 := by
  obtain ⟨h14t, h15t, -, -, hneed⟩ := hargs
  obtain ⟨-, -, hsa⟩ := hacc
  obtain ⟨hsp, h14, h15, -, -, -⟩ := hr
  change t.regs.r14.toBitVec = x.S at h14t
  change t.regs.r15.toBitVec = x.B at h15t
  change StackArea x.lo t.regs.rsp.toBitVec at hsa
  change x.lo.toNat + 1536 ≤ t.regs.rsp.toBitVec.toNat at hneed
  have hrt := t.regs.rsp.toBitVec.isLt
  have e : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 40 := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have en : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by rw [e]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine ⟨by rw [h14]; exact h14t, by rw [h15]; exact h15t, by lia, en, by lia, ?_, ?_⟩
  · rw [e]; exact hsa.below (n := 40) (by lia)
  · refine hsa.2.2.within ?_
    have h1 : (s.regs.rsp.toBitVec - x.lo).toNat = s.regs.rsp.toBitVec.toNat - x.lo.toNat := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    lia

omit [XHost] in
/-- The op blocks have a small field. -/
theorem f11 {k : Task} (h : k.f < opN) : k.f < 11 := Nat.lt_of_lt_of_le h (by decide)

end

end ConLecheX86.F2.Prove.F9.Sg.Loop
