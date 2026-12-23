import ConLecheX86.F2.Prove.F11.G4.P4BlockSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamClosed
import ConLecheX86.Prove.F11.G4.Part144.CbcModel
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86Text.F2
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.F11.Tbl.SpbCuts
import ConLecheX86.F2.Prove.F7.MajorIsProof
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part144.Cbc
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144 ConLecheX86.Prove.F11.G4.Part144.Cbc

open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G4.P4
open_if_ns ConLecheX86.F2.Prove.F11.G4.P4

/-! ## The blocks of the text -/

/-- The entry: the frame, the FVMAP (kind `FMK_CANON` = 3, A1 = params, A2 = nparams, A3 = A4 = 0), the RD
(32 bytes of the room), `ib_class_read`, the KEY array (24 bytes per class). -/
def b0 : Program := ⸨prog|
ib_check_block_classes:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $104, %rsp
  movq %rdi, 0(%rsp)
  movq %rsi, 8(%rsp)
  movq %rdx, 16(%rsp)
  movl 12(%rdi), %eax
  movq %rax, 88(%rsp)
  leaq 48(%rsp), %rax
  movq $3, 0(%rax)
  movq %rsi, 8(%rax)
  movq %rdx, 16(%rax)
  movq $0, 24(%rax)
  movq $0, 32(%rax)
  movl $32, %edi
  callq ib_alloc
  movq %rax, 24(%rsp)
  movq 0(%rsp), %rdi
  movq %rax, %rsi
  callq ib_class_read
  testl %eax, %eax
  je cl_reject
  movq 24(%rsp), %rax
  movl 4(%rax), %edi
  imulq $24, %rdi, %rdi
  callq ib_alloc
  movq %rax, 32(%rsp)
  movq %rax, %r12
  movq 24(%rsp), %rax
  movq 8(%rax), %rbx
  movl 0(%rax), %ebp⸩

/-- The slot loop's head: the motive slots get a key (`CSL_KIND` = 0), the others are skipped. -/
def b1 : Program := ⸨prog|
ib_check_block_classes__slot:
  testq %rbp, %rbp
  je ib_check_block_classes__majors
  movl 0(%rbx), %eax
  cmpl $0, %eax
  jne ib_check_block_classes__slot_next
  movl 8(%rbx), %eax
  movl 12(%rbx), %ecx
  movl 4(%rbx), %edx
  movl %eax, 0(%r12)
  movl %ecx, 4(%r12)
  movl %edx, 16(%r12)
  movl $0, 20(%r12)
  movl %edx, %edi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 8(%r12)
  xorl %r13d, %r13d⸩

/-- The canon loop: every `d` of the slot's ds through `ib_replace_fvars` at the FVMAP, into the key's list. -/
def b2 : Program := ⸨prog|
ib_check_block_classes__canon:
  movl 16(%r12), %ecx
  cmpq %rcx, %r13
  jae ib_check_block_classes__closed0
  movq 16(%rbx), %rax
  movl 0(%rax,%r13,4), %esi
  leaq 48(%rsp), %rdi
  callq ib_replace_fvars
  movq 8(%r12), %rcx
  movl %eax, 0(%rcx,%r13,4)
  addq $1, %r13
  jmp ib_check_block_classes__canon⸩

/-- The closed loop's start. -/
def b3 : Program := ⸨prog|
ib_check_block_classes__closed0:
  xorl %r13d, %r13d⸩

/-- The closed loop: no loose bvar (`has_loose_bvar_in(0, 2^32 - 1, d)`), the fvar range at most `nP`. -/
def b4 : Program := ⸨prog|
ib_check_block_classes__closed:
  movl 16(%r12), %ecx
  cmpq %rcx, %r13
  jae ib_check_block_classes__key_next
  movq 8(%r12), %rax
  movl 0(%rax,%r13,4), %edx
  xorl %edi, %edi
  movl $4294967295, %esi
  callq has_loose_bvar_in
  testl %eax, %eax
  jne cl_reject
  movq 8(%r12), %rax
  movl 0(%rax,%r13,4), %edi
  callq ib_fvar_range
  cmpq 88(%rsp), %rax
  ja cl_reject
  addq $1, %r13
  jmp ib_check_block_classes__closed⸩

/-- A key done: the KEY cursor one record on. -/
def b5 : Program := ⸨prog|
ib_check_block_classes__key_next:
  addq $24, %r12⸩

/-- A slot done: the SLOT cursor one record on, one slot fewer. -/
def b6 : Program := ⸨prog|
ib_check_block_classes__slot_next:
  addq $24, %rbx
  subq $1, %rbp
  jmp ib_check_block_classes__slot⸩

/-- The MS array (64 bytes per class) and `ib_class_majors`. -/
def b7 : Program := ⸨prog|
ib_check_block_classes__majors:
  movq 24(%rsp), %rax
  movl 4(%rax), %edi
  shlq $6, %rdi
  callq ib_alloc
  movq %rax, 40(%rsp)
  movq 0(%rsp), %rdi
  movq 8(%rsp), %rsi
  movq 16(%rsp), %rdx
  movq 32(%rsp), %rcx
  movq 24(%rsp), %r8
  movl 4(%r8), %r8d
  movq %rax, %r9
  callq ib_class_majors
  movq 0(%rsp), %rax
  movl 0(%rax), %ebx
  xorl %ebp, %ebp⸩

/-- The member loop: one class per member `t`. -/
def b8 : Program := ⸨prog|
ib_check_block_classes__member:
  cmpq %rbx, %rbp
  jae ib_check_block_classes__ok
  movq 40(%rsp), %rcx
  movq 24(%rsp), %rax
  movl 4(%rax), %edx
  xorl %r8d, %r8d⸩

/-- The count loop: the MS entries whose `TMAJ_MEMBER` is `t`. -/
def b9 : Program := ⸨prog|
ib_check_block_classes__count:
  testq %rdx, %rdx
  je ib_check_block_classes__counted
  movl 16(%rcx), %eax
  cmpq %rbp, %rax
  jne ib_check_block_classes__count_next
  addq $1, %r8⸩

/-- The count loop's step. -/
def b10 : Program := ⸨prog|
ib_check_block_classes__count_next:
  addq $64, %rcx
  subq $1, %rdx
  jmp ib_check_block_classes__count⸩

/-- The count of member `t`: exactly one. -/
def b11 : Program := ⸨prog|
ib_check_block_classes__counted:
  cmpq $1, %r8
  jne cl_reject
  addq $1, %rbp
  jmp ib_check_block_classes__member⸩

/-- The return: `RD_MS` = the MS array; `rax` = RD, `rdx` = MS. -/
def b12 : Program := ⸨prog|
ib_check_block_classes__ok:
  movq 24(%rsp), %rax
  movq 40(%rsp), %rdx
  movq %rdx, 24(%rax)
  addq $104, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- The whole function, label by label in the file's order. -/
def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12

theorem code_eq_text2 : code = ConLecheX86.Text.F2.fn.ib_check_block_classes := by rfl

/-- **The KEY array** of `nCls` records at `K`: the `|kw| / 3` records made (words `kw`), the rest any bytes. -/
def keyArr (K : BitVec 64) (kw : List (BitVec 64)) (nCls : Nat) : SepProp :=
  (K ↦₆₄* kw) ∗ memRegion (K + BitVec.ofNat 64 (8 * kw.length)) (24 * nCls - 8 * kw.length)

def FrameW (r : BitVec 64) (x : CbA) (RD K : BitVec 64) (msw : Option (BitVec 64)) (nP : Nat) : SepProp :=
  (r ↦₆₄ x.pA) ∗ ((r + 8#64) ↦₆₄ x.L) ∗ ((r + 16#64) ↦₆₄ BitVec.ofNat 64 x.params.length) ∗
    ((r + 24#64) ↦₆₄ RD) ∗ ((r + 32#64) ↦₆₄ K) ∗
    (match msw with | none => memRegion (r + 40#64) 8 | some O => (r + 40#64) ↦₆₄ O) ∗
    ((r + 48#64) ↦₆₄* [3#64, x.L, BitVec.ofNat 64 x.params.length, 0#64, 0#64]) ∗
    ((r + 88#64) ↦₆₄ BitVec.ofNat 64 nP) ∗ memRegion (r + 96#64) 8

/-- The four callee-saved registers the entry pushed, below the return cell. -/
def SavedW (r : BitVec 64) (t : MachineData) : SepProp :=
  ((r + 104#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 112#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((r + 120#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 128#64) ↦₆₄ t.regs.rbx.toBitVec)

/-- The FVMAP words of this frame, as `ib_replace_fvars` reads them (`FvmRO` at the `canon` map). -/
def fvmWords (x : CbA) : List (BitVec 64) :=
  [3#64, x.L, BitVec.ofNat 64 x.params.length, 0#64, 0#64]

variable (T : TierI) [XHost]

/-- **The model's prefix at a cut after `ib_class_read`**: the pre-pass answered `some rd` at `σa`. -/
def RanRead (a : IArgs T CbA) (rd : ClassRead) (σa : RState) : Prop :=
  @classReadF2 RState T.I a.a.p a.fe a.a.p.nP a.a.p.recs a.σ = .ok (some rd, σa)

/-- **The model's prefix at a cut after the classes' keys**: the pre-pass, then `ks.mapM (classKeyOf …)`. -/
def RanKeys (a : IArgs T CbA) (rd : ClassRead) (keys : List ClassKey) (σb : RState) : Prop :=
  ∃ σa : RState, RanRead T a rd σa ∧
    (ClassRead.classes rd.slots).mapM (@classKeyOfF2 RState T.I a.a.p.nP a.a.params) σa = .ok (keys, σb)

/-- **The model's prefix at a cut after `ib_class_majors`**: the three steps, in order. -/
def RanMajors (a : IArgs T CbA) (rd : ClassRead) (keys : List ClassKey) (ms : List TargetMajor)
    (σc : RState) : Prop :=
  ∃ σb : RState, RanKeys T a rd keys σb ∧
    @classMajorsF2 RState T.I a.a.mode a.fe a.a.p a.a.params keys σb = .ok (ms, σc)

omit [XHost] in
/-- **The whole model's answer** from the three steps and the one-class-per-member check: what the contract
asks of `rax` and `rdx` at the return. -/
theorem ran_ok {a : IArgs T CbA} {rd : ClassRead} {keys : List ClassKey} {ms : List TargetMajor}
    {σc : RState} (h : RanMajors T a rd keys ms σc)
    (hmem : ∀ t, t < a.a.p.k → CbcM.countMem ms t = 1) :
    @checkBlockClassesF2 RState T.I a.a.mode a.fe a.a.p a.a.params a.σ = .ok ((rd, ms), σc) := by
  obtain ⟨σb, ⟨σa, hread, hkeys⟩, hmaj⟩ := h
  unfold checkBlockClassesF2
  show (do let p ← @classReadF2 RState T.I a.a.p a.fe a.a.p.nP a.a.p.recs a.σ; _) = _
  rw [hread]
  show (do let p ← (ClassRead.classes rd.slots).mapM (@classKeyOfF2 RState T.I a.a.p.nP a.a.params) σa; _) = _
  rw [hkeys]
  show (do let p ← @classMajorsF2 RState T.I a.a.mode a.fe a.a.p a.a.params keys σb; _) = _
  rw [hmaj]
  have : ((List.range a.a.p.k).all (fun t => (ms.filter (·.member == some t)).length == 1)) = true :=
    (CbcM.member_check_iff ms a.a.p.k).mpr hmem
  show (if ((List.range a.a.p.k).all
        (fun t => ((ms.filter (fun x : TargetMajor => x.member == some t)).length == 1))) = true then
      (pure (rd, ms) : RM (ClassRead × List TargetMajor))
    else fail (CheckError.invalid "generated recursor: the recursor family does not have exactly one class per member (official: invalid recursor)")) σc = .ok ((rd, ms), σc)
  rw [this]
  rfl

structure SG where
  rd : ClassRead
  RD : BitVec 64
  SA : BitVec 64
  M : BitVec 64
  RC : BitVec 64
  q1 : BitVec 64
  K : BitVec 64
  kw : List (BitVec 64)
  out : List ClassKey
  s : Nat
  σ1 : RState
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64

structure KGh where
  rd : ClassRead
  RD : BitVec 64
  SA : BitVec 64
  M : BitVec 64
  RC : BitVec 64
  q1 : BitVec 64
  K : BitVec 64
  kw : List (BitVec 64)
  out : List ClassKey
  s : Nat
  key : ClassKey
  A : BitVec 64
  q : BitVec 64
  ds : List Handle
  j : Nat
  σ1 : RState
  σ2 : RState
  σ3 : RState
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64

structure MGh where
  rd : ClassRead
  RD : BitVec 64
  SA : BitVec 64
  M : BitVec 64
  RC : BitVec 64
  q1 : BitVec 64
  K : BitVec 64
  q2 : BitVec 64
  O : BitVec 64
  kw : List (BitVec 64)
  keys : List ClassKey
  ms : List TargetMajor
  tms : List (List (BitVec 64))
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  t : Nat
  i : Nat
  cnt : Nat
  E : ConLecheX86.Prove.Env.EnvImg

/-! ## The records in the room at a cut -/

def ReadMadeAt (RD SA M RC q1 : BitVec 64) (rd : ClassRead) : SepProp :=
  ⌜(RD + 32#64).toNat ≤ SA.toNat ∧ RC.toNat + 4 * rd.recCls.length ≤ q1.toNat ∧
      (Dread.motPosOf rd.slots).length < 2 ^ 32 ∧ ∀ c ∈ rd.recCls, c < 2 ^ 32⌝ ∗
    (Dread.RdCells RD rd.slots.length (Dread.motPosOf rd.slots).length SA RC ∗
      memRegion (RD + 32#64) (SA.toNat - (RD + 32#64).toNat) ∗ Dread.SlotsReg rd.slots SA M RC ∗
      IbList RC (G4T.MinorSlot.u32s rd.recCls) ∗
      memRegion (RC + BitVec.ofNat 64 (4 * rd.recCls.length))
        (q1.toNat - RC.toNat - 4 * rd.recCls.length))

omit [XHost] in
/-- The opened form is the contract's `readOut`. -/
theorem readMadeAt_readOut (RD SA M RC q1 : BitVec 64) (rd : ClassRead) :
    ReadMadeAt RD SA M RC q1 rd ⊢ Dread.readOut RD (some rd) (RD + 32#64) q1 := by
  unfold ReadMadeAt Dread.readOut
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro SA)
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro M)
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro RC)
  exact SepProp.entails_refl _

def SMade (g : SG T) (nCls : Nat) : SepProp :=
  ReadMadeAt g.RD g.SA g.M g.RC g.q1 g.rd ∗ memRegion (g.RD + 24#64) 8 ∗
    memRegion g.q1 (g.K.toNat - g.q1.toNat) ∗ keyArr g.K g.kw nCls ∗
    keySegs g.kw g.out (g.K + BitVec.ofNat 64 (24 * nCls)) g.rt

def KMade (g : KGh T) (nCls : Nat) : SepProp :=
  ReadMadeAt g.RD g.SA g.M g.RC g.q1 g.rd ∗ memRegion (g.RD + 24#64) 8 ∗
    memRegion g.q1 (g.K.toNat - g.q1.toNat) ∗
    keyArr g.K (g.kw ++ [BitVec.ofNat 64 g.key.ind ||| BitVec.ofNat 64 g.key.lvls <<< 32,
      g.A, BitVec.ofNat 64 g.key.ds.length]) nCls ∗
    keySegs g.kw g.out (g.K + BitVec.ofNat 64 (24 * nCls)) g.q ∗
    memRegion g.q (g.A.toNat - g.q.toNat) ∗ IbList g.A (g.ds.map (BitVec.ofNat 32)) ∗
    memRegion (g.A + BitVec.ofNat 64 (4 * g.ds.length)) (4 * (g.key.ds.length - g.ds.length)) ∗
    memRegion (g.A + BitVec.ofNat 64 (4 * g.key.ds.length))
      (g.rt.toNat - g.A.toNat - 4 * g.key.ds.length)

def MMade (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (a : IArgs T CbA) (g : MGh T) : SepProp :=
  ReadMadeAt g.RD g.SA g.M g.RC g.q1 g.rd ∗ memRegion (g.RD + 24#64) 8 ∗
    memRegion g.q1 (g.K.toNat - g.q1.toNat) ∗ (g.K ↦₆₄* g.kw) ∗
    keySegs g.kw g.keys (g.K + BitVec.ofNat 64 (24 * g.keys.length)) g.q2 ∗
    memRegion g.q2 (g.O.toNat - g.q2.toNat) ∗ X86WP.Heap.pointsToWords64 g.O g.tms.flatten ∗
    majSegs (a.a.mj g.E g.K g.keys g.kw g.O) g.ms g.tms
      (g.O + BitVec.ofNat 64 (64 * g.keys.length)) g.rt

variable (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

/-- The measures' radix: above every inner count (a u32 count of slots, classes or members). -/
def BIG : Nat := 2 ^ 33 + 8

/-- What holds at every cut below the entry: the frame's `rsp`, the knot's two registers, the direction
flag and the kept tables, the entry state's arguments and access facts, the alignment, and the tier's facts
of the ghost's state, image, fuel word and room top (the `ibC` form). -/
def Base (nd : Nat) (a : IArgs T CbA) (t s : MachineData) (σ : RState) (x : KImg T.V) (φ : Nat)
    (rt : BitVec 64) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 136#64 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (cbcC T L (nd + 96)).args a s0 ∧
      (cbcC T L (nd + 96)).acc a s0) ∧
    s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
    KRep T.V a.fe x σ ∧ IGeom T a.x x ∧ KAcc T.V a.S a.B x ∧ a.σ.store.Ext σ.store ∧ φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ.store a.x.img x.img ∧
    a.rt.toNat ≤ rt.toNat ∧ IbRoomOK a.rb rt a.rl

/-- The memory at every cut: the return cell and the four saved registers above the frame words, the
frame's own words (`frame`), the reduction state's cells, the fuel word, the room at the top `rt`, the
argument records the contract lends, what the text has made in the room (`made`) and the stack area. -/
def CMem (nd : Nat) (a : IArgs T CbA) (R : SepProp) (ra : Int64) (t : MachineData) (r : BitVec 64)
    (x : KImg T.V) (φ : Nat) (rt : BitVec 64) (frame made : SepProp) : SepProp :=
  ((r + 136#64) ↦₆₄ ra.toBitVec) ∗ SavedW r t ∗ frame ∗
    (KCells T.V a.S a.B x ∗ KnotWords a.S a.lim φ false ∗ IbRoom a.S a.rb rt a.rl ∗
      (cbcSig (nd + 96)).xcells a.a ∗ made ∗ memRegion a.lo (r.toNat - a.lo.toNat)) ∗ R

/-- The cuts of `ib_check_block_classes`. -/
inductive Cut (T : TierI)
  | entry
  | slot (g : SG T)
  | canon (g : KGh T)
  | closed (g : KGh T)
  | member (g : MGh T)
  | count (g : MGh T)

/-- The number of classes the pre-pass found (`RD_NCLS`, the KEY and MS arrays' length). -/
abbrev nCls (rd : ClassRead) : Nat := (ClassRead.classes rd.slots).length

/-- **A key's handles are live in the state** `σ`: its inductive's name, its level list, and every one of its
parameters. Every callee the text runs on a key's handles asks for this (`ib_replace_fvars` through `RfA.regs`
for the input ds, `ib_class_majors` through `MjA.regs` for the made keys), and no callee's post gives it back
on its own, so every cut row below the entry carries it for the handles its ghost holds: a cut row carries the
liveness of every handle the ghost made or still has to hand to a callee. It is re-established after a call
from the callee's `Ext` with `LiveE.ext` (and `Store.Ext`'s `decodeN`/`decodeLs`). -/
def KeyLive (k : ClassKey) (σ : RState) : Prop :=
  (σ.store.decodeN k.ind).isSome ∧ (σ.store.decodeLs k.lvls).isSome ∧ ∀ d ∈ k.ds, LiveE σ.store d

def KeyShape (out ks : List ClassKey) : Prop :=
  out.map (·.ind) = ks.map (·.ind) ∧ out.map (·.lvls) = ks.map (·.lvls) ∧
    out.map (·.ds.length) = ks.map (·.ds.length)

def SlotRegs (nd : Nat) (a : IArgs T CbA) (t s : MachineData) (g : SG T) : Prop :=
  Base T L nd a t s g.σ g.x g.φ g.rt ∧
    g.s ≤ g.rd.slots.length ∧ g.out.length = (ClassRead.classes (g.rd.slots.take g.s)).length ∧
    g.kw.length = 3 * g.out.length ∧ KeysOK g.out g.kw ∧
    s.regs.rbp.toBitVec.toNat = g.rd.slots.length - g.s ∧
    s.regs.r12.toBitVec = g.K + BitVec.ofNat 64 (24 * g.out.length) ∧
    RanRead T a g.rd g.σ1 ∧
    CbcM.MDone (@classKeyOfF2 RState T.I a.a.p.nP a.a.params) (ClassRead.classes g.rd.slots) g.σ1
      g.out.length g.out g.σ ∧
    a.rt.toNat ≤ g.RD.toNat ∧ a.rt.toNat ≤ g.q1.toNat ∧ g.q1.toNat ≤ g.K.toNat ∧
    g.K.toNat + 24 * nCls g.rd ≤ g.rt.toNat ∧
    (∀ ky ∈ ClassRead.classes g.rd.slots, KeyLive ky g.σ) ∧ (∀ ky ∈ g.out, KeyLive ky g.σ) ∧
    g.RD = a.rt ∧ g.RD.toNat + 32 ≤ g.q1.toNat ∧ g.RD.toNat + 32 ≤ g.SA.toNat ∧
    KeyShape g.out (ClassRead.classes (g.rd.slots.take g.s))

def KeyRegs (nd : Nat) (a : IArgs T CbA) (t s : MachineData) (g : KGh T) : Prop :=
  Base T L nd a t s g.σ g.x g.φ g.rt ∧
    g.s < g.rd.slots.length ∧ g.rd.slots[g.s]! = ClassSlot.motive g.key ∧
    g.out.length = (ClassRead.classes (g.rd.slots.take g.s)).length ∧
    g.kw.length = 3 * g.out.length ∧ KeysOK g.out g.kw ∧
    s.regs.rbp.toBitVec.toNat = g.rd.slots.length - g.s ∧
    s.regs.r12.toBitVec = g.K + BitVec.ofNat 64 (24 * g.out.length) ∧
    s.regs.r13.toBitVec.toNat = g.j ∧ g.j ≤ g.key.ds.length ∧
    RanRead T a g.rd g.σ1 ∧
    CbcM.MDone (@classKeyOfF2 RState T.I a.a.p.nP a.a.params) (ClassRead.classes g.rd.slots) g.σ1
      g.out.length g.out g.σ2 ∧
    g.q.toNat ≤ g.A.toNat ∧ g.A.toNat + round8 (4 * g.key.ds.length) ≤ g.rt.toNat ∧
    a.rt.toNat ≤ g.RD.toNat ∧ a.rt.toNat ≤ g.q1.toNat ∧ g.q1.toNat ≤ g.K.toNat ∧
    g.K.toNat + 24 * nCls g.rd ≤ g.q.toNat ∧
    (∀ d ∈ g.ds, d < 2 ^ 32) ∧
    (∀ ky ∈ ClassRead.classes g.rd.slots, KeyLive ky g.σ) ∧ (∀ ky ∈ g.out, KeyLive ky g.σ) ∧
    KeyLive g.key g.σ ∧ (∀ d ∈ g.ds, LiveE g.σ.store d) ∧
    g.RD = a.rt ∧ g.RD.toNat + 32 ≤ g.q1.toNat ∧ g.RD.toNat + 32 ≤ g.SA.toNat ∧
    KeyShape g.out (ClassRead.classes (g.rd.slots.take g.s))

def MemRegs (nd : Nat) (a : IArgs T CbA) (t s : MachineData) (g : MGh T) : Prop :=
  Base T L nd a t s g.σ g.x g.φ g.rt ∧
    RanMajors T a g.rd g.keys g.ms g.σ ∧ g.ms.length = g.keys.length ∧ g.tms.length = g.keys.length ∧
    (∀ i (hi : i < g.ms.length), TmOK g.ms[i] (g.tms.getD i [])) ∧
    g.keys.length = nCls g.rd ∧ nCls g.rd < 2 ^ 32 ∧ a.a.p.k < 2 ^ 32 ∧
    g.t ≤ a.a.p.k ∧ (∀ t' , t' < g.t → CbcM.countMem g.ms t' = 1) ∧
    s.regs.rbx.toBitVec.toNat = a.a.p.k ∧ s.regs.rbp.toBitVec.toNat = g.t ∧
    a.rt.toNat ≤ g.O.toNat ∧ g.O.toNat + 64 * g.ms.length ≤ g.rt.toNat ∧
    g.RD = a.rt ∧ g.RD.toNat + 32 ≤ g.q1.toNat ∧ g.q1.toNat ≤ g.K.toNat ∧
    g.K.toNat + 24 * g.keys.length ≤ g.q2.toNat ∧ g.q2.toNat ≤ g.O.toNat ∧
    KeysOK g.keys g.kw ∧ KeyShape g.keys (ClassRead.classes g.rd.slots) ∧
    (cbcSig (nd + 96)).res (g.rd, g.ms) g.σ s

def closedTest (nP : Nat) (x : Handle) : RM Bool := do
  if (← @bvarB RState T.I coreWalkFuel x) != 0 then pure false
  else pure (decide ((← @fvarB RState T.I coreWalkFuel x) ≤ nP))

omit [XHost] in
/-- `classKeyOf` as the text runs it: the canonical pass, the test, the give-up. -/
theorem classKeyOf_eq (nP : Nat) (params : List Handle) (k : ClassKey) :
    @classKeyOfF2 RState T.I nP params k = (do
      let k2 ← @classKeyCanonF2 RState T.I params k
      let closed ← k2.ds.allM (closedTest T nP)
      unless closed do
        fail (CheckError.invalid "target rec: the major's parameters mention more than the recursor's parameters")
      pure k2) := rfl

/-- The cuts' table: the label, what holds of the registers and the ghost, the memory, and the measure
(the slot nest above the member nest, each loop's own index inside its own radix `BIG`). -/
def cuts (nd : Nat) (a : IArgs T CbA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_check_block_classes"
    | .slot _ => "ib_check_block_classes__slot"
    | .canon _ => "ib_check_block_classes__canon"
    | .closed _ => "ib_check_block_classes__closed"
    | .member _ => "ib_check_block_classes__member"
    | .count _ => "ib_check_block_classes__count"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
        Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (cbcC T L (nd + 96)).args a s ∧
        (cbcC T L (nd + 96)).acc a s
    | .slot g => fun s => SlotRegs T L nd a t s g ∧
        s.regs.rbx.toBitVec = g.SA + BitVec.ofNat 64 (24 * g.s)
    | .canon g => fun s => KeyRegs T L nd a t s g ∧
        s.regs.rbx.toBitVec = g.SA + BitVec.ofNat 64 (24 * g.s) ∧
        g.ds.length = g.j ∧
        CbcM.MDone (@targetCanonParamsF2 RState T.I a.a.params) g.key.ds g.σ2 g.j g.ds g.σ
    | .closed g => fun s => KeyRegs T L nd a t s g ∧
        s.regs.rbx.toBitVec = g.SA + BitVec.ofNat 64 (24 * g.s) ∧
        g.ds.length = g.key.ds.length ∧
        g.key.ds.mapM (@targetCanonParamsF2 RState T.I a.a.params) g.σ2 = .ok (g.ds, g.σ3) ∧
        CbcM.ADone (closedTest T a.a.p.nP) g.ds g.σ3 g.j g.σ
    | .member g => fun s => MemRegs T L nd a t s g ∧ g.i = 0 ∧ g.cnt = 0
    | .count g => fun s => MemRegs T L nd a t s g ∧ g.t < a.a.p.k ∧ g.i ≤ g.ms.length ∧
        g.cnt = CbcM.countMem (g.ms.take g.i) g.t ∧
        s.regs.rcx.toBitVec = g.O + BitVec.ofNat 64 (64 * g.i) ∧
        s.regs.rdx.toBitVec.toNat = g.ms.length - g.i ∧ s.regs.r8.toBitVec.toNat = g.cnt
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((cbcC T L (nd + 96)).pre a t.noMem ∗ R))
    | .slot g => fun s => SepProp.Satisfies (CMem T nd a R ra t s.regs.rsp.toBitVec g.x g.φ g.rt
        (FrameW s.regs.rsp.toBitVec a.a g.RD g.K none a.a.p.nP) (SMade T g (nCls g.rd)))
    | .canon g => fun s => SepProp.Satisfies (CMem T nd a R ra t s.regs.rsp.toBitVec g.x g.φ g.rt
        (FrameW s.regs.rsp.toBitVec a.a g.RD g.K none a.a.p.nP) (KMade T g (nCls g.rd)))
    | .closed g => fun s => SepProp.Satisfies (CMem T nd a R ra t s.regs.rsp.toBitVec g.x g.φ g.rt
        (FrameW s.regs.rsp.toBitVec a.a g.RD g.K none a.a.p.nP) (KMade T g (nCls g.rd)))
    | .member g => fun s => SepProp.Satisfies (CMem T nd a R ra t s.regs.rsp.toBitVec g.x g.φ g.rt
        (FrameW s.regs.rsp.toBitVec a.a g.RD g.K (some g.O) a.a.p.nP) (MMade T L a g))
    | .count g => fun s => SepProp.Satisfies (CMem T nd a R ra t s.regs.rsp.toBitVec g.x g.φ g.rt
        (FrameW s.regs.rsp.toBitVec a.a g.RD g.K (some g.O) a.a.p.nP) (MMade T L a g))
  meas
    | .entry => fun _ => 2 ^ 70
    | .slot g => fun _ => (a.a.p.k + 1) * BIG + (g.rd.slots.length - g.s) * BIG + (BIG - 1)
    | .canon g => fun _ => (a.a.p.k + 1) * BIG + (g.rd.slots.length - g.s) * BIG +
        (g.key.ds.length - g.j) + g.key.ds.length + 2
    | .closed g => fun _ => (a.a.p.k + 1) * BIG + (g.rd.slots.length - g.s) * BIG +
        (g.key.ds.length - g.j) + 1
    | .member g => fun _ => (a.a.p.k - g.t) * BIG + (BIG - 1)
    | .count g => fun _ => (a.a.p.k - g.t) * BIG + (g.ms.length - g.i)

end ConLecheX86.F2.Prove.F11.G4.Part144.Cbc
