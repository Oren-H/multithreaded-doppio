import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.PinsV
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.Store.MkApp
import ConLecheX86Text.F2
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.Prove.F9.PinsC.DivModPinCuts
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.PinsC.DmGuardsIface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F7.MajorIsProof
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.F2.Prove.PinsC16.F9.PinsC.PinsVR

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Walk (MemoOK)
open ConLecheX86.Prove.F1.Decl (DeclCells)

namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.C16

/-! ## The code -/

def b0 : Program := ⸨prog|
div_mod_pin:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $104, %rsp
  movl %edi, %ebx
  callq nat_op_guard
  testl %eax, %eax
  je cl_decline
  movl 12(%rdx), %r13d
  addq %r14, %r13
  movl 4(%rdx), %eax
  shrl $8, %eax
  andl $255, %eax
  movl $128, %ecx
  imulq %rcx, %rax
  addq $128, %rax
  movq %rax, 80(%rsp)
  shlq $5, %rbx
  addq 1080(%r14), %rbx
  movl 8192(%r14), %edi
  callq env_find
  testq %rax, %rax
  je cl_decline
  movl 8364(%r14), %edi
  xorl %esi, %esi
  movl 8516(%r14), %edx
  xorl %ecx, %ecx
  callq nat_shape
  testl %eax, %eax
  je cl_decline
  movl 8368(%r14), %edi
  xorl %esi, %esi
  movl 8516(%r14), %edx
  xorl %ecx, %ecx
  callq nat_shape
  testl %eax, %eax
  je cl_decline
  movl (%r13), %eax
  cmpl $3, %eax
  ja cl_exhausted
  movl %eax, 88(%rsp)
  xorl %r12d, %r12d⸩

def b1 : Program := ⸨prog|
div_mod_pin__stmt:
  cmpl 88(%rsp), %r12d
  jae div_mod_pin__variants
  leal (%r12,%r12,4), %ebp
  leaq 4(%r13,%rbp,4), %rbp
  movl (%rbp), %eax
  cmpl $2, %eax
  ja cl_exhausted
  movl %r12d, %ecx
  shll $4, %ecx
  movl %eax, (%rsp,%rcx)
  testl %eax, %eax
  je div_mod_pin__eq
  movl 8(%rbx), %edi
  movl 20(%rbx), %esi
  movl 4(%rbp), %edx
  callq subst_const0
  movl %r12d, %ecx
  shll $4, %ecx
  movl %eax, 4(%rsp,%rcx)
  cmpl $2, (%rbp)
  jne div_mod_pin__eq
  movl 8(%rbx), %edi
  movl 20(%rbx), %esi
  movl 8(%rbp), %edx
  callq subst_const0
  movl %r12d, %ecx
  shll $4, %ecx
  movl %eax, 8(%rsp,%rcx)⸩

def b2 : Program := ⸨prog|
div_mod_pin__eq:
  movl 8(%rbx), %edi
  movl 20(%rbx), %esi
  movl 12(%rbp), %edx
  callq subst_const0
  movl %r12d, %ecx
  shll $4, %ecx
  movl %eax, 12(%rsp,%rcx)
  addl $1, %r12d
  jmp div_mod_pin__stmt⸩

def b3 : Program := ⸨prog|
div_mod_pin__variants:
  movq $0, 96(%rsp)⸩

def b4 : Program := ⸨prog|
div_mod_pin__variant:
  movq 96(%rsp), %rdi
  callq pn_variant
  testq %rax, %rax
  je cl_decline
  addq 80(%rsp), %rax
  movq %rax, %rbp
  movq 8(%rbp), %rax
  cmpq $8, %rax
  ja cl_exhausted
  movl %eax, 92(%rsp)
  addl $1, 532(%r14)
  jb div_mod_pin__wrap⸩

def b5 : Program := ⸨prog|
div_mod_pin__walk:
  xorl %r12d, %r12d⸩

def b6 : Program := ⸨prog|
div_mod_pin__subst:
  cmpl 92(%rsp), %r12d
  jae div_mod_pin__guards
  movl 8(%rbx), %edi
  movl 20(%rbx), %esi
  movl 32(%rbp,%r12,8), %edx
  callq subst_const_all
  movl %eax, 48(%rsp,%r12,4)
  addl $1, %r12d
  jmp div_mod_pin__subst⸩

def b7 : Program := ⸨prog|
div_mod_pin__guards:
  movl 88(%rsp), %r13d
  movl 92(%rsp), %eax
  cmpl %eax, %r13d
  cmovaq %rax, %r13
  movl 0(%rbp), %edi
  callq pin_term_guard
  testl %eax, %eax
  je div_mod_pin__next
  movq %rbp, %rdi
  callq dm_tp_guard
  testl %eax, %eax
  je div_mod_pin__next
  xorl %r12d, %r12d⸩

def b8 : Program := ⸨prog|
div_mod_pin__cg:
  cmpl %r13d, %r12d
  jae div_mod_pin__attempt
  movl 48(%rsp,%r12,4), %edi
  movl %r12d, %esi
  shll $4, %esi
  addq %rsp, %rsi
  callq dm_cert_guard
  testl %eax, %eax
  je div_mod_pin__next
  addl $1, %r12d
  jmp div_mod_pin__cg⸩

def b9 : Program := ⸨prog|
div_mod_pin__attempt:
  movq %rbp, %rdi
  callq dm_tp_check
  testl %eax, %eax
  je div_mod_pin__next
  movl 20(%rbx), %edi
  movl 0(%rbp), %esi
  xorl %edx, %edx
  callq defeq
  testl %eax, %eax
  je div_mod_pin__next
  xorl %r12d, %r12d⸩

def b10 : Program := ⸨prog|
div_mod_pin__cc:
  cmpl %r13d, %r12d
  jae div_mod_pin__len
  movl 48(%rsp,%r12,4), %edi
  movl %r12d, %esi
  shll $4, %esi
  addq %rsp, %rsi
  callq dm_cert_check
  testl %eax, %eax
  je div_mod_pin__next
  addl $1, %r12d
  jmp div_mod_pin__cc⸩

def b11 : Program := ⸨prog|
div_mod_pin__len:
  movl 88(%rsp), %eax
  cmpl 92(%rsp), %eax
  jne div_mod_pin__next
  addq $104, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def b12 : Program := ⸨prog|
div_mod_pin__next:
  addq $1, 96(%rsp)
  jmp div_mod_pin__variant⸩

def b13 : Program := ⸨prog|
div_mod_pin__wrap:
  callq walk_wrap
  jmp div_mod_pin__walk⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13

set_option maxRecDepth 8192 in
/-- The blocks above are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.div_mod_pin := by rfl

/-- **The core's store laws** (the concrete core: `rfl`; NatOpCertify's `CoreLaws` with the third law). -/
structure CoreLaws (C : CoreI) : Prop where
  ws : ∀ s : C.CS, C.withStore s (C.store s) = s
  sw : ∀ (s : C.CS) (st : Store), C.store (C.withStore s st) = st
  ww : ∀ (s : C.CS) (st st' : Store), C.withStore (C.withStore s st) st' = C.withStore s st'

/-- **A call that changes only the core keeps the layout's view**. -/
def FvLift [XHost] (A : ArmsIR) : Prop :=
  ∀ (σ : DS A.C) (g : A.G) (c : A.C.CS) (g' : A.G), A.Grows σ g { σ with core := c } g' →
    A.fv { σ with core := c } g' = A.fv σ g

def GrowsExt [XHost] (A : ArmsIR) : Prop :=
  ∀ (σ : DS A.C) (g : A.G) (σ' : DS A.C) (g' : A.G), A.Grows σ g σ' g' → (stOR A σ).Ext (stOR A σ')

/-! ## The model's data of a call and of a round -/

/-- The model's data fixed for the whole variant loop: the view, the literal flags, the operation's name and
its name handle, the stored value, the substituted statements, the inline handles. -/
structure MD where
  V : EnvV
  fl : Bool × Bool × Bool
  N : Name
  c : Handle
  val : Handle
  stS : List (List Handle × Handle)
  inl : Handle × Handle

/-- The data of round `k`: the pin state after its `pn_variant`, the pin list after its variant, the variant's
interned pin and type pins of the operation. -/
structure RD where
  k : Nat
  pst : Pins.PinSt
  rest : List NatOpPinSet
  pin : Handle
  tps : List (Handle × Handle)

/-- The variant loop from round `k` (M4a's `divModLoopH`). -/
abbrev loopM (C : CoreI) (d : MD) (k : Nat) (pst : Pins.PinSt) (pins : List NatOpPinSet) : WM C.CS Pins.PinSt :=
  NatPins.divModLoopHF2 C d.V d.fl d.N d.c d.val d.stS d.inl k pst pins

/-- The round's end after the attempt's answer `b`: `pure pst₁`, or the next round. -/
def contA (C : CoreI) (d : MD) (r : RD) (b : Bool) : WM C.CS Pins.PinSt :=
  if b then pure r.pst else loopM C d (r.k + 1) r.pst r.rest

/-- The round's end after the guards' answer `b`: the attempt (then `contA`), or the next round. -/
def contG (C : CoreI) (d : MD) (r : RD) (sps : List Handle) (b : Bool) : WM C.CS Pins.PinSt :=
  if b then NatPins.checkDivModPinAtHF2 C d.V d.fl d.val r.pin r.tps d.stS sps >>= contA C d r
  else loopM C d (r.k + 1) r.pst r.rest

/-- The round after the substituted proofs `sps`: the guards (pin, type pins, then every certificate's), then
`contG`. -/
def afterSps (C : CoreI) (d : MD) (r : RD) (sps : List Handle) : WM C.CS Pins.PinSt :=
  (do if ← NatPins.divModPinGuardHF2 C d.V d.fl r.pin r.tps then NatPins.certsGuardH C d.V d.fl (d.stS.zip sps)
      else pure false) >>= contG C d r sps

def afterHits (C : CoreI) (d : MD) (r : RD) (proofs : List Handle) : WM C.CS Pins.PinSt :=
  C.liftStore (NatPins.substConstAllListHF2 d.c d.val proofs) >>= afterSps C d r

/-- The empty-memo walks of `subst_const_all` over a list, in order (what the machine's subst loop computes, one
`scaM` per proof; the model's one-walk `substConstAllListH` is tied to it by the memo lemmas). -/
def scaList (n r : Handle) : List Handle → Store → Option (List Handle × Store)
  | [], st => some ([], st)
  | e :: esF2, st =>
    match scaM n r st e with
    | some (h, st') => (scaList n r esF2 st').map (fun p => (h :: p.1, p.2))
    | none => none

variable [XHost] (A : ArmsIR)

abbrev ciOf (cv : CValH) (v : Handle) (hh : ReducibilityHint) : CInfoH := .defnInfo cv v hh

/-- **The whole model run of the call**, from the entry's core state. -/
def Whole (x : AArgsR A RecK) (cv : CValH) (v : Handle) (hh : ReducibilityHint) : Except Exit (Pins.PinSt × A.C.CS) :=
  NatPins.checkDivModPinHF2 A.C x.σ.pins x.σ.pst x.σ.inl (fvxR A x) (ciOf cv v hh) cv.name x.σ.core

/-- The model data of the variant loop of this call (the substituted statements `stS`). -/
def mdOf (x : AArgsR A RecK) (cv : CValH) (v : Handle) (N : Name) (stS : List (List Handle × Handle)) : MD :=
  ⟨fvxR A x, flOfR A x, N, cv.name, v, stS, x.σ.inl⟩

/-- The op `f`'s data of the parsed variant `q`: the pin, the type pins. -/
def rdOf (k : Nat) (pst : Pins.PinSt) (rest : List NatOpPinSet) (q : Pins.PinSetH) (f : Nat) : RD :=
  ⟨k, pst, rest, q.pins.getD f 0, ConLecheX86.Prove.F9.PinsC.C16.tpsOf q f⟩

/-- The op `f`'s proofs of the parsed variant `q`. -/
def prfOf (q : Pins.PinSetH) (f : Nat) : List Handle := q.proofs.getD f []

/-! ## The frame -/

/-- The frame's base at every cut: `rsp` after the four pushes and `subq $104`. -/
abbrev fpOf (t : MachineData) : BitVec 64 := t.regs.rsp.toBitVec - 136#64

/-- **The 104-byte frame**: ST (12 u32), SP (8 u32), the op block's offset (u64), ns (u32), np (u32), v (u64). -/
def FrameCells (fp : BitVec 64) (stw spw : List (BitVec 32)) (off : BitVec 64) (ns np : BitVec 32)
    (vw : BitVec 64) : SepProp :=
  X86WP.Heap.pointsToWords32 fp stw ∗ X86WP.Heap.pointsToWords32 (fp + 48#64) spw ∗ ((fp + 80#64) ↦₆₄ off) ∗ ((fp + 88#64) ↦₃₂ ns) ∗
    ((fp + 92#64) ↦₃₂ np) ∗ ((fp + 96#64) ↦₆₄ vw)

/-- **The stack below the entry's `rsp`** at a cut: the return cell, the four pushes, the frame, the callees'
return cell and the area below it down to `lo`. -/
def StackCells (lo fp : BitVec 64) (ra : Int64) (t : MachineData) (stw spw : List (BitVec 32)) (off : BitVec 64)
    (ns np : BitVec 32) (vw : BitVec 64) : SepProp :=
  ((fp + 136#64) ↦₆₄ ra.toBitVec) ∗ ((fp + 128#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((fp + 120#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((fp + 112#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((fp + 104#64) ↦₆₄ t.regs.r13.toBitVec) ∗ FrameCells fp stw spw off ns np vw ∗
    memRegion (fp - 8#64) 8 ∗ memRegion lo ((fp - 8#64).toNat - lo.toNat)

/-- **ST holds the substituted statements `stS`**: record `i` (u32 words `4 i ..`): the hypothesis count (at most
2), the hypotheses, the equation. -/
def STOK (stw : List (BitVec 32)) (stS : List (List Handle × Handle)) : Prop :=
  stw.length = 12 ∧ stS.length ≤ 3 ∧ ∀ i, i < stS.length →
    (stS.getD i ([], 0)).1.length ≤ 2 ∧
    (stw.getD (4 * i) 0#32).toNat = (stS.getD i ([], 0)).1.length ∧
    (∀ j, j < (stS.getD i ([], 0)).1.length → (stw.getD (4 * i + 1 + j) 0#32).toNat = (stS.getD i ([], 0)).1.getD j 0) ∧
    (stw.getD (4 * i + 3) 0#32).toNat = (stS.getD i ([], 0)).2

/-- **SP holds the substituted proofs `sps`** (at most `OP_PRF_MAX` = 8). -/
def SPOK (spw : List (BitVec 32)) (sps : List Handle) : Prop :=
  spw.length = 8 ∧ sps.length ≤ 8 ∧ ∀ i, i < sps.length → (spw.getD i 0#32).toNat = sps.getD i 0

/-- The op block's offset in a record (R0 `PS_OP + PS_OPB f`). -/
abbrev offOf (f : Nat) : BitVec 64 := BitVec.ofNat 64 (128 + 128 * f)

/-! ## What every cut after the entry keeps -/

structure Keep (x : AArgsR A RecK) (cv : CValH) (v : Handle) (hh : ReducibilityHint) (N : Name) (f : Nat)
    (σ : DS A.C) (g : A.G) : Prop where
  hrec : x.a.r = .defnDecl cv v hh
  f8 : f < 8
  fN : natDivModNames[f]? = some N
  dN : (stOR A x.σ).decodeN cv.name = some N
  vD : ∃ e, (stOR A x.σ).decodeE v = some e
  wf0 : (stOR A x.σ).WF
  env0 : ∃ env, EnvOKV (stOR A x.σ) (fvxR A x) env
  same : σ = { x.σ with core := σ.core, pst := σ.pst }
  grows : A.Grows x.σ x.g σ g
  lo : A.LoOK g x.lo
  fv : A.fv σ g = fvxR A x

/-- The store at a cut extends the entry's (through `GrowsExt`). -/
theorem Keep.ext (hGE : GrowsExt A) {x : AArgsR A RecK} {cv : CValH} {v : Handle} {hh : ReducibilityHint} {N : Name}
    {f : Nat} {σ : DS A.C} {g : A.G} (h : Keep A x cv v hh N f σ g) : (stOR A x.σ).Ext (stOR A σ) :=
  hGE _ _ _ _ h.grows

theorem Keep.decs (hGE : GrowsExt A) {x : AArgsR A RecK} {cv : CValH} {v : Handle} {hh : ReducibilityHint}
    {N : Name} {f : Nat} {σ : DS A.C} {g : A.G} (h : Keep A x cv v hh N f σ g) :
    (stOR A σ).decodeN cv.name = some N ∧ ∃ e, (stOR A σ).decodeE v = some e :=
  ⟨ConLecheX86.Link.decodeN_ext (Keep.ext A hGE h) h.dN,
    let ⟨e, he⟩ := h.vD; ⟨e, ConLecheX86.Link.decodeE_ext (Keep.ext A hGE h) he⟩⟩

def Regs (x : AArgsR A RecK) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = fpOf t ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    s.regs.rbx.toBitVec = x.d.db + BitVec.ofNat 64 (32 * x.a.k)

/-- The view split at a round's state by `hV.splitR`. -/
def SplitR (T : Tables2) (W S B : BitVec 64) (σ : DS A.C) (g : A.G) (lo : BitVec 64) (x : QX T)
    (recs : List (BitVec 64)) (F : SepProp) : Prop :=
  (A.V S B σ g ⊢ QCells x ∗ (W ↦₆₄* recs) ∗ F) ∧
    ConLecheX86.Prove.F9.PinsC.C16.PinRecsOK σ.pst recs ∧ W.toNat + 8388608 < 2 ^ 64 ∧ (A.Acc S B → WrOK W (8 * 2048)) ∧
    x.S = S ∧ x.B = B ∧ x.st = stOR A σ ∧ x.V = A.fv σ g ∧ x.lo = lo ∧ QRep x ∧
    (A.Acc S B → QAcc x) ∧
    (∀ x' : QX T, CheckStep x x' → QRep x' →
      ∃ g', (QCells x' ∗ (W ↦₆₄* recs) ∗ F ⊢ A.V S B σ g') ∧ A.Grows σ g σ g' ∧ A.fv σ g' = A.fv σ g ∧
        A.LoOK g' lo) ∧
    (∀ x' : QX T, MakeStep x x' → QRep x' →
      ∃ g', (QCells x' ∗ (W ↦₆₄* recs) ∗ F ⊢ A.V S B (withStR A σ x'.st) g') ∧
        A.Grows σ g (withStR A σ x'.st) g' ∧ A.fv (withStR A σ x'.st) g' = A.fv σ g ∧ A.LoOK g' lo)

theorem splitR_of (T : Tables2) (W : BitVec 64) (hV : PinsVIR A T W) (S B : BitVec 64) (σ : DS A.C) (g : A.G)
    (lo : BitVec 64) (hlo : A.LoOK g lo) (hH : VHeldR A S B σ g) :
    ∃ (x : QX T) (recs : List (BitVec 64)) (F : SepProp), SplitR A T W S B σ g lo x recs F :=
  hV.splitR S B σ g lo hlo hH

/-! ## The statements' and the proofs' handles are expression nodes -/

/-- **The handles of the substituted statements `stS` and of the substituted proofs `sps` are expression nodes of
the store `st`** (what `dm_cert_guard` and `dm_cert_check` ask in their `regs`). The handles are made after the
entry (`subst_const0` in the statement loop, `subst_const_all` in the subst loop); every later step extends the
store, which keeps them (`ExOK.ext`). -/
def ExOK (st : Store) (stS : List (List Handle × Handle)) (sps : List Handle) : Prop :=
  (∀ j, j < stS.length → (∀ h ∈ (stS.getD j ([], 0)).1, ExprNode st h) ∧ ExprNode st (stS.getD j ([], 0)).2) ∧
  (∀ j, j < sps.length → ExprNode st (sps.getD j 0))

theorem exprNode_ext {st st' : Store} (hx : st.Ext st') {h : Handle} (hn : ExprNode st h) : ExprNode st' h := by
  obtain ⟨v, hv⟩ := hn
  obtain ⟨ent, he, hent⟩ := ConLecheX86.Prove.Store.node?_eq_some hv
  refine ⟨v, ?_⟩
  simp only [Store.node?, hx.nodes h ent he, Option.map_some]
  exact hent ▸ rfl

theorem ExOK.ext {st st' : Store} (hx : st.Ext st') {stS : List (List Handle × Handle)} {sps : List Handle}
    (h : ExOK st stS sps) : ExOK st' stS sps :=
  ⟨fun j hj => ⟨fun e he => exprNode_ext hx ((h.1 j hj).1 e he), exprNode_ext hx (h.1 j hj).2⟩,
    fun j hj => exprNode_ext hx (h.2 j hj)⟩

theorem ExOK.of_eq {st st' : Store} (he : st = st') {stS : List (List Handle × Handle)} {sps : List Handle}
    (h : ExOK st stS sps) : ExOK st' stS sps := he ▸ h

theorem ExOK.nil (st : Store) : ExOK st [] [] :=
  ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

/-- The statements' part alone (the proofs' list emptied: the head of a round). -/
theorem ExOK.stmts {st : Store} {stS : List (List Handle × Handle)} {sps : List Handle} (h : ExOK st stS sps) :
    ExOK st stS [] :=
  ⟨h.1, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

/-- One more statement (its hypotheses and its equation expression nodes). -/
theorem ExOK.snoc_stmt {st : Store} {stS : List (List Handle × Handle)} {sps : List Handle} (h : ExOK st stS sps)
    {hs : List Handle} {e : Handle} (hh : ∀ x ∈ hs, ExprNode st x) (he : ExprNode st e) :
    ExOK st (stS ++ [(hs, e)]) sps := by
  refine ⟨fun j hj => ?_, h.2⟩
  rw [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_or_ge j stS.length with hlt | hge
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
    exact h.1 j hlt
  · have hj' : j = stS.length := by omega
    subst hj'
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    exact ⟨hh, he⟩

/-- One more proof (an expression node). -/
theorem ExOK.snoc_sps {st : Store} {stS : List (List Handle × Handle)} {sps : List Handle} (h : ExOK st stS sps)
    {e : Handle} (he : ExprNode st e) : ExOK st stS (sps ++ [e]) := by
  refine ⟨h.1, fun j hj => ?_⟩
  rw [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_or_ge j sps.length with hlt | hge
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
    exact h.2 j hlt
  · have hj' : j = sps.length := by omega
    subst hj'
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    exact he

/-- The form `r_cg` and `r_cc` take. -/
theorem ExOK.hEx {st : Store} {stS : List (List Handle × Handle)} {sps : List Handle} (h : ExOK st stS sps) :
    ∀ j, j < min stS.length sps.length →
      ExprNode st (sps.getD j 0) ∧ (∀ h ∈ (stS.getD j ([], 0)).1, ExprNode st h) ∧
      ExprNode st (stS.getD j ([], 0)).2 := fun j hj =>
  ⟨h.2 j (Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)), (h.1 j (Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _))).1,
    (h.1 j (Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _))).2⟩

variable {A} in
/-- Kept across an arms' step (`GrowsExt`). -/
theorem ExOK.grows (hGE : GrowsExt A) {σ σ' : DS A.C} {g g' : A.G} (hg : A.Grows σ g σ' g')
    {stS : List (List Handle × Handle)} {sps : List Handle} (h : ExOK (stOR A σ) stS sps) :
    ExOK (stOR A σ') stS sps :=
  h.ext (hGE _ _ _ _ hg)

/-! ## The cut table -/

inductive Cut (St G Q : Type)
  /-- the entry -/
  | entry
  /-- the statement loop's head: `s` statements done (`done`), ST below `s` -/
  | stmt (N : Name) (f : Nat) (σ : St) (g : G) (s : Nat) (done : List (List Handle × Handle))
      (stw : List (BitVec 32)) (spw : List (BitVec 32)) (np : BitVec 32) (vw : BitVec 64)
  /-- the variant loop's head: round `k` -/
  | variant (N : Name) (f : Nat) (σ : St) (g : G) (stS : List (List Handle × Handle)) (k : Nat)
      (stw spw : List (BitVec 32)) (np : BitVec 32)
  | subst (N : Name) (f : Nat) (σ : St) (g : G) (stS : List (List Handle × Handle)) (k : Nat)
      (q : Pins.PinSetH) (x0 xq : Q) (recs : List (BitVec 64)) (F : SepProp) (i : Nat) (sps : List Handle)
      (stw spw : List (BitVec 32))
  /-- the guards of round `k` (the proofs substituted: `sps`) -/
  | guards (N : Name) (f : Nat) (σ : St) (g : G) (stS : List (List Handle × Handle)) (k : Nat)
      (q : Pins.PinSetH) (sps : List Handle) (stw spw : List (BitVec 32))
  /-- the certificate guard loop's head: `i` certificates guarded -/
  | cg (N : Name) (f : Nat) (σ : St) (g : G) (stS : List (List Handle × Handle)) (k : Nat)
      (q : Pins.PinSetH) (sps : List Handle) (stw spw : List (BitVec 32)) (i : Nat)
  /-- the attempt of round `k` (every guard passed) -/
  | attempt (N : Name) (f : Nat) (σ : St) (g : G) (stS : List (List Handle × Handle)) (k : Nat)
      (q : Pins.PinSetH) (sps : List Handle) (stw spw : List (BitVec 32))
  /-- the certificate check loop's head: `i` certificates checked -/
  | cc (N : Name) (f : Nat) (σ : St) (g : G) (stS : List (List Handle × Handle)) (k : Nat)
      (q : Pins.PinSetH) (sps : List Handle) (stw spw : List (BitVec 32)) (i : Nat)
  /-- the length test (`min ns np` certificates checked) -/
  | len (N : Name) (f : Nat) (σ : St) (g : G) (stS : List (List Handle × Handle)) (k : Nat)
      (q : Pins.PinSetH) (sps : List Handle) (stw spw : List (BitVec 32))
  /-- round `k` failed: to round `k + 1` -/
  | next (N : Name) (f : Nat) (σ : St) (g : G) (stS : List (List Handle × Handle)) (k : Nat)
      (stw spw : List (BitVec 32)) (np : BitVec 32)

/-- The facts of a round's cut (`guards` .. `len`): the variant `q` parsed at `k < 8` in the current pin state, the
op block's address in `rbp`, ST holds `stS` (ns of them), SP holds `sps` (np of them, all the op's proofs). -/
def RoundOK (W : BitVec 64) (f : Nat) (σ : DS A.C) (stS : List (List Handle × Handle))
    (k : Nat) (q : Pins.PinSetH) (sps : List Handle) (stw spw : List (BitVec 32)) (s : MachineData) : Prop :=
  k < 8 ∧ σ.pst.parsed[k]? = some q ∧ s.regs.rbp.toBitVec = ConLecheX86.Prove.F9.PinsC.C16.blkAddr W k f ∧ STOK stw stS ∧ SPOK spw sps ∧
    sps.length = (prfOf q f).length

/-- The frame's ns and np words of a round's cut. -/
abbrev nsW (stS : List (List Handle × Handle)) : BitVec 32 := BitVec.ofNat 32 stS.length
abbrev npW (sps : List Handle) : BitVec 32 := BitVec.ofNat 32 sps.length

/-- The memory of a closed cut (the view as `ACells`). -/
def MemC (x : AArgsR A RecK) (R : SepProp) (ra : Int64) (t : MachineData) (σ : DS A.C) (g : A.G)
    (stw spw : List (BitVec 32)) (off : BitVec 64) (ns np : BitVec 32) (vw : BitVec 64) : DataMem → Prop :=
  SepProp.Satisfies (StackCells x.lo (fpOf t) ra t stw spw off ns np vw ∗ (ACellsR A x.S x.B x.d σ g ∗ R))

/-- The measure's base of round `k`. -/
abbrev rb (k : Nat) : Nat := 100 * (9 - k)

/-- **The cut table of `div_mod_pin`**. -/
def cuts (T : Tables2) (W : BitVec 64) (x : AArgsR A RecK) (cv : CValH) (v : Handle) (hh : ReducibilityHint)
    (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut (DS A.C) A.G (QX T)) where
  lab
    | .entry => "div_mod_pin"
    | .stmt .. => "div_mod_pin__stmt"
    | .variant .. => "div_mod_pin__variant"
    | .subst .. => "div_mod_pin__subst"
    | .guards .. => "div_mod_pin__guards"
    | .cg .. => "div_mod_pin__cg"
    | .attempt .. => "div_mod_pin__attempt"
    | .cc .. => "div_mod_pin__cc"
    | .len .. => "div_mod_pin__len"
    | .next .. => "div_mod_pin__next"
  pre
    | .entry => fun s => s = t ∧ s.df = false ∧ s.regs.rsp.toBitVec.toNat % 16 = 8
    | .stmt N f σ g s done stw spw _ _ => fun st => Regs A x t st ∧ Keep A x cv v hh N f σ g ∧
        σ.pst = x.σ.pst ∧ spw.length = 8 ∧
        st.regs.r12.toBitVec = BitVec.ofNat 64 s ∧
        st.regs.r13.toBitVec = x.S + BitVec.ofNat 64 (11392 + 64 * f) ∧
        s ≤ (divModCertStmts N).length ∧ (divModCertStmts N).length ≤ 3 ∧ done.length = s ∧
        STOK stw done ∧
        Whole A x cv v hh = (NatPins.stmtsSubstH.goF2 A.C cv.name v ((divModCertStmts N).drop s) >>= fun tl =>
          NatPins.divModLoopHF2 A.C (fvxR A x) (flOfR A x) N cv.name v (done ++ tl) x.σ.inl 0 x.σ.pst x.σ.pins) σ.core ∧
        ExOK (stOR A σ) done []
    | .variant N f σ g stS k stw spw _ => fun s => Regs A x t s ∧ Keep A x cv v hh N f σ g ∧
        k ≤ 8 ∧ STOK stw stS ∧ spw.length = 8 ∧ stS.length = (divModCertStmts N).length ∧
        Whole A x cv v hh = loopM A.C (mdOf A x cv v N stS) k σ.pst (x.σ.pins.drop k) σ.core ∧
        ExOK (stOR A σ) stS []
    | .subst N f σ g stS k q x0 xq recs F i sps stw spw => fun s => Regs A x t s ∧ Keep A x cv v hh N f σ g ∧
        k < 8 ∧ σ.pst.parsed[k]? = some q ∧ s.regs.rbp.toBitVec = ConLecheX86.Prove.F9.PinsC.C16.blkAddr W k f ∧ STOK stw stS ∧
        spw.length = 8 ∧ (prfOf q f).length ≤ 8 ∧ stS.length = (divModCertStmts N).length ∧
        s.regs.r12.toBitVec = BitVec.ofNat 64 i ∧ i ≤ (prfOf q f).length ∧ sps.length = i ∧
        (∀ j, j < i → (spw.getD j 0#32).toNat = sps.getD j 0) ∧
        SplitR A T W x.S x.B σ g x.lo x0 recs F ∧ MakeStep x0 xq ∧ QRep xq ∧ (A.Acc x.S x.B → QAcc xq) ∧
        MemoOK (ScaP cv.name v xq.st) kSall xq.gen xq.ws ∧
        scaList cv.name v ((prfOf q f).take i) (stOR A σ) = some (sps, xq.st) ∧
        Whole A x cv v hh = afterHits A.C (mdOf A x cv v N stS)
          (rdOf k σ.pst (x.σ.pins.drop (k + 1)) q f) (prfOf q f) σ.core ∧
        ExOK xq.st stS sps ∧ PinsDSOKR A σ
    | .guards N f σ g stS k q sps stw spw => fun s => Regs A x t s ∧ Keep A x cv v hh N f σ g ∧
        RoundOK A W f σ stS k q sps stw spw s ∧ stS.length = (divModCertStmts N).length ∧
        Whole A x cv v hh = afterSps A.C (mdOf A x cv v N stS) (rdOf k σ.pst (x.σ.pins.drop (k + 1)) q f) sps σ.core ∧
        ExOK (stOR A σ) stS sps
    | .cg N f σ g stS k q sps stw spw i => fun s => Regs A x t s ∧ Keep A x cv v hh N f σ g ∧
        RoundOK A W f σ stS k q sps stw spw s ∧ stS.length = (divModCertStmts N).length ∧
        s.regs.r12.toBitVec = BitVec.ofNat 64 i ∧
        s.regs.r13.toBitVec = BitVec.ofNat 64 (min stS.length sps.length) ∧ i ≤ min stS.length sps.length ∧
        Whole A x cv v hh = (NatPins.certsGuardH A.C (fvxR A x) (flOfR A x) ((stS.zip sps).drop i) >>=
          contG A.C (mdOf A x cv v N stS) (rdOf k σ.pst (x.σ.pins.drop (k + 1)) q f) sps) σ.core ∧
        ExOK (stOR A σ) stS sps
    | .attempt N f σ g stS k q sps stw spw => fun s => Regs A x t s ∧ Keep A x cv v hh N f σ g ∧
        RoundOK A W f σ stS k q sps stw spw s ∧ stS.length = (divModCertStmts N).length ∧
        s.regs.r13.toBitVec = BitVec.ofNat 64 (min stS.length sps.length) ∧
        Whole A x cv v hh = contG A.C (mdOf A x cv v N stS) (rdOf k σ.pst (x.σ.pins.drop (k + 1)) q f) sps true
          σ.core ∧
        ExOK (stOR A σ) stS sps
    | .cc N f σ g stS k q sps stw spw i => fun s => Regs A x t s ∧ Keep A x cv v hh N f σ g ∧
        RoundOK A W f σ stS k q sps stw spw s ∧ stS.length = (divModCertStmts N).length ∧
        s.regs.r12.toBitVec = BitVec.ofNat 64 i ∧
        s.regs.r13.toBitVec = BitVec.ofNat 64 (min stS.length sps.length) ∧ i ≤ min stS.length sps.length ∧
        Whole A x cv v hh = (NatPins.checkDivModCertsHF2 A.C (fvxR A x) (flOfR A x) (stS.drop i) (sps.drop i) >>=
          contA A.C (mdOf A x cv v N stS) (rdOf k σ.pst (x.σ.pins.drop (k + 1)) q f)) σ.core ∧
        ExOK (stOR A σ) stS sps
    | .len N f σ g stS k q sps stw spw => fun s => Regs A x t s ∧ Keep A x cv v hh N f σ g ∧
        RoundOK A W f σ stS k q sps stw spw s ∧ stS.length = (divModCertStmts N).length ∧
        Whole A x cv v hh = (NatPins.checkDivModCertsHF2 A.C (fvxR A x) (flOfR A x)
          (stS.drop (min stS.length sps.length)) (sps.drop (min stS.length sps.length)) >>=
          contA A.C (mdOf A x cv v N stS) (rdOf k σ.pst (x.σ.pins.drop (k + 1)) q f)) σ.core ∧
        ExOK (stOR A σ) stS sps
    | .next N f σ g stS k stw spw _ => fun s => Regs A x t s ∧ Keep A x cv v hh N f σ g ∧
        k < 8 ∧ STOK stw stS ∧ spw.length = 8 ∧ stS.length = (divModCertStmts N).length ∧
        Whole A x cv v hh = loopM A.C (mdOf A x cv v N stS) (k + 1) σ.pst (x.σ.pins.drop (k + 1)) σ.core ∧
        ExOK (stOR A σ) stS []
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((divModCR A).pre x t.noMem ∗ R))
    | .stmt N f σ g _ _ stw spw np vw => fun _ => MemC A x R ra t σ g stw spw (offOf f)
        (BitVec.ofNat 32 (divModCertStmts N).length) np vw
    | .variant _ f σ g stS k stw spw np => fun _ => MemC A x R ra t σ g stw spw (offOf f) (nsW stS) np
        (BitVec.ofNat 64 k)
    | .subst _ f _ _ stS k q _ xq recs F _ _ stw spw => fun _ => SepProp.Satisfies
        (StackCells x.lo (fpOf t) ra t stw spw (offOf f) (nsW stS) (npW (prfOf q f)) (BitVec.ofNat 64 k) ∗
          ((DeclCells x.S x.d ∗ (QCells xq ∗ (W ↦₆₄* recs) ∗ F)) ∗ R))
    | .guards _ f σ g stS k _ sps stw spw => fun _ => MemC A x R ra t σ g stw spw (offOf f) (nsW stS) (npW sps)
        (BitVec.ofNat 64 k)
    | .cg _ f σ g stS k _ sps stw spw _ => fun _ => MemC A x R ra t σ g stw spw (offOf f) (nsW stS) (npW sps)
        (BitVec.ofNat 64 k)
    | .attempt _ f σ g stS k _ sps stw spw => fun _ => MemC A x R ra t σ g stw spw (offOf f) (nsW stS) (npW sps)
        (BitVec.ofNat 64 k)
    | .cc _ f σ g stS k _ sps stw spw _ => fun _ => MemC A x R ra t σ g stw spw (offOf f) (nsW stS) (npW sps)
        (BitVec.ofNat 64 k)
    | .len _ f σ g stS k _ sps stw spw => fun _ => MemC A x R ra t σ g stw spw (offOf f) (nsW stS) (npW sps)
        (BitVec.ofNat 64 k)
    | .next _ f σ g stS k stw spw np => fun _ => MemC A x R ra t σ g stw spw (offOf f) (nsW stS) np (BitVec.ofNat 64 k)
  meas
    | .entry => fun _ => 10000
    | .stmt _ _ _ _ s _ _ _ _ _ => fun _ => 5000 - s
    | .variant _ _ _ _ _ k _ _ _ => fun _ => rb k + 90
    | .subst _ _ _ _ _ k _ _ _ _ _ i _ _ _ => fun _ => rb k + 80 - i
    | .guards _ _ _ _ _ k _ _ _ _ => fun _ => rb k + 60
    | .cg _ _ _ _ _ k _ _ _ _ i => fun _ => rb k + 50 - i
    | .attempt _ _ _ _ _ k _ _ _ _ => fun _ => rb k + 40
    | .cc _ _ _ _ _ k _ _ _ _ i => fun _ => rb k + 30 - i
    | .len _ _ _ _ _ k _ _ _ _ => fun _ => rb k + 20
    | .next _ _ _ _ _ k _ _ _ => fun _ => rb k + 10

end

end ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin
