import ConLecheX86.Hand.F2.Prove.F9.NamesConstsC
import ConLecheX86.Hand.F2.Prove.F9.NamesFirstC
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsCode2
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsBase2R
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.FlagC
import ConLecheX86.Hand.Model.ResolveMark

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of wpS_open1r)
open ConLecheX86.Prove.F1.Decl (DeclRd)

namespace ConLecheX86.F2.Prove.F9.Arms.ValueCheck
open_if_ns ConLecheX86.Prove.F9.Arms.ValueCheck ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9 ConLecheX86.Prove

/-- `value_check`'s blocks. -/
def code : Program := Code.b_value_check ++ Code.b_value_check__fv ++ Code.b_value_check__names ++ Code.b_value_check__both ++ Code.b_value_check__inf ++ Code.b_value_check__cmp ++
  Code.b_value_check__range

/-! ## The model side: the checks compose to `valueM` -/

theorem valueM_of {C : CoreI} {K : ColdI C} {cv : CValH} {v vt : Handle} {fl : Bool} {σ : DS C} {c1 c2 c3 : C.CS}
    (hcl : K.closedH (C.store σ.core) v = some true) (hfv : K.hasFvarH (C.store σ.core) v = false)
    (hlp : K.allLPDefinedH (C.store σ.core) cv.lps v = some true)
    (hr : resolveAtR C K (view σ) v σ.core = .ok ((), c1))
    (hi : C.inferVal (view σ) 0 v cv.type c1 = .ok ((vt, fl), c2))
    (hd : C.defeq (view σ) 0 vt cv.type c2 = .ok (true, c3)) :
    valueMR C K cv v σ = .ok ((), { σ with core := c3 }) := by
  delta valueMR
  simp only []
  rw [hcl]
  simp only
  rw [hfv]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hlp]
  simp only
  rw [show EnvV.ofT σ.env σ.wk = view σ from rfl, hr]
  simp only
  rw [hi]
  simp only
  rw [hd]

/-- The four calls' model steps compose to `valueM` (the shapes of the callees' contracts). -/
theorem valueM_calls {C : CoreI} {K : ColdI C} {cv : CValH} {v vt : Handle} {fl : Bool} {σ σ1 σ2 σ3 σ4 : DS C}
    (hcl : K.closedH (C.store σ.core) v = some true) (hfv : K.hasFvarH (C.store σ.core) v = false)
    (h1 : pureChk (K.allLPDefinedH (C.store σ.core) cv.lps v) σ = .ok (true, σ1))
    (h2 : liftC C (resolveAtR C K (view σ1) v) σ1 = .ok ((), σ2))
    (h3 : liftC C (C.inferVal (view σ2) 0 v cv.type) σ2 = .ok ((vt, fl), σ3))
    (h4 : liftC C (C.defeq (view σ3) 0 vt cv.type) σ3 = .ok (true, σ4)) :
    valueMR C K cv v σ = .ok ((), σ4) := by
  obtain ⟨hl, rfl⟩ := ConLecheX86.F2.Prove.F9.Arms.pureChk_ok h1
  obtain ⟨e2, hs2⟩ := ConLecheX86.F2.Prove.F9.Arms.liftC_ok h2
  obtain ⟨c2, rfl⟩ : ∃ c, σ2 = { σ1 with core := c } := ⟨_, hs2⟩
  obtain ⟨e3, hs3⟩ := ConLecheX86.F2.Prove.F9.Arms.liftC_ok h3
  obtain ⟨c3, rfl⟩ : ∃ c, σ3 = { σ1 with core := c } := ⟨_, hs3⟩
  obtain ⟨e4, hs4⟩ := ConLecheX86.F2.Prove.F9.Arms.liftC_ok h4
  obtain ⟨c4, rfl⟩ : ∃ c, σ4 = { σ1 with core := c } := ⟨_, hs4⟩
  exact valueM_of hcl hfv hl e2 e3 e4

/-- `inferVal` at a lambda. -/
theorem inferVal_lam {C : CoreI} {V : EnvV} {v p : Handle} {q : Handle × Bool} {σ σ' : DS C}
    (hl : isLamH (C.store σ.core) v = true) (h : liftC C (C.inferW V 0 v p) σ = .ok (q, σ')) :
    liftC C (C.inferVal V 0 v p) σ = .ok (q, σ') := by
  rw [← h]; unfold liftC CoreI.inferVal; rw [if_pos hl]

/-- `inferVal` at any other term. -/
theorem inferVal_other {C : CoreI} {V : EnvV} {v p r : Handle} {σ σ' : DS C}
    (hl : isLamH (C.store σ.core) v = false) (h : liftC C (C.infer V 0 v) σ = .ok (r, σ')) :
    liftC C (C.inferVal V 0 v p) σ = .ok ((r, false), σ') := by
  obtain ⟨e, hs⟩ := ConLecheX86.F2.Prove.F9.Arms.liftC_ok h
  unfold liftC CoreI.inferVal
  rw [if_neg (by rw [hl]; exact Bool.false_ne_true), e]
  exact congrArg (fun z => Except.ok ((r, false), z)) hs.symm

/-! ## The machine side -/

variable [XHost] (A : ArmsIR)

/-- The cuts: the entry; the test of the free-variable bit; the comparison, at the state `p` that the inference left, of the
handle `vt` in `eax`; and before it, the inference of a value that is no lambda. -/
inductive Cut | entry | fv | names (p : DS A.C × A.G) | both (p : DS A.C × A.G) | inf (p : DS A.C × A.G) | cmp (p : DS A.C × A.G) (vt : Handle)

/-- At `value_check__fv` (`rsp` = the entry's `rsp - 40`, four words pushed): `rbx` the list, `rbp` the type, `r12`
the value, `rax` a header word of the value whose bit 8 is its free-variable bit; the value is closed; the model state
is the entry's (the walk changed none of it), its layout `g'` (in the memory) grown from the entry's. -/
def FvRegs (x : AArgsR A VcArgs) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧
  s.regs.rbx.toBitVec = x.a.L ∧ s.regs.rbp.toBitVec.toNat = x.a.cv.type ∧ s.regs.r12.toBitVec.toNat = x.a.v ∧
  (A.K.hasFvarH (stOR A x.σ) x.a.v = true ↔ s.regs.rax.toBitVec.toNat / 256 % 2 = 1) ∧
  A.K.closedH (stOR A x.σ) x.a.v = some true ∧
  A.LpsL x.S x.B x.d x.a.L x.a.cv.lps ∧ LiveER A x.σ x.a.cv.type ∧ LiveER A x.σ x.a.v ∧
  A.LoOK x.g x.lo ∧ x.lo.toNat + vcKNeed ≤ t.regs.rsp.toBitVec.toNat ∧
  (A.Acc x.S x.B ∧ DeclRd x.S x.d) ∧ StackArea x.lo t.regs.rsp.toBitVec

/-- At `value_check__names`: the names of the value are answered, the state is `p`; what the constants, the inference and the comparison still
have to say for the whole check to accept. -/
def NamesRegs (x : AArgsR A VcArgs) (p : DS A.C × A.G) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧ s.regs.rbp.toBitVec.toNat = x.a.cv.type ∧
  s.regs.r12.toBitVec.toNat = x.a.v ∧ LiveER A p.1 x.a.v ∧ LiveER A p.1 x.a.cv.type ∧
  A.LoOK p.2 x.lo ∧ x.lo.toNat + vcKNeed ≤ t.regs.rsp.toBitVec.toNat ∧
  (A.Acc x.S x.B ∧ DeclRd x.S x.d) ∧ StackArea x.lo t.regs.rsp.toBitVec ∧ A.Grows x.σ x.g p.1 p.2 ∧
  ∀ σ2, liftC A.C (resolveAtR A.C A.K (view p.1) x.a.v) p.1 = .ok ((), σ2) →
    ∀ vt fl σ3 σ4, liftC A.C (A.C.inferVal (view σ2) 0 x.a.v x.a.cv.type) σ2 = .ok ((vt, fl), σ3) →
      liftC A.C (A.C.defeq (view σ3) 0 vt x.a.cv.type) σ3 = .ok (true, σ4) →
      valueMR A.C A.K x.a.cv x.a.v x.σ = .ok ((), σ4)

/-- At `value_check__both`: the names and the constants of the value are answered, the state is `p`; what the inference and the
comparison still have to say for the whole check to accept. -/
def BothRegs (x : AArgsR A VcArgs) (p : DS A.C × A.G) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧ s.regs.rbp.toBitVec.toNat = x.a.cv.type ∧
  s.regs.r12.toBitVec.toNat = x.a.v ∧ LiveER A p.1 x.a.v ∧ LiveER A p.1 x.a.cv.type ∧
  A.LoOK p.2 x.lo ∧ x.lo.toNat + vcKNeed ≤ t.regs.rsp.toBitVec.toNat ∧
  (A.Acc x.S x.B ∧ DeclRd x.S x.d) ∧ StackArea x.lo t.regs.rsp.toBitVec ∧ A.Grows x.σ x.g p.1 p.2 ∧
  ∀ vt fl σ3 σ4, liftC A.C (A.C.inferVal (view p.1) 0 x.a.v x.a.cv.type) p.1 = .ok ((vt, fl), σ3) →
    liftC A.C (A.C.defeq (view σ3) 0 vt x.a.cv.type) σ3 = .ok (true, σ4) →
    valueMR A.C A.K x.a.cv x.a.v x.σ = .ok ((), σ4)

/-- At `value_check__inf`: the arguments of `infer`, the value no lambda; what the inference and the comparison still have to say
for the whole check to accept. -/
def InfRegs (x : AArgsR A VcArgs) (p : DS A.C × A.G) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧ s.regs.rbp.toBitVec.toNat = x.a.cv.type ∧
  s.regs.rdi.toBitVec.toNat = x.a.v ∧ s.regs.rsi.toBitVec = 0#64 ∧ s.regs.rdx.toBitVec = 0#64 ∧
  LiveER A p.1 x.a.v ∧ LiveER A p.1 x.a.cv.type ∧
  A.LoOK p.2 x.lo ∧ x.lo.toNat + vcKNeed ≤ t.regs.rsp.toBitVec.toNat ∧
  (A.Acc x.S x.B ∧ DeclRd x.S x.d) ∧ StackArea x.lo t.regs.rsp.toBitVec ∧ A.Grows x.σ x.g p.1 p.2 ∧
  ∀ vt σ3 σ4, liftC A.C (A.C.infer (view p.1) 0 x.a.v) p.1 = .ok (vt, σ3) →
    liftC A.C (A.C.defeq (view σ3) 0 vt x.a.cv.type) σ3 = .ok (true, σ4) →
    valueMR A.C A.K x.a.cv x.a.v x.σ = .ok ((), σ4)

/-- At `value_check__cmp`: `rbp` the declared type, `eax` the handle to compare with it; what the comparison still has to say for
the whole check to accept. -/
def CmpRegs (x : AArgsR A VcArgs) (p : DS A.C × A.G) (vt : Handle) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧ s.regs.rbp.toBitVec.toNat = x.a.cv.type ∧
  s.regs.rax.toBitVec.toNat % 2 ^ 32 = vt ∧ LiveER A p.1 vt ∧ LiveER A p.1 x.a.cv.type ∧
  A.LoOK p.2 x.lo ∧ x.lo.toNat + vcKNeed ≤ t.regs.rsp.toBitVec.toNat ∧
  (A.Acc x.S x.B ∧ DeclRd x.S x.d) ∧ StackArea x.lo t.regs.rsp.toBitVec ∧ A.Grows x.σ x.g p.1 p.2 ∧
  ∀ σ4, liftC A.C (A.C.defeq (view p.1) 0 vt x.a.cv.type) p.1 = .ok (true, σ4) →
    valueMR A.C A.K x.a.cv x.a.v x.σ = .ok ((), σ4)

/-- The cut table; `cw` the word `rcx` at the entry, kept in the frame. -/
def cuts (cw : BitVec 64) (x : AArgsR A VcArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut A) where
  lab
    | .entry => "value_check" | .fv => "value_check__fv" | .names .. => "value_check__names" | .both .. => "value_check__both" | .inf .. => "value_check__inf"
    | .cmp .. => "value_check__cmp"
  pre
    | .entry => fun s => s.regs.rcx.toBitVec = cw ∧ s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (vcK A).args x s ∧ (vcK A).acc x s
    | .fv => fun s => FvRegs A x t s
    | .names p => fun s => NamesRegs A x p t s
    | .both p => fun s => BothRegs A x p t s
    | .inf p => fun s => InfRegs A x p t s
    | .cmp p vt => fun s => CmpRegs A x p vt t s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((vcK A).pre x t.noMem ∗ R))
    | .fv => fun s => SepProp.Satisfies (((((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ cw) ∗
        memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8)) ∗
        ((∃∗ g' : A.G, ⌜A.Grows x.σ x.g x.σ g'⌝ ∗ (ACellsR A x.S x.B x.d x.σ g' ∗
          memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat))) ∗ R))
    | .names p | .both p | .inf p | .cmp p _ => fun s => SepProp.Satisfies (((((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ cw) ∗
        memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8)) ∗
        ((ACellsR A x.S x.B x.d p.1 p.2 ∗
          memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 5
    | .fv => fun _ => 4
    | .names .. => fun _ => 3
    | .both .. => fun _ => 2
    | .inf .. => fun _ => 1
    | .cmp .. => fun _ => 0

omit [XHost] in
/-- A handle below `2^32` survives `movl`. -/
theorem zext32 {w : BitVec 64} {h : Nat} (hw : w.toNat = h) (hh : h < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = h := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hw]
  have h1 : h % 2 ^ 32 = h := Nat.mod_eq_of_lt hh
  rw [h1]; exact Nat.mod_eq_of_lt (by lia)

omit [XHost] in
/-- `cmpb $6, 0(%r15,%r12,4)`: the tag byte of the header unit. -/
theorem tag8 {u : BitVec 32} (h : (u.setWidth 64).toNat % 256 = 6) : BitVec.setWidth 8 u = 6#8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h ⊢
  have := u.isLt
  lia

omit [XHost] in
theorem tag8' {u : BitVec 32} (h : BitVec.setWidth 8 u = 6#8) : (u.setWidth 64).toNat % 256 = 6 := by
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1 ⊢
  have := u.isLt
  lia

omit [XHost] in
/-- `movl %ebp, %esi; shlq $32, %rsi`: a handle in the upper half. -/
theorem shl32 {w : BitVec 64} {h : Nat} (hw : w.toNat = h) (hh : h < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w) <<< 32).toNat = h * 2 ^ 32 := by
  rw [BitVec.toNat_shiftLeft, zext32 hw hh, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by lia)

omit [XHost] in
/-- Six 8-byte cells below `r` as one 48-byte region. -/
theorem region48 (r : BitVec 64) :
    memRegion (r - 48#64) 48 = memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 8 ∗ memRegion (r - 32#64) 8 ∗
      memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  rw [show (48 : Nat) = 8 + (8 + (8 + (8 + (8 + 8)))) from rfl, memRegion_split _ 8 _ (by decide),
    memRegion_split _ 8 _ (by decide), memRegion_split _ 8 _ (by decide), memRegion_split _ 8 _ (by decide),
    memRegion_split _ 8 8 (by decide)]
  have e1 : r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5]

/-- `rcx`'s flag as the text asks it: bit 3 of the word's low half. -/
theorem flag8 {w : BitVec 64} {k : Bool} (h : w.toNat = 8 * k.toNat) : (BitVec.setWidth 32 w &&& 8#32) = 0#32 ↔ k = false := by
  have e : w = BitVec.ofNat 64 w.toNat := by simp
  rw [e, h]
  cases k <;> decide

omit [XHost] in
theorem and_mask (x : Nat) : x &&& 4294901760 = x / 65536 % 65536 * 65536 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, show (65536 : Nat) = 2 ^ 16 from rfl, Nat.testBit_mul_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow]
  rcases Nat.lt_or_ge i 32 with h | h
  · have key : ∀ i, i < 32 → Nat.testBit 4294901760 i = decide (16 ≤ i) := by decide
    rw [key i h]
    by_cases h16 : 16 ≤ i
    · have : i - 16 < 16 := by lia
      simp [h16, this, Nat.sub_add_cancel h16]
    · simp [h16]
  · have h1 : (4294901760 : Nat).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (4294901760 : Nat) < 2 ^ 32)
        (Nat.pow_le_pow_right (by decide) h))
    rw [h1]
    have h2 : decide (i - 16 < 16) = false := by simp; lia
    rw [h2]; simp

omit [XHost] in
theorem and_256 (x : Nat) : x &&& 256 = x / 256 % 2 * 256 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mul_two_pow,
    show (2 : Nat) = 2 ^ 1 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow]
  rcases Nat.lt_trichotomy i 8 with h | h | h
  · have : decide (8 ≤ i) = false := by simp; lia
    rw [this]; simp; lia
  · subst h; simp
  · have : decide (i - 8 < 1) = false := by simp; lia
    rw [this]; simp; lia

omit [XHost] in
theorem mask_toNat (w : BitVec 64) :
    (BitVec.setWidth 32 w &&& 4294901760#32).toNat = rangeOf w * 65536 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, show (4294901760#32).toNat = 4294901760 from rfl, and_mask]
  simp only [rangeOf]
  have : w.toNat % 2 ^ 32 / 65536 % 65536 = w.toNat / 2 ^ 16 % 2 ^ 16 := by lia
  rw [this]

omit [XHost] in
theorem range_zero {w : BitVec 64} (h : BitVec.setWidth 32 w &&& 4294901760#32 = 0#32) : rangeOf w = 0 := by
  have := congrArg BitVec.toNat h
  rw [mask_toNat] at this
  simp at this
  lia

omit [XHost] in
theorem range_sat {w : BitVec 64} (h : BitVec.setWidth 32 w &&& 4294901760#32 = 4294901760#32) :
    rangeOf w = 65535 := by
  have := congrArg BitVec.toNat h
  rw [mask_toNat] at this
  have h2 : (4294901760#32).toNat = 4294901760 := rfl
  lia

omit [XHost] in
theorem lo_zext (u : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 u) = u := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := u.isLt
  lia

omit [XHost] in
/-- `range_zero` at the unit. -/
theorem range_zero32 {u : BitVec 32} (h : u &&& 4294901760#32 = 0#32) : rangeOf (u.setWidth 64) = 0 :=
  range_zero (by rw [lo_zext]; exact h)

omit [XHost] in
/-- `range_sat` at the unit. -/
theorem range_sat32 {u : BitVec 32} (h : u &&& 4294901760#32 = 4294901760#32) : rangeOf (u.setWidth 64) = 65535 :=
  range_sat (by rw [lo_zext]; exact h)

omit [XHost] in
theorem fv_zero {w : BitVec 64} (h : BitVec.setWidth 32 w &&& 256#32 = 0#32) : w.toNat / 256 % 2 = 0 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, show (256#32).toNat = 256 from rfl, and_256] at this
  simp at this
  lia

omit [XHost] in
/-- Introducing a ghost existential in the middle of a frame. -/
theorem sat_ex_intro {α : Type} {P F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64} (a : α)
    (ha : φ a) (hm : m ⊨ P ∗ (C a ∗ F)) : m ⊨ P ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F) := by
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left ?_)) hm
  refine entails_trans ?_ (sepExists_intro a)
  exact pure_intro ha

/-- A `wpS` goal may assume its memory assertion of one memory (the interface repair's satisfiable frames). -/
theorem wpS_mem_intro {p Q E s M} (h : ∀ m, M m → wpS p Q E s M) : wpS p Q E s M :=
  fun m hm => h m hm m hm

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k)
    (hH : (hlbCR A).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (cw : BitVec 64) (x : AArgsR A VcArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts A cw x R ra t).Region ((vcK A).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hcw, hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, -, hlps, hlt, hlv⟩, hlo, hneed⟩,
    ⟨⟨hacc, hdacc⟩, hsa⟩⟩ := hpre
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  simp only [vcK, amCR, MachineData.noMem] at hneed ⊢
  simp only [vcKNeed, calleeNeed] at hneed
  rw [← hsp]
  rw [stack_split x.lo s.regs.rsp.toBitVec 48 (by lia), region48]
  have hst : StackAt 48 s.regs.rsp.toBitVec := hsa.guard (by lia)
  obtain ⟨hrdF, hwrF⟩ := hst
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwrF.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hwrF.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := hwrF.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw32 : WrOK (s.regs.rsp.toBitVec - 32#64) 8 := hwrF.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have htl := A.live_lt hlt.1
  have hvl := A.live_lt hlv.1
  obtain ⟨w, Fh, hV, hhdr, hrdh⟩ :=
    A.hdr x.S x.B x.σ x.g x.a.v hlv ⟨m, _, Satisfies.mono (by simp only [vcK, amCR, ACellsR]; xent) hmem⟩
  have hea : x.B + BitVec.ofNat 64 (4 * x.a.v) =
      s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec) * 4#64 := by
    rw [X86WP.Heap.WordList.ix4_addr0, zext32 hdx hvl, h15]
  have hrd0 : RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec) * 4#64) 4 :=
    hea ▸ hrdh hacc
  simp only [ACellsR]
  rw [hV, hea]
  have h48 : s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hr48 : (s.regs.rsp.toBitVec - 48#64).toNat = s.regs.rsp.toBitVec.toNat - 48 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsa48 : StackArea x.lo (s.regs.rsp.toBitVec - 48#64) := hsa.below (n := 48) (by lia)
  have hstk48 : StackAt 0 (s.regs.rsp.toBitVec - 48#64) := hsa48.guard (by rw [hr48]; lia)
  xrun hk
  ·
    have hr0 := range_zero32 (by assumption)
    xcut .fv
    · refine ⟨by show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 + 40#64; rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        by show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        hsaved.2.2.2.1, h14', h15', hdf, hkept, h14, h15, hdi, zext32 hsi htl, zext32 hdx hvl,
        hhdr.2.2.2.1, hhdr.1 hr0, hlps, hlt, hlv, hlo,
        by rw [← hsp]; simp only [vcKNeed, calleeNeed]; lia, ⟨hacc, hdacc⟩, by rw [← hsp]; exact hsa⟩
    · obtain ⟨hbx, hbp, h12, -, -, -⟩ := hsaved
      rw [← hbx, ← hbp, ← h12, ← hcw]
      refine sat_ex_intro x.g (A.grows_refl _ _) ?_
      simp only [ACellsR]
      rw [hV, hea]
      xsep hm
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.reject h14' h15' hdf hkept, by xdrop hm⟩
  ·
    have hsat := range_sat32 (by assumption)
    xcallHe hH with (⟨x.S, x.B, x.d, x.σ, x.g, x.lo, x.a.v⟩ : AArgsR A Handle) (frame := F1)
    case hd => decide
    case hmem =>
      simp only [hlbCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, ACellsR]
      rw [h48, memRegion_zero, hV, hea]; xnormt; xent
    case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      simp only [hlbCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
      exact ⟨h14, h15, ⟨by decide, by decide, zext32 hdx hvl, hlv⟩, hlo, by simp only [calleeNeed]; lia⟩
    case hacc =>
      simp only [hlbCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
      exact ⟨⟨hacc, hdacc⟩, hsa48⟩
    case hstk => simp only [Reg64s.get64, h48]; exact hstk48
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
    case hret =>
    intro s1 hres1
    simp only [hlbCR, amCR]
    refine wpS_open2 (fun b p1 hp => ?_)
    obtain ⟨hm1, hr1, hg1⟩ := hp
    obtain ⟨σ1, g1⟩ := p1
    simp only [Except.ok.injEq, Prod.mk.injEq] at hm1
    obtain ⟨hb, rfl⟩ := hm1
    refine wpS_mem_intro (fun m1 hmem1 => ?_)
    obtain ⟨w', Fh', hV', hhdr', hrdh'⟩ :=
      A.hdr x.S x.B x.σ g1 x.a.v hlv ⟨m1, _, Satisfies.mono (by simp only [ACellsR]; xent) hmem1⟩
    simp only [ACellsR]
    rw [hV', hea]
    xrun hk
    ·
      xend
      exact Or.inr ⟨giveUpAt_of GiveUp.reject h14' h15' rfl hkept, by xdrop hm⟩
    ·
      have hb0 : b = false := by
        cases b
        · rfl
        · have h0 := hr1.mpr rfl
          simp only [afterCall] at h0
          exact absurd ‹BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32› h0
      have hb' : A.hlb (A.C.store x.σ.core) x.a.v = false := hb.trans hb0
      have hcl : A.K.closedH (stOR A x.σ) x.a.v = some true := by
        have h1 := hhdr.2.2.1 hsat
        rw [hb'] at h1
        exact h1
      xcut .fv
      · refine ⟨by show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 + 40#64; rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          by show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          hsaved.2.2.2.1, h14', h15', rfl, hkept, h14, h15, hdi, zext32 hsi htl, zext32 hdx hvl,
          hhdr'.2.2.2.1, hcl, hlps, hlt, hlv, hlo,
          by rw [← hsp]; simp only [vcKNeed, calleeNeed]; lia, ⟨hacc, hdacc⟩, by rw [← hsp]; exact hsa⟩
      · obtain ⟨hbx, hbp, h12, -, -, -⟩ := hsaved
        rw [← hbx, ← hbp, ← h12, ← hcw]
        refine sat_ex_intro g1 hg1 ?_
        simp only [ACellsR]
        rw [hV', hea]
        xsep hm

omit [XHost] in
/-- The stack area at `value_check`'s return: the part below the frame, the return word's cell, the pad and the four pushed words. -/
theorem stack_fv (lo r : BitVec 64) (h : lo.toNat + 48 ≤ (r + 40#64).toNat) :
    memRegion lo ((r + 40#64).toNat - lo.toNat) =
      memRegion lo ((r - 8#64).toNat - lo.toNat) ∗ (memRegion (r - 8#64) 8 ∗ memRegion r 8 ∗ memRegion (r + 8#64) 8 ∗
        memRegion (r + 16#64) 8 ∗ memRegion (r + 24#64) 8 ∗ memRegion (r + 32#64) 8) := by
  have e0 : r + 40#64 - BitVec.ofNat 64 48 = r + 40#64 - 48#64 := rfl
  rw [stack_split lo (r + 40#64) 48 h, e0, region48, show r + 40#64 - 48#64 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r + 40#64 - 40#64 = r by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r + 40#64 - 32#64 = r + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r + 40#64 - 24#64 = r + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r + 40#64 - 16#64 = r + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r + 40#64 - 8#64 = r + 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

omit [XHost] in
theorem ne_of_beq_false {a b : BitVec 32} (h : (a == b) = false) : a ≠ b := by
  intro e; subst e; simp at h

set_option maxHeartbeats 4000000 in
theorem r_fv {k : Nat} (hk : XInfixAt code k) (hfv : AtDeclR A)
    (hFi : (namesFirstCR A).Meets 0 (Kraken.Labels.label! "names_first"))
    (hN : (namesConstsCR A).Meets 0 (Kraken.Labels.label! "names_consts"))
    (hA : (allLPCR A).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (cw : BitVec 64) (x : AArgsR A VcArgs)
    (hcwk : ∃ k : Bool, cw.toNat = 8 * k.toNat ∧ (k = true → A.K.allLPDefinedH (stOR A x.σ) x.a.cv.lps x.a.v = some true)) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts A cw x R ra t).Region ((vcK A).Outcome 0 x R ra t) .fv := by
  xenter hk
  obtain ⟨hsp, hal, h13, h14', h15', hdf, hkept, h14, h15, hbx, hbp, h12, hfvb, hcl, hlps, hlt, hlv, hlo, hneed,
    ⟨hacc, hdacc⟩, hsa⟩ := hpre
  refine wpS_open1r (fun g0 hg0 => ?_)
  simp only [vcKNeed, calleeNeed] at hneed
  have hts : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 40 := by
    rw [hsp] at hneed ⊢; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h8 : s.regs.rsp.toBitVec - 8 = s.regs.rsp.toBitVec - 8#64 := rfl
  have e8 : t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec - 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsa8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [← e8]; exact hsa.below (n := 48) (by lia)
  have hstk8 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) := hsa8.guard (by lia)
  have htl := A.live_lt hlt.1
  have hvl := A.live_lt hlv.1
  have hlo0 := A.lo_grows _ _ _ _ _ hg0 hlo
  obtain ⟨hrdF, -⟩ : StackAt 48 t.regs.rsp.toBitVec := hsa.guard (by lia)
  have hq8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hrdF.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.reject h14' h15' hdf hkept, by xdrop hm⟩
  all_goals
    have hnf : A.K.hasFvarH (stOR A x.σ) x.a.v = false := by
      cases h : A.K.hasFvarH (stOR A x.σ) x.a.v
      · rfl
      · exact absurd (hfvb.mp h) (by have := fv_zero ‹BitVec.setWidth 32 s.regs.rax.toBitVec &&& 256#32 = 0#32›; lia)
  all_goals
    have hval : ∀ {σ2 : DS A.C}, A.K.allLPDefinedH (stOR A x.σ) x.a.cv.lps x.a.v = some true → liftC A.C (resolveAtR A.C A.K (view x.σ) x.a.v) x.σ = .ok ((), σ2) →
        ∀ vt fl σ3 σ4, liftC A.C (A.C.inferVal (view σ2) 0 x.a.v x.a.cv.type) σ2 = .ok ((vt, fl), σ3) →
          liftC A.C (A.C.defeq (view σ3) 0 vt x.a.cv.type) σ3 = .ok (true, σ4) → valueMR A.C A.K x.a.cv x.a.v x.σ = .ok ((), σ4) :=
      fun h1 h2 _ _ _ _ h3 h4 => valueM_calls (σ1 := x.σ) hcl hnf (by unfold pureChk; rw [h1]) h2 h3 h4
  case ht =>
    obtain ⟨kn, hckn, hkn⟩ := hcwk
    have hz : (BitVec.setWidth 32 cw &&& 8#32 == 0#32) = false := ‹_›
    have hk1 : kn = true := by
      cases kn with
      | true => rfl
      | false => rw [(flag8 hckn).mpr rfl] at hz; exact absurd hz (by decide)
    xcut (.names (x.σ, g0))
    · exact ⟨hsp, hal, h13, h14', h15', hdf, hkept, h14, h15, hbp, h12, hlv, hlt, hlo0,
        by simp only [vcKNeed, calleeNeed]; lia, ⟨hacc, hdacc⟩, hsa, hg0, fun _ h2 => hval (hkn hk1) h2⟩
    · simp only [ACellsR] at hm ⊢
      xsep hm
  xcallHe hFi with (⟨x.S, x.B, x.d, x.σ, g0, x.lo, ⟨x.a.cv.lps, x.a.L, x.a.v⟩⟩ : AArgsR A LpsE) (frame := Ff)
  case hd => decide
  case hmem =>
    simp only [namesFirstCR, allLPCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [namesFirstCR, allLPCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h8]
    exact ⟨h14, h15, ⟨hbx, zext32 h12 hvl, hlps, hlv⟩, hlo0, by simp only [calleeNeed]; lia⟩
  case hacc =>
    simp only [namesFirstCR, allLPCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h8]
    exact ⟨⟨hacc, hdacc⟩, hsa8⟩
  case hstk => simp only [Reg64s.get64, h8]; exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro sf _
  simp only [namesFirstCR]
  refine wpS_open2 (fun r g0 hp => ?_)
  obtain ⟨hsay, hrf, hgf⟩ := hp
  replace hlo0 := A.lo_grows _ _ _ _ _ hgf hlo0
  replace hg0 := A.grows_trans hg0 hgf
  clear hgf
  xrun hk
  ·
    have hr1 := firstW_yes hrf ‹BitVec.setWidth 32 sf.regs.rax.toBitVec = 1#32›
    xcut (.names (x.σ, g0))
    · exact ⟨hsp, hal, h13, h14', h15', rfl, hkept, h14, h15, hbp, h12, hlv, hlt, hlo0,
        by simp only [vcKNeed, calleeNeed]; lia, ⟨hacc, hdacc⟩, hsa, hg0, fun _ h2 => hval (hsay _ hr1) h2⟩
    · simp only [ACellsR] at hm ⊢
      xsep hm
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.reject h14' h15' rfl hkept, by xdrop hm⟩
  xcallHe hN with (⟨x.S, x.B, x.d, x.σ, g0, x.lo, ⟨x.a.cv.lps, x.a.L, x.a.v⟩⟩ : AArgsR A LpsE) (frame := F0)
  case hd => decide
  case hmem =>
    simp only [namesConstsCR, allLPCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    simp only [namesConstsCR, allLPCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h8]
    exact ⟨h14, h15, ⟨hbx, zext32 h12 hvl, hlps, hlv⟩, hlo0, by simp only [calleeNeed]; lia⟩
  case hacc =>
    simp only [namesConstsCR, allLPCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h8]
    exact ⟨⟨hacc, hdacc⟩, hsa8⟩
  case hstk => simp only [Reg64s.get64, h8]; exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s0 _
  simp only [namesConstsCR]
  refine wpS_open2 (fun b0 p0 hp => ?_)
  obtain ⟨hnc, hr0, hgn⟩ := hp
  obtain ⟨σ0, gn⟩ := p0
  obtain ⟨c0, rfl⟩ := hnc.core
  have hlon := A.lo_grows _ _ _ _ _ hgn hlo0
  have hlvn := LiveER.grows A hgn hlv
  have hltn := LiveER.grows A hgn hlt
  simp only [fvxR] at hnc
  rw [hfv] at hnc
  xrun hk
  ·
    have hb0 : b0 = true := hr0.mp (ne_of_beq_false (a := BitVec.setWidth 32 s0.regs.rax.toBitVec) ‹_›)
    obtain ⟨hal0, hrs0⟩ := hnc.yes hb0
    xcut (.both ({ x.σ with core := c0 }, gn))
    · exact ⟨hsp, hal, h13, h14', h15', rfl, hkept, h14, h15, hbp, h12, hlvn, hltn, hlon,
        by simp only [vcKNeed, calleeNeed]; lia, ⟨hacc, hdacc⟩, hsa, A.grows_trans hg0 hgn, hval hal0 hrs0⟩
    · simp only [ACellsR] at hm ⊢
      xsep hm
  have hb0 : b0 = false := by
    have hz : BitVec.setWidth 32 s0.regs.rax.toBitVec = 0#32 := ‹_›
    cases b0 with
    | false => rfl
    | true => exact absurd hz (hr0.mpr rfl)
  obtain ⟨hnA, hnR⟩ := hnc.no hb0
  xcallHe hA with (⟨x.S, x.B, x.d, { x.σ with core := c0 }, gn, x.lo, ⟨x.a.cv.lps, x.a.L, x.a.v⟩⟩ : AArgsR A LpsE) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [allLPCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    simp only [allLPCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h8]
    exact ⟨h14, h15, ⟨hbx, zext32 h12 hvl, hlps, hlvn⟩, hlon, by simp only [calleeNeed]; lia⟩
  case hacc =>
    simp only [allLPCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h8]
    exact ⟨⟨hacc, hdacc⟩, hsa8⟩
  case hstk => simp only [Reg64s.get64, h8]; exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s1 _
  simp only [allLPCR, amCR]
  refine wpS_open2 (fun b1 p1 hp => ?_)
  obtain ⟨hm1, hr1, hg1⟩ := hp
  obtain ⟨σ1, g1⟩ := p1
  obtain ⟨hal1, hσ1⟩ := pureChk_ok hm1
  subst hσ1
  have hlo1 := A.lo_grows _ _ _ _ _ hg1 hlon
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.reject h14' h15' rfl hkept, by xdrop hm⟩
  have hb1 : b1 = true := hr1.mp (ne_of_beq_false (a := BitVec.setWidth 32 s1.regs.rax.toBitVec) ‹_›)
  subst hb1
  xrun hk
  xcut (.names ({ x.σ with core := c0 }, g1))
  · exact ⟨hsp, hal, h13, h14', h15', rfl, hkept, h14, h15, hbp, h12, LiveER.grows A hg1 hlvn, LiveER.grows A hg1 hltn, hlo1,
      by simp only [vcKNeed, calleeNeed]; lia, ⟨hacc, hdacc⟩, hsa, A.grows_trans hg0 (A.grows_trans hgn hg1), fun _ h2 => hval (hnA.symm.trans hal1) (by first | exact h2 | (rw [← hnR]; exact h2))⟩
  · simp only [callEntry, Reg64s.get64, Reg64s.set64, h8, memRegion_zero, ACellsR] at hm ⊢
    xsep hm

set_option maxHeartbeats 4000000 in
/-- **The region of `value_check__names`**: the constants of the value. -/
theorem r_names {k : Nat} (hk : XInfixAt code k) (hfv : AtDeclR A)
    (hR : (resolveCR A).Meets 0 (Kraken.Labels.label! "cv_resolve"))
    (cw : BitVec 64) (x : AArgsR A VcArgs) (R : SepProp) (ra : Int64) (t : MachineData) (p1 : DS A.C × A.G) :
    (cuts A cw x R ra t).Region ((vcK A).Outcome 0 x R ra t) (.names p1) := by
  xenter hk
  obtain ⟨hsp, hal, h13, h14', h15', hdf, hkept, h14, h15, hbp, h12, hlv1, hlt1, hlo1, hneed, ⟨hacc, hdacc⟩, hsa, hg01, hval⟩ := hpre
  simp only [vcKNeed, calleeNeed] at hneed
  have hts : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 40 := by
    rw [hsp] at hneed ⊢; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h8 : s.regs.rsp.toBitVec - 8 = s.regs.rsp.toBitVec - 8#64 := rfl
  have e8 : t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec - 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsa8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [← e8]; exact hsa.below (n := 48) (by lia)
  have hstk8 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) := hsa8.guard (by lia)
  have hvl := A.live_lt hlv1.1
  xrun hk
  xcallHe hR with (⟨x.S, x.B, x.d, p1.1, p1.2, x.lo, x.a.v⟩ : AArgsR A Handle) (frame := F2)
  case hd => decide
  case hmem =>
    simp only [resolveCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [resolveCR, amCR, regsH, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h8]
    exact ⟨h14, h15, ⟨zext32 h12 hvl, hlv1⟩, hlo1, by simp only [calleeNeed]; lia⟩
  case hacc =>
    simp only [resolveCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h8]
    exact ⟨⟨hacc, hdacc⟩, hsa8⟩
  case hstk => simp only [Reg64s.get64, h8]; exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s2 _
  simp only [resolveCR, amCR]
  refine wpS_open2 (fun u p2 hp => ?_)
  obtain ⟨hm2, -, hg2⟩ := hp
  have hlo2 := A.lo_grows _ _ _ _ _ hg2 hlo1
  have hlv2 := LiveER.grows A hg2 hlv1
  have hlt2 := LiveER.grows A hg2 hlt1
  simp only [fvxR] at hm2
  rw [hfv] at hm2
  have hg02 := A.grows_trans hg01 hg2
  xrun hk
  xcut (.both p2)
  · exact ⟨hsp, hal, h13, h14', h15', rfl, hkept, h14, h15, hbp, h12, hlv2, hlt2, hlo2,
      by simp only [vcKNeed, calleeNeed]; lia, ⟨hacc, hdacc⟩, hsa, hg02, hval _ hm2⟩
  · simp only [callEntry, Reg64s.get64, Reg64s.set64, h8, memRegion_zero] at hm ⊢
    xsep hm

set_option maxHeartbeats 4000000 in
/-- **The region of `value_check__both`**: is the value a lambda; a lambda goes to `infer_body` with the declared type. -/
theorem r_both {k : Nat} (hk : XInfixAt code k) (hfv : AtDeclR A)
    (hW : (inferWCR A).Meets 0 (Kraken.Labels.label! "infer_body"))
    (cw : BitVec 64) (x : AArgsR A VcArgs) (R : SepProp) (ra : Int64) (t : MachineData) (p2 : DS A.C × A.G) :
    (cuts A cw x R ra t).Region ((vcK A).Outcome 0 x R ra t) (.both p2) := by
  xenter hk
  obtain ⟨hsp, hal, h13, h14', h15', hdf, hkept, h14, h15, hbp, h12, hlv2, hlt2, hlo2, hneed, ⟨hacc, hdacc⟩, hsa, hg02, hval0⟩ := hpre
  simp only [vcKNeed, calleeNeed] at hneed
  have hts : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 40 := by
    rw [hsp] at hneed ⊢; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h8 : s.regs.rsp.toBitVec - 8 = s.regs.rsp.toBitVec - 8#64 := rfl
  have e8 : t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec - 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsa8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [← e8]; exact hsa.below (n := 48) (by lia)
  have hstk8 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) := hsa8.guard (by lia)
  have htl := A.live_lt hlt2.1
  have hvl := A.live_lt hlv2.1
  refine wpS_mem_intro (fun m2 hmem2 => ?_)
  obtain ⟨w, Fh, hV, hhdr, hrdh⟩ :=
    A.hdr x.S x.B p2.1 p2.2 x.a.v hlv2 ⟨m2, _, Satisfies.mono (by simp only [ACellsR]; xent) hmem2⟩
  have hea : x.B + BitVec.ofNat 64 (4 * x.a.v) = s.regs.r15.toBitVec + s.regs.r12.toBitVec * 4#64 := by
    rw [X86WP.Heap.WordList.ix4_addr0, h12, h15]
  have hrd0 : RdOK (s.regs.r15.toBitVec + s.regs.r12.toBitVec * 4#64) 4 := hea ▸ hrdh hacc
  simp only [ACellsR]
  rw [hV, hea]
  xrun hk
  ·
    have hnl : isLamH (stOR A p2.1) x.a.v = false := by
      cases hc : isLamH (stOR A p2.1) x.a.v with
      | false => rfl
      | true => exact absurd (tag8 (hhdr.2.2.2.2.mp hc)) (by simpa using ‹(BitVec.setWidth 8 w == 6#8) = false›)
    xcut (.inf p2)
    · exact ⟨hsp, hal, h13, h14', h15', hdf, hkept, h14, h15, hbp, zext32 h12 hvl, rfl, rfl, hlv2, hlt2, hlo2,
        by simp only [vcKNeed, calleeNeed]; lia, ⟨hacc, hdacc⟩, hsa, hg02,
        fun vt σ3 σ4 h3 h4 => hval0 vt _ σ3 σ4 (inferVal_other hnl h3) h4⟩
    · simp only [ACellsR] at hm ⊢
      rw [hV, hea]
      xsep hm
  ·
    have hl : isLamH (stOR A p2.1) x.a.v = true := by
      exact hhdr.2.2.2.2.mpr (tag8' ‹BitVec.setWidth 8 w = 6#8›)
    xcallHe hW with (⟨x.S, x.B, x.d, p2.1, p2.2, x.lo, (x.a.v, x.a.cv.type)⟩ : AArgsR A (Handle × Handle)) (frame := F3)
    case hd => decide
    case hmem =>
      simp only [inferWCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, ACellsR]
      rw [memRegion_zero, hV, hea]; xnormt; xent
    case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      simp only [inferWCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h8]
      exact ⟨h14, h15, ⟨zext32 h12 hvl, shl32 hbp htl, by decide, hl, hlv2, hlt2⟩, hlo2, by simp only [calleeNeed]; lia⟩
    case hacc =>
      simp only [inferWCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h8]
      exact ⟨⟨hacc, hdacc⟩, hsa8⟩
    case hstk => simp only [Reg64s.get64, h8]; exact hstk8
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
    case hret =>
    intro s3 _
    simp only [inferWCR, amCR]
    refine wpS_open2 (fun q p3 hp => ?_)
    obtain ⟨hm3, ⟨hrax3, hlvt3⟩, hg3⟩ := hp
    obtain ⟨vt, fl⟩ := q
    have hvt := A.live_lt hlvt3.1
    simp only [fvxR] at hm3
    rw [hfv] at hm3
    simp only [afterCall] at hrax3
    xrun hk
    xcut (.cmp p3 vt)
    · refine ⟨hsp, hal, h13, h14', h15', rfl, hkept, h14, h15, hbp, ?_, hlvt3, LiveER.grows A hg3 hlt2,
        A.lo_grows _ _ _ _ _ hg3 hlo2, by simp only [vcKNeed, calleeNeed]; lia, ⟨hacc, hdacc⟩, hsa,
        A.grows_trans hg02 hg3, fun σ4 h4 => hval0 vt fl _ σ4 (inferVal_lam hl hm3) h4⟩
      exact (congrArg (· % 2 ^ 32) hrax3).trans ((Nat.add_mul_mod_self_right ..).trans (Nat.mod_eq_of_lt hvt))
    · simp only [ACellsR] at hm ⊢
      xsep hm

set_option maxHeartbeats 4000000 in
/-- **The region of `value_check__inf`**: the inference of a value that is no lambda. -/
theorem r_inf {k : Nat} (hk : XInfixAt code k) (hfv : AtDeclR A)
    (hI : (inferCR A).Meets 0 (Kraken.Labels.label! "infer"))
    (cw : BitVec 64) (x : AArgsR A VcArgs) (R : SepProp) (ra : Int64) (t : MachineData) (p2 : DS A.C × A.G) :
    (cuts A cw x R ra t).Region ((vcK A).Outcome 0 x R ra t) (.inf p2) := by
  xenter hk
  obtain ⟨hsp, hal, h13, h14', h15', hdf, hkept, h14, h15, hbp, hdi, hsi, hdx, hlv2, hlt2, hlo2, hneed, ⟨hacc, hdacc⟩, hsa,
    hg02, hval0⟩ := hpre
  simp only [vcKNeed, calleeNeed] at hneed
  have hts : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 40 := by
    rw [hsp] at hneed ⊢; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h8 : s.regs.rsp.toBitVec - 8 = s.regs.rsp.toBitVec - 8#64 := rfl
  have e8 : t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec - 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsa8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [← e8]; exact hsa.below (n := 48) (by lia)
  have hstk8 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) := hsa8.guard (by lia)
  xrun hk
  xcallHe hI with (⟨x.S, x.B, x.d, p2.1, p2.2, x.lo, x.a.v⟩ : AArgsR A Handle) (frame := F3)
  case hd => decide
  case hmem =>
    simp only [inferCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero]; xnormt; xent
  case hal => ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [inferCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h8]
    exact ⟨h14, h15, ⟨hdi, hsi, hdx, hlv2⟩, hlo2, by lia⟩
  case hacc =>
    simp only [inferCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h8]
    exact ⟨⟨hacc, hdacc⟩, hsa8⟩
  case hstk => simp only [Reg64s.get64, h8]; exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s3 _
  simp only [inferCR, amCR]
  refine wpS_open2 (fun vt p3 hp => ?_)
  obtain ⟨hm3, ⟨hrax3, hlvt3⟩, hg3⟩ := hp
  have hvt := A.live_lt hlvt3.1
  simp only [fvxR] at hm3
  rw [hfv] at hm3
  xrun hk
  xcut (.cmp p3 vt)
  · refine ⟨hsp, hal, h13, h14', h15', rfl, hkept, h14, h15, hbp, ?_, hlvt3, LiveER.grows A hg3 hlt2,
      A.lo_grows _ _ _ _ _ hg3 hlo2, by simp only [vcKNeed, calleeNeed]; lia, ⟨hacc, hdacc⟩, hsa,
      A.grows_trans hg02 hg3, fun σ4 h4 => hval0 vt _ σ4 hm3 h4⟩
    exact (congrArg (· % 2 ^ 32) hrax3).trans (Nat.mod_eq_of_lt hvt)
  · simp only [callEntry, Reg64s.get64, Reg64s.set64, h8, memRegion_zero] at hm ⊢
    xsep hm

set_option maxHeartbeats 4000000 in
/-- **The region of `value_check__cmp`**: the comparison with the declared type, the epilogue. -/
theorem r_cmp {k : Nat} (hk : XInfixAt code k) (hfv : AtDeclR A)
    (hD : (defeqCR A).Meets 0 (Kraken.Labels.label! "defeq"))
    (cw : BitVec 64) (x : AArgsR A VcArgs) (R : SepProp) (ra : Int64) (t : MachineData) (p3 : DS A.C × A.G) (vt : Handle) :
    (cuts A cw x R ra t).Region ((vcK A).Outcome 0 x R ra t) (.cmp p3 vt) := by
  xenter hk
  obtain ⟨hsp, hal, h13, h14', h15', hdf, hkept, h14, h15, hbp, hrax3, hlvt3, hlt3, hlo3, hneed, ⟨hacc, hdacc⟩, hsa, hg03,
    hval0⟩ := hpre
  simp only [vcKNeed, calleeNeed] at hneed
  have hts : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 40 := by
    rw [hsp] at hneed ⊢; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h8 : s.regs.rsp.toBitVec - 8 = s.regs.rsp.toBitVec - 8#64 := rfl
  have e8 : t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec - 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsa8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [← e8]; exact hsa.below (n := 48) (by lia)
  have hstk8 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) := hsa8.guard (by lia)
  have htl := A.live_lt hlt3.1
  have hvt := A.live_lt hlvt3.1
  have hedi : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = vt := by
    simp only [BitVec.toNat_setWidth]; rw [hrax3]; exact Nat.mod_eq_of_lt (Nat.lt_trans hvt (by decide))
  xrun hk
  xcallHe hD with (⟨x.S, x.B, x.d, p3.1, p3.2, x.lo, (vt, x.a.cv.type)⟩ : AArgsR A (Handle × Handle))
    (frame := F4)
  case hd => decide
  case hmem =>
    simp only [defeqCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [defeqCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h8]
    exact ⟨h14, h15, ⟨hedi, zext32 hbp htl, by decide, hlvt3, hlt3⟩, hlo3, by lia⟩
  case hacc =>
    simp only [defeqCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h8]
    exact ⟨⟨hacc, hdacc⟩, hsa8⟩
  case hstk => simp only [Reg64s.get64, h8]; exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s4 _
  simp only [defeqCR, amCR]
  refine wpS_open2 (fun b4 p4 hp => ?_)
  obtain ⟨hm4, hr4, hg4⟩ := hp
  obtain ⟨hrdF, -⟩ : StackAt 48 t.regs.rsp.toBitVec := hsa.guard (by lia)
  have hq16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := hrdF.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hq24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := hrdF.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hq32 : RdOK (s.regs.rsp.toBitVec + 32#64) 8 := hrdF.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hq40 : RdOK (s.regs.rsp.toBitVec + 40#64) 8 := hrdF.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.reject h14' h15' rfl hkept, by xdrop hm⟩
  xend
  have hb4 : b4 = true := hr4.mp (ne_of_beq_false (a := BitVec.setWidth 32 s4.regs.rax.toBitVec) ‹_›)
  subst hb4
  simp only [fvxR] at hm4
  rw [hfv] at hm4
  have hval : valueMR A.C A.K x.a.cv x.a.v x.σ = .ok ((), p4.1) := hval0 _ hm4
  refine amC_retR A (x := x)
    (sig := { regs := (fun x t => t.regs.rdi.toBitVec = x.a.L ∧
        t.regs.rsi.toBitVec.toNat = x.a.cv.type ∧ t.regs.rdx.toBitVec.toNat = x.a.v ∧
        (∃ k : Bool, t.regs.rcx.toBitVec.toNat = 8 * k.toNat ∧ (k = true → A.K.allLPDefinedH (stOR A x.σ) x.a.cv.lps x.a.v = some true)) ∧
        A.LpsL x.S x.B x.d x.a.L x.a.cv.lps ∧ LiveER A x.σ x.a.cv.type ∧ LiveER A x.σ x.a.v)
              res := resU, need := vcKNeed })
    (m := fun x => valueMR A.C A.K x.a.cv x.a.v x.σ) (v := ()) (σ' := p4.1) (g' := p4.2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · rfl
  · exact ⟨rfl, rfl, rfl, h13, h14', h15'⟩
  · exact hkept
  · exact hval
  · trivial
  · exact A.grows_trans hg03 hg4
  have hn48 : x.lo.toNat + 48 ≤ (s.regs.rsp.toBitVec + 40#64).toNat := by rw [← hsp]; lia
  rw [hsp, stack_fv x.lo s.regs.rsp.toBitVec hn48]
  have h1 := Satisfies.mono (sepConj_mono_left (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)))))
    (show m ⊨ (((s.regs.rsp.toBitVec + 8#64) ↦₆₄ cw) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec)) ∗ (memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ (ACellsR A x.S x.B x.d p4.1 p4.2 ∗ memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat)) ∗ R) from by xsep hm)
  simp only [ACellsR] at h1 ⊢
  xsep h1

/-- **`value_check` meets `vcK A`** (M4a's `valueM cv v`) on every host that holds its code, at every placement, at
the declaration level (`AtDecl A`): RELATIVE to the contracts of `all_lparams_defined`, `cv_resolve`, `infer`, `defeq`,
`has_loose_bvar_in`. -/
theorem valueCheck_meets_code {k : Nat} (hk : XInfixAt code k) (hfv : AtDeclR A)
    (hFi : (namesFirstCR A).Meets 0 (Kraken.Labels.label! "names_first"))
    (hN : (namesConstsCR A).Meets 0 (Kraken.Labels.label! "names_consts"))
    (hA : (allLPCR A).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hR : (resolveCR A).Meets 0 (Kraken.Labels.label! "cv_resolve"))
    (hI : (inferCR A).Meets 0 (Kraken.Labels.label! "infer"))
    (hW : (inferWCR A).Meets 0 (Kraken.Labels.label! "infer_body"))
    (hD : (defeqCR A).Meets 0 (Kraken.Labels.label! "defeq"))
    (hH : (hlbCR A).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in")) :
    (vcK A).Meets 0 (Kraken.Labels.label! "value_check") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts A t.regs.rcx.toBitVec x R ra t).runs_label
    (fun
      | .entry => r_entry A hk hH _ x R ra t
      | .fv => r_fv A hk hfv hFi hN hA _ x hargs.2.2.1.2.2.2.1 R ra t
      | .names p => r_names A hk hfv hR _ x R ra t p
      | .both p => r_both A hk hfv hW _ x R ra t p
      | .inf p => r_inf A hk hfv hI _ x R ra t p
      | .cmp p vt => r_cmp A hk hfv hD _ x R ra t p vt) .entry rfl
    ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem value_check_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.Arms.Code.declArms k) (hfv : AtDeclR A)
    (hFi : (namesFirstCR A).Meets 0 (Kraken.Labels.label! "names_first"))
    (hN : (namesConstsCR A).Meets 0 (Kraken.Labels.label! "names_consts"))
    (hA : (allLPCR A).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hR : (resolveCR A).Meets 0 (Kraken.Labels.label! "cv_resolve"))
    (hI : (inferCR A).Meets 0 (Kraken.Labels.label! "infer"))
    (hW : (inferWCR A).Meets 0 (Kraken.Labels.label! "infer_body"))
    (hD : (defeqCR A).Meets 0 (Kraken.Labels.label! "defeq"))
    (hH : (hlbCR A).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in")) :
    (vcK A).Meets 0 (Kraken.Labels.label! "value_check") :=
  let ⟨_, hk'⟩ := Code.fnValue_infix hk
  valueCheck_meets_code A hk' hfv hFi hN hA hR hI hW hD hH

end ConLecheX86.F2.Prove.F9.Arms.ValueCheck
