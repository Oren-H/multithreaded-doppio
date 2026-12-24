import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.QuickDefeq
import ConLecheX86.Prove.Store.HotLemmas
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Offset
open_if_ns ConLecheX86.Prove

open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

/-! ## The code of `defeq_offset` (the text's blocks, in order) -/
/-- `defeq_offset:` (8 instructions): the stack guard, then the first side's test for a plain node. -/
def ob0 : Program := ⸨prog|
defeq_offset:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movzbl 0(%r15,%rdi,4), %eax
  cmpl $5, %eax
  jne defeq_offset__fa
  movl 4(%r15,%rdi,4), %eax
  cmpl 8476(%r14), %eax
  je defeq_offset__full⸩

/-- `defeq_offset__fb:` (6 instructions): the second side's test, an application. -/
def obfb : Program := ⸨prog|
defeq_offset__fb:
  movzbl 0(%r15,%rsi,4), %eax
  cmpl $5, %eax
  jne defeq_offset__fb2
  movl 4(%r15,%rsi,4), %eax
  cmpl 8476(%r14), %eax
  je defeq_offset__full⸩

/-- `defeq_offset__fnone:` (2 instructions): two plain sides, the answer `none`. -/
def obfnone : Program := ⸨prog|
defeq_offset__fnone:
  movl $2, %eax
  retq⸩

/-- `defeq_offset__fa:` (5 instructions): the first side, not an application. -/
def obfa : Program := ⸨prog|
defeq_offset__fa:
  cmpl $9, %eax
  je defeq_offset__full
  cmpl 8472(%r14), %edi
  jne defeq_offset__fb
  jmp defeq_offset__full⸩

/-- `defeq_offset__fb2:` (4 instructions): the second side, not an application. -/
def obfb2 : Program := ⸨prog|
defeq_offset__fb2:
  cmpl $9, %eax
  je defeq_offset__full
  cmpl 8472(%r14), %esi
  jne defeq_offset__fnone⸩

/-- `defeq_offset__full:` (15 instructions). -/
def obfull : Program := ⸨prog|
defeq_offset__full:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %r12
  movq %rsi, %rbx
  movq %rdx, %rbp
  cmpl 8472(%r14), %edi
  je defeq_offset__za
  movzbl 0(%r15,%rdi,4), %eax
  cmpl $9, %eax
  jne defeq_offset__lits
  testl $2048, 0(%r15,%rdi,4)
  jne defeq_offset__lits
  cmpq $0, 8(%r15,%rdi,4)
  jne defeq_offset__lits⸩

/-- `defeq_offset__za:` (9 instructions). -/
def ob1 : Program := ⸨prog|
defeq_offset__za:
  cmpl 8472(%r14), %esi
  je defeq_offset__true
  movzbl 0(%r15,%rsi,4), %eax
  cmpl $9, %eax
  jne defeq_offset__lits
  testl $2048, 0(%r15,%rsi,4)
  jne defeq_offset__lits
  cmpq $0, 8(%r15,%rsi,4)
  je defeq_offset__true⸩

/-- `defeq_offset__lits:` (6 instructions). -/
def ob2 : Program := ⸨prog|
defeq_offset__lits:
  movzbl 0(%r15,%r12,4), %eax
  movzbl 0(%r15,%rbx,4), %ecx
  cmpl $9, %eax
  je defeq_offset__lit_a
  cmpl $10, %eax
  jne defeq_offset__pred_a⸩

/-- `defeq_offset__lit_a:` (4 instructions). -/
def ob3 : Program := ⸨prog|
defeq_offset__lit_a:
  cmpl $9, %ecx
  je defeq_offset__none
  cmpl $10, %ecx
  je defeq_offset__none⸩

/-- `defeq_offset__pred_a:` (10 instructions). -/
def ob4 : Program := ⸨prog|
defeq_offset__pred_a:
  movq %r12, %rdi
  cmpl $9, %eax
  je defeq_offset__pred_a_lit
  cmpl $5, %eax
  jne defeq_offset__pred_a_none
  movl 4(%r15,%rdi,4), %eax
  cmpl 8476(%r14), %eax
  jne defeq_offset__pred_a_none
  movl 8(%r15,%rdi,4), %r12d
  jmp defeq_offset__pred_b⸩

/-- `defeq_offset__pred_a_lit:` (4 instructions). -/
def ob5 : Program := ⸨prog|
defeq_offset__pred_a_lit:
  testl $2048, 0(%r15,%rdi,4)
  jne defeq_offset__pred_a_call
  cmpq $0, 8(%r15,%rdi,4)
  je defeq_offset__pred_a_none⸩

/-- `defeq_offset__pred_a_call:` (3 instructions). -/
def ob6 : Program := ⸨prog|
defeq_offset__pred_a_call:
  callq nat_pred
  movq %rax, %r12
  jmp defeq_offset__pred_b⸩

/-- `defeq_offset__pred_a_none:` (1 instructions). -/
def ob7 : Program := ⸨prog|
defeq_offset__pred_a_none:
  xorl %r12d, %r12d⸩

/-- `defeq_offset__pred_b:` (11 instructions). -/
def ob8 : Program := ⸨prog|
defeq_offset__pred_b:
  movq %rbx, %rdi
  movzbl 0(%r15,%rdi,4), %eax
  cmpl $9, %eax
  je defeq_offset__pred_b_lit
  cmpl $5, %eax
  jne defeq_offset__none
  movl 4(%r15,%rdi,4), %eax
  cmpl 8476(%r14), %eax
  jne defeq_offset__none
  movl 8(%r15,%rdi,4), %esi
  jmp defeq_offset__both⸩

/-- `defeq_offset__pred_b_lit:` (4 instructions). -/
def ob9 : Program := ⸨prog|
defeq_offset__pred_b_lit:
  testl $2048, 0(%r15,%rdi,4)
  jne defeq_offset__pred_b_call
  cmpq $0, 8(%r15,%rdi,4)
  je defeq_offset__none⸩

/-- `defeq_offset__pred_b_call:` (2 instructions). -/
def ob10 : Program := ⸨prog|
defeq_offset__pred_b_call:
  callq nat_pred
  movq %rax, %rsi⸩

/-- `defeq_offset__both:` (6 instructions). -/
def ob11 : Program := ⸨prog|
defeq_offset__both:
  testq %r12, %r12
  je defeq_offset__none
  movq %r12, %rdi
  movq %rbp, %rdx
  callq defeq
  jmp defeq_offset__out⸩

/-- `defeq_offset__true:` (2 instructions). -/
def ob12 : Program := ⸨prog|
defeq_offset__true:
  movl $1, %eax
  jmp defeq_offset__out⸩

/-- `defeq_offset__none:` (1 instructions). -/
def ob13 : Program := ⸨prog|
defeq_offset__none:
  movl $2, %eax⸩

/-- `defeq_offset__out:` (4 instructions). -/
def ob14 : Program := ⸨prog|
defeq_offset__out:
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def ocode : Program :=
  ob0 ++ obfb ++ obfnone ++ obfa ++ obfb2 ++ obfull ++ ob1 ++ ob2 ++ ob3 ++ ob4 ++ ob5 ++ ob6 ++ ob7 ++ ob8 ++ ob9 ++ ob10 ++ ob11 ++ ob12 ++ ob13 ++ ob14

/-! ## The code of `defeq_list` -/

def lb0 : Program := ⸨prog|
defeq_list:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    testq %rdx, %rdx
    je defeq_list__empty
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq %rdi, %rbx
    movq %rsi, %rbp
    movq %rdx, %r12
    movq %rcx, %r13⸩

def lb1 : Program := ⸨prog|
defeq_list__loop:
    movl (%rbx), %edi
    movl (%rbp), %esi
    cmpl %esi, %edi
    jne defeq_list__call
    subq $1, 64(%r14)
    jb cl_exhausted⸩

def lb2 : Program := ⸨prog|
defeq_list__next:
    addq $4, %rbx
    addq $4, %rbp
    subq $1, %r12
    jne defeq_list__loop
    movl $1, %eax⸩

def lb3 : Program := ⸨prog|
defeq_list__out:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq⸩

def lb4 : Program := ⸨prog|
defeq_list__call:
    movq %r13, %rdx
    callq defeq
    testl %eax, %eax
    jne defeq_list__next
    xorl %eax, %eax
    jmp defeq_list__out⸩

def lb5 : Program := ⸨prog|
defeq_list__empty:
    movl $1, %eax
    retq⸩

def lcode : Program := lb0 ++ lb1 ++ lb2 ++ lb3 ++ lb4 ++ lb5

section Model

open ConLecheX86.Link

/-- `isNatZeroH` on a node (a pure read). -/
def nzV (fe : EnvV) (st : Store) : NodeE → Bool
  | .natLit 0 => true
  | .const c us => (st.viewLs? us == some []) && wkIs fe c .natZeroName
  | _ => false

/-- `isLitH` on a node. -/
def litV : NodeE → Bool
  | .natLit _ | .strLit _ => true
  | _ => false

/-- The body of `isNatZeroH` after its read (a copy: `nz_eq` by `rfl`). -/
def nzM (fe : EnvV) : NodeE → RM Bool
  | .natLit 0 => pure true
  | .const c us => do if ← levelsNilQH us then pure (wkIs fe c .natZeroName) else pure false
  | _ => pure false

/-- The body of `natPredH?` after its read (a copy: `np_eq` by `rfl`). -/
noncomputable def npM (fe : EnvV) : NodeE → RM (Option H)
  | .natLit (n + 1) => do
    let r ← mkNatLitHMkF2 n
    pure (some r)
  | .app f x => do
    match ← viewE f with
    | .const c us =>
      if ← levelsNilQH us then
        if wkIs fe c .natSuccName then pure (some x) else pure none
      else pure none
    | _ => pure none
  | _ => pure none

/-- The body of `natPredH?` on an application after the read of its function (a copy). -/
def npApp (fe : EnvV) (x : H) : NodeE → RM (Option H)
  | .const c us => do
      if ← levelsNilQH us then
        if wkIs fe c .natSuccName then pure (some x) else pure none
      else pure none
  | _ => pure none

/-- The body of `isLitH` after its read (a copy). -/
def litM : NodeE → RM Bool
  | .natLit _ | .strLit _ => pure true
  | _ => pure false

theorem nz_eq (fe : EnvV) (a : H) : isNatZeroH fe a = (viewE a >>= nzM fe) := rfl
theorem np_eq (fe : EnvV) (a : H) : natPredH?MkF2 fe a = (viewE a >>= npM fe) := rfl
theorem np_app_eq (fe : EnvV) (f x : H) : npM fe (.app f x) = (viewE f >>= npApp fe x) := rfl
theorem lit_eq (a : H) : isLitH a = (viewE a >>= litM) := rfl
theorem lvq (us : H) (σ : RState) : levelsNilQH us σ = .ok (σ.store.viewLs? us == some [], σ) := rfl

theorem viewE_run {a : H} {v : NodeE} {σ : RState} (hv : σ.store.viewE? a = some v) :
    viewE a σ = .ok (v, σ) := ConLecheX86.Link.viewE_ok.mpr ⟨hv, rfl⟩

theorem bind_run {α β : Type} {m : RM α} {f : α → RM β} {σ σ₁ : RState} {v : α} (h : m σ = .ok (v, σ₁)) :
    (m >>= f) σ = f v σ₁ := ConLecheX86.Prove.F7.RM.bind_ok h

variable (k : KnotH) (fe : EnvV) (d : Nat)

/-- The model after both `natPred?` (`defeqOffsetH`'s `match`). -/
def offT4 (pa pb : Option H) : RM (Option Bool) :=
  match pa, pb with
  | some x, some y => do
    let ok ← k.defeq d x y
    pure (some ok)
  | _, _ => pure none

/-- The model after `natPred? a` (the text's `defeq_offset__pred_b`). -/
noncomputable def offT3 (pa : Option H) (b : H) : RM (Option Bool) := do
  let pb ← natPredH?MkF2 fe b
  offT4 k d pa pb

/-- The model after the literal test (the text's `defeq_offset__pred_a`). -/
noncomputable def offT2 (a b : H) : RM (Option Bool) := do
  let pa ← natPredH?MkF2 fe a
  offT3 k fe d pa b

/-- The model after the zero test (the text's `defeq_offset__lits`). -/
noncomputable def offT1 (a b : H) : RM (Option Bool) := do
  if (← isLitH a) && (← isLitH b) then pure none else offT2 k fe d a b

theorem off_eq (a b : H) : defeqOffsetHF2 k fe d a b =
    (do if (← isNatZeroH fe a) && (← isNatZeroH fe b) then pure (some true) else offT1 k fe d a b) := rfl

variable {k fe d}

theorem nz_run {a : H} {v : NodeE} {σ : RState} (hv : σ.store.viewE? a = some v) :
    isNatZeroH fe a σ = .ok (nzV fe σ.store v, σ) := by
  rw [nz_eq, bind_run (viewE_run hv)]
  rcases v with _ | _ | _ | ⟨c, us⟩ | _ | _ | _ | _ | m | _ | _
  all_goals (try rcases m with _ | m)
  all_goals (try rfl)
  simp only [nzM, bind_run (lvq us σ), nzV]
  cases (σ.store.viewLs? us == some []) <;> rfl

theorem lit_run {a : H} {v : NodeE} {σ : RState} (hv : σ.store.viewE? a = some v) :
    isLitH a σ = .ok (litV v, σ) := by
  rw [lit_eq, bind_run (viewE_run hv)]
  rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

theorem off_true {a b : H} {va vb : NodeE} {σ : RState} (ha : σ.store.viewE? a = some va)
    (hb : σ.store.viewE? b = some vb) (h1 : nzV fe σ.store va = true) (h2 : nzV fe σ.store vb = true) :
    defeqOffsetHF2 k fe d a b σ = .ok (some true, σ) := by
  rw [off_eq]
  simp only [bind_run (nz_run ha), bind_run (nz_run hb), h1, h2]
  rfl

theorem off_lits {a b : H} {va vb : NodeE} {σ : RState} (ha : σ.store.viewE? a = some va)
    (hb : σ.store.viewE? b = some vb) (h : (nzV fe σ.store va && nzV fe σ.store vb) = false) :
    defeqOffsetHF2 k fe d a b σ = offT1 k fe d a b σ := by
  rw [off_eq]
  simp only [bind_run (nz_run ha), bind_run (nz_run hb), h]
  rfl

theorem offT1_none {a b : H} {va vb : NodeE} {σ : RState} (ha : σ.store.viewE? a = some va)
    (hb : σ.store.viewE? b = some vb) (h1 : litV va = true) (h2 : litV vb = true) :
    offT1 k fe d a b σ = .ok (none, σ) := by
  simp only [offT1, bind_run (lit_run ha), bind_run (lit_run hb), h1, h2]
  rfl

theorem offT1_pred {a b : H} {va vb : NodeE} {σ : RState} (ha : σ.store.viewE? a = some va)
    (hb : σ.store.viewE? b = some vb) (h : (litV va && litV vb) = false) :
    offT1 k fe d a b σ = offT2 k fe d a b σ := by
  simp only [offT1, bind_run (lit_run ha), bind_run (lit_run hb), h]
  rfl

theorem offT2_run {a b : H} {pa : Option H} {σ σ₁ : RState} (h : natPredH?MkF2 fe a σ = .ok (pa, σ₁)) :
    offT2 k fe d a b σ = offT3 k fe d pa b σ₁ := by
  simp only [offT2, bind_run h]

theorem offT3_run {b : H} {pa pb : Option H} {σ σ₁ : RState} (h : natPredH?MkF2 fe b σ = .ok (pb, σ₁)) :
    offT3 k fe d pa b σ = offT4 k d pa pb σ₁ := by
  simp only [offT3, bind_run h]

theorem offT4_nl {pb : Option H} {σ : RState} : offT4 k d none pb σ = .ok (none, σ) := by
  cases pb <;> rfl

theorem offT4_nr {pa : Option H} {σ : RState} : offT4 k d pa none σ = .ok (none, σ) := by
  cases pa <;> rfl

theorem offT4_some {x y : H} {v : Bool} {σ σ' : RState} (h : k.defeq d x y σ = .ok (v, σ')) :
    offT4 k d (some x) (some y) σ = .ok (some v, σ') := by
  simp only [offT4, bind_run h]
  rfl

/-! ### `natPred?` on the nodes the text does not hand to `nat_pred` -/

theorem np_succ {a f x : H} {σ : RState} (hv : σ.store.viewE? a = some (.app f x))
    (hf : PinnedConst σ.store fe .natSuccName f) : natPredH?MkF2 fe a σ = .ok (some x, σ) := by
  obtain ⟨n0, hfv, hn0⟩ := hf
  rw [np_eq, bind_run (viewE_run hv), np_app_eq, bind_run (viewE_run hfv)]
  have e1 : (σ.store.viewLs? n0 == some []) = true := by rw [hn0]; rfl
  have e2 : wkIs fe (fe.wk.get .natSuccName) .natSuccName = true := beq_self_eq_true _
  simp only [npApp, bind_run (lvq n0 σ), e1, e2]
  rfl

theorem app_live {st : Store} (hwf : st.WF) {a f x : H} (hv : st.viewE? a = some (.app f x)) :
    (∃ vf, st.viewE? f = some vf) ∧ (∃ vx, st.viewE? x = some vx) := by
  have hd := decodeE_isSome_of_view hwf hv
  have hd' : (opt2 ConLeche.Expr.app (st.decodeE f) (st.decodeE x)).isSome = true := by
    rw [decodeE_of_view hwf hv] at hd; exact hd
  obtain ⟨h1, h2⟩ := isSome_opt2 hd'
  obtain ⟨vf, hvf⟩ := live_of_decodeE h1
  obtain ⟨vx, hvx⟩ := live_of_decodeE h2
  exact ⟨⟨vf, viewE?_some.mpr hvf⟩, ⟨vx, viewE?_some.mpr hvx⟩⟩

theorem np_notsucc {a f x g : H} {σ : RState} (hwf : σ.store.WF) (hv : σ.store.viewE? a = some (.app f x))
    (hg : PinnedConst σ.store fe .natSuccName g) (hne : f ≠ g) : natPredH?MkF2 fe a σ = .ok (none, σ) := by
  obtain ⟨n0, hgv, hn0⟩ := hg
  obtain ⟨⟨vf, hvf⟩, -⟩ := app_live hwf hv
  rw [np_eq, bind_run (viewE_run hv), np_app_eq, bind_run (viewE_run hvf)]
  rcases vf with _ | _ | _ | ⟨c, us⟩ | _ | _ | _ | _ | _ | _ | _
  all_goals (try rfl)
  simp only [npApp, bind_run (lvq us σ)]
  cases h1 : (σ.store.viewLs? us == some [])
  · rfl
  cases h2 : wkIs fe c .natSuccName
  · rfl
  exfalso
  have hc : c = fe.wk.get .natSuccName := beq_iff_eq.mp (h2 : (c == fe.wk.get .natSuccName) = true)
  have hus : us = n0 := viewLs_inj hwf (beq_iff_eq.mp h1) hn0
  subst hc hus
  exact hne (viewE_inj hwf hvf hgv)

theorem np_zero {a : H} {σ : RState} (hv : σ.store.viewE? a = some (.natLit 0)) :
    natPredH?MkF2 fe a σ = .ok (none, σ) := by
  rw [np_eq, bind_run (viewE_run hv)]; rfl

theorem np_other {a : H} {v : NodeE} {σ : RState} (hv : σ.store.viewE? a = some v)
    (h9 : tagOf (.e v) ≠ 9) (h5 : tagOf (.e v) ≠ 5) : natPredH?MkF2 fe a σ = .ok (none, σ) := by
  rw [np_eq, bind_run (viewE_run hv)]
  rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals first | rfl | exact absurd rfl h9 | exact absurd rfl h5

end Model

/-! ## Facts of the text's tests -/

section TextFacts

open ConLecheX86.Link

theorem big_iff (w : BitVec 64) : (BitVec.setWidth 32 w &&& 2048#32 = 0#32) ↔ fld w 11 1 = 0 := by
  show _ ↔ w.toNat / 2 ^ 11 % 2 ^ 1 = 0
  have e : (2048#32 : BitVec 32) = BitVec.twoPow 32 11 := by decide
  rw [e, BitVec.and_twoPow]
  have hg : (BitVec.setWidth 32 w).getLsbD 11 = decide (w.toNat / 2 ^ 11 % 2 = 1) := by
    rw [← BitVec.testBit_toNat, BitVec.toNat_setWidth, Nat.testBit_eq_decide_div_mod_eq]
    congr 1; apply propext; lia
  rw [hg]
  by_cases h : w.toNat / 2 ^ 11 % 2 = 1
  · simp only [h, decide_true, ite_true]
    constructor
    · intro h'; exact absurd h' (by decide)
    · intro h'; lia
  · simp only [h, decide_false]
    constructor
    · intro _; lia
    · intro _; rfl

theorem fld1_lt (w : BitVec 64) : fld w 11 1 < 2 := by
  show w.toNat / 2 ^ 11 % 2 ^ 1 < 2; lia

theorem hcmp {r : BitVec 64} {a : Nat} (hr : r.toNat = a) (ha : a < 2 ^ 32) (c : BitVec 32) :
    (BitVec.setWidth 32 r = c) ↔ a = c.toNat := by
  constructor
  · intro h; rw [← h, BitVec.toNat_setWidth, hr, Nat.mod_eq_of_lt ha]
  · intro h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hr, Nat.mod_eq_of_lt ha, h]

theorem bv0 (w : BitVec 64) : w = 0#64 ↔ w.toNat = 0 := by
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)

theorem tag_natLit {st : Store} {a : H} {v : NodeE} (hv : st.viewE? a = some v) (ht : tagOf (.e v) = 9) :
    ∃ m, v = .natLit m := by
  rcases v with _ | _ | _ | _ | _ | _ | _ | _ | m | _ | _
  all_goals first | exact ⟨_, rfl⟩ | exact nomatch ht

theorem tag_app {v : NodeE} (ht : tagOf (.e v) = 5) : ∃ f x, v = .app f x := by
  rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals first | exact ⟨_, _, rfl⟩ | exact nomatch ht

end TextFacts

/-! ## `nat_pred`'s contract (off the knot cycle, `rmC` at `fuelTop`) -/

/-- `nat_pred(rdi h)`: a literal node of value `m + 1`. -/
structure NP where
  h : Handle

def NP.regs (σ : RState) (x : NP) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.h ∧ ∃ m, σ.store.viewE? x.h = some (.natLit (m + 1))

/-- An optional handle answer: `rax = 0` for `none` (handle 0 is no node), else the handle, a live node. -/
def resOH (v : Option Handle) (σ' : RState) (s : MachineData) : Prop :=
  match v with
  | none => s.regs.rax.toBitVec.toNat = 0
  | some h => s.regs.rax.toBitVec.toNat = h ∧ LiveE σ'.store h

/-- The register value of an optional handle: 0 for `none`. -/
def ohCode : Option Handle → Nat
  | none => 0
  | some h => h

section Region

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

def natPredC (nd : Nat) : Contract (KArgs V NP) :=
  rmC V { regs := NP.regs, res := resOH, need := nd } (fun x fe _ => natPredH?MkF2 fe x.h) fuelTop

/-- The memory after the three pushes, at `r` (the cut's `rsp`): the saved `r12 rbp rbx` of the entry `t`, the
return cell, the reduction state at the image `y` and fuel `φ` (the store's cells written out), the stack area
below `r`, the caller's frame. -/
def PMem (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (y : KImg V) (φ : Nat) (r : BitVec 64) :
    SepProp :=
  (r ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((r + 24#64) ↦₆₄ ra.toBitVec) ∗
    ((X86WP.Heap.pointsToWords32 x.B y.img.us) ∗ ((x.S + 72#64) ↦₆₄ BitVec.ofNat 64 y.img.top) ∗
      ((x.S + 80#64) ↦₆₄ BitVec.ofNat 64 y.img.limit) ∗ ((x.S + 88#64) ↦₆₄ BitVec.ofNat 64 (y.img.limit - 3)) ∗
      HotCellsApp2 x.S y.img.tapp ∗
      HotCellsLam2 x.S y.img.tlam ∗
      HotCellsPi2 x.S y.img.tpi) ∗
    V.T.cells x.S y.tv ∗ V.envCells x.S x.B y.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) y.hs ∗
    V.keptCells x.S x.B y.kept ∗
    ((x.S + 56#64) ↦₆₄ x.lim) ∗ FuelCell x.S φ ∗ TowerCell x.S x.e ∗
    memRegion x.lo (r.toNat - x.lo.toNat) ∗ R

/-- What holds of the registers after the three pushes (every cut but the entry). -/
def PRegs (n : Nat) (x : KArgs V HHD) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧
    s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧
    s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧
    s.regs.rbx.toBitVec.toNat = x.a.b ∧ s.regs.rbp.toBitVec.toNat = x.a.d ∧
    x.φ ≤ n ∧ x.φ ≤ fuelTop ∧ KAcc V x.S x.B x.x ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
    LiveE x.σ.store x.a.a ∧ LiveE x.σ.store x.a.b ∧ KRep V x.fe x.x x.σ

/-- The model state at a cut: the image stands for it, the geometry kept, the store grown, the fuel not risen. -/
def MState (x : KArgs V HHD) (σ : RState) (y : KImg V) (φ : Nat) : Prop :=
  KRep V x.fe y σ ∧ KGeom V x.x y ∧ x.σ.store.Ext σ.store ∧ φ ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ.store x.x.img y.img

inductive OCut (V : KView)
  | entry
  | full
  | lits
  | predb (pa : Option Handle) (σ : RState) (y : KImg V) (φ : Nat)
  | both (pa : Option Handle) (yh : Handle) (σ : RState) (y : KImg V) (φ : Nat)
  | out (v : Option Bool) (σ : RState) (y : KImg V) (φ : Nat)

def ocuts (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (OCut V) where
  lab
    | .entry => "defeq_offset"
    | .full => "defeq_offset__full"
    | .lits => "defeq_offset__lits"
    | .predb .. => "defeq_offset__pred_b"
    | .both .. => "defeq_offset__both"
    | .out .. => "defeq_offset__out"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        (offsetC V K n).args x s ∧ (offsetC V K n).acc x s ∧ Kraken.X64.Stack.EntryAligned s
    | .full => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        (offsetC V K n).args x s ∧ (offsetC V K n).acc x s ∧ Kraken.X64.Stack.EntryAligned s ∧
        x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat
    | .lits => fun s => PRegs V n x t s ∧ s.regs.r12.toBitVec.toNat = x.a.a ∧
        defeqOffsetHF2 (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ = offT1 (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ
    | .predb pa σ y φ => fun s => PRegs V n x t s ∧ MState V x σ y φ ∧ s.regs.r12.toBitVec.toNat = ohCode pa ∧
        (∀ h, pa = some h → LiveE σ.store h) ∧
        defeqOffsetHF2 (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ = offT3 (K x.fe n x.e) x.fe x.a.d pa x.a.b σ
    | .both pa yh σ y φ => fun s => PRegs V n x t s ∧ MState V x σ y φ ∧ s.regs.r12.toBitVec.toNat = ohCode pa ∧
        (∀ h, pa = some h → LiveE σ.store h) ∧ s.regs.rsi.toBitVec.toNat = yh ∧ LiveE σ.store yh ∧
        defeqOffsetHF2 (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ = offT4 (K x.fe n x.e) x.a.d pa (some yh) σ
    | .out v σ y φ => fun s => PRegs V n x t s ∧ MState V x σ y φ ∧ s.regs.rax.toBitVec.toNat = obCode v ∧
        defeqOffsetHF2 (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ = .ok (v, σ)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
          (((StoreCells2 x.B x.S x.x.img ∗ V.T.cells x.S x.x.tv ∗ V.envCells x.S x.B x.x.env ∗
              ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.x.hs ∗ V.keptCells x.S x.B x.x.kept) ∗
            KnotWords x.S x.lim x.φ x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .full => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
          (((StoreCells2 x.B x.S x.x.img ∗ V.T.cells x.S x.x.tv ∗ V.envCells x.S x.B x.x.env ∗
              ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.x.hs ∗ V.keptCells x.S x.B x.x.kept) ∗
            KnotWords x.S x.lim x.φ x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .lits => fun s => SepProp.Satisfies (PMem V x R ra t x.x x.φ s.regs.rsp.toBitVec)
    | .predb _ _ y φ => fun s => SepProp.Satisfies (PMem V x R ra t y φ s.regs.rsp.toBitVec)
    | .both _ _ _ y φ => fun s => SepProp.Satisfies (PMem V x R ra t y φ s.regs.rsp.toBitVec)
    | .out _ _ y φ => fun s => SepProp.Satisfies (PMem V x R ra t y φ s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 5
    | .full => fun _ => 4
    | .lits => fun _ => 3
    | .predb .. => fun _ => 2
    | .both .. => fun _ => 1
    | .out .. => fun _ => 0

/-! ### Facts for the cuts -/

theorem pregs_entry {n : Nat} {x : KArgs V HHD} {t s s' : MachineData}
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false)
    (hkept : Kept t s) (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat)
    (hlo : x.lo.toNat + cStackSlack ≤ x.lim.toNat) (h14 : s.regs.r14.toBitVec = x.S)
    (h15 : s.regs.r15.toBitVec = x.B) (hsi : s.regs.rsi.toBitVec.toNat = x.a.b)
    (hdx : s.regs.rdx.toBitVec.toNat = x.a.d) (hφn : x.φ ≤ n) (hφt : x.φ ≤ fuelTop) (hka : KAcc V x.S x.B x.x)
    (harea : StackArea x.lo s.regs.rsp.toBitVec) (hla : LiveE x.σ.store x.a.a) (hlb : LiveE x.σ.store x.a.b)
    (hrep : KRep V x.fe x.x x.σ)
    (e1 : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64) (e13 : s'.regs.r13 = s.regs.r13)
    (e14 : s'.regs.r14 = s.regs.r14) (e15 : s'.regs.r15 = s.regs.r15) (edf : s'.df = s.df) (ek : Kept s s')
    (ebx : s'.regs.rbx = s.regs.rsi) (ebp : s'.regs.rbp = s.regs.rdx) : PRegs V n x t s' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ConLecheX86.Prove.Exit.kept_trans hkept ek, ?_, ?_, hlo, ?_, ?_, ?_, ?_, hφn, hφt,
    hka, ?_, hla, hlb, hrep⟩
  · rw [e1, hsp]
  · rw [e13, hsaved.2.2.2.1]
  · rw [e14, hsaved.2.2.2.2.1]
  · rw [e15, hsaved.2.2.2.2.2]
  · rw [edf, hdf]
  · rw [← hsp]; exact hal
  · rw [← hsp]; exact hge
  · rw [e14]; exact h14
  · rw [e15]; exact h15
  · rw [ebx]; exact hsi
  · rw [ebp]; exact hdx
  · rw [← hsp]; exact harea

theorem pregs_step {n : Nat} {x : KArgs V HHD} {t s s' : MachineData} (h : PRegs V n x t s)
    (e1 : s'.regs.rsp = s.regs.rsp) (e13 : s'.regs.r13 = s.regs.r13) (e14 : s'.regs.r14 = s.regs.r14)
    (e15 : s'.regs.r15 = s.regs.r15) (edf : s'.df = false) (ek : Kept s s') (ebx : s'.regs.rbx = s.regs.rbx)
    (ebp : s'.regs.rbp = s.regs.rbp) : PRegs V n x t s' := by
  obtain ⟨h1, h2, h3, h4, -, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  refine ⟨by rw [e1]; exact h1, by rw [e13]; exact h2, by rw [e14]; exact h3, by rw [e15]; exact h4, edf,
    ConLecheX86.Prove.Exit.kept_trans h6 ek, h7, h8, h9, by rw [e14]; exact h10, by rw [e15]; exact h11,
    by rw [ebx]; exact h12, by rw [ebp]; exact h13, h14, h15, h16, h17, h18, h19, h20⟩

omit [XHost] in
theorem lit_iff (v : NodeE) : litV v = true ↔ (tagOf (.e v) = 9 ∨ tagOf (.e v) = 10) := by
  rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [litV, tagOf]

theorem resOH_code {v : Option Handle} {σ : RState} {s : MachineData} (h : resOH v σ s) :
    s.regs.rax.toBitVec.toNat = ohCode v ∧ (∀ h', v = some h' → LiveE σ.store h') := by
  cases v with
  | none => exact ⟨h, fun _ e => nomatch e⟩
  | some w => exact ⟨h.1, fun _ e => by cases e; exact h.2⟩

theorem lit_and_false {va vb : NodeE}
    (h : ¬ (tagOf (.e va) = 9 ∨ tagOf (.e va) = 10) ∨ ¬ (tagOf (.e vb) = 9 ∨ tagOf (.e vb) = 10)) :
    (litV va && litV vb) = false := by
  rcases h with h | h
  · have e : litV va = false := by
      cases hc : litV va
      · rfl
      · exact absurd ((lit_iff va).mp hc) h
    rw [e]; rfl
  · have e : litV vb = false := by
      cases hc : litV vb
      · rfl
      · exact absurd ((lit_iff vb).mp hc) h
    rw [e, Bool.and_false]

theorem live_of {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) : LiveE st h := by
  unfold LiveE; rw [hv]; rfl

theorem np_some {fe : EnvV} {a : H} {m : Nat} {v : Option H} {σ σ' : RState}
    (hv : σ.store.viewE? a = some (.natLit (m + 1))) (h : natPredH?MkF2 fe a σ = .ok (v, σ')) : ∃ r, v = some r := by
  rw [np_eq, bind_run (viewE_run hv)] at h
  change (mkNatLitHMkF2 m >>= fun r => (Pure.pure (some r) : RM (Option H))) σ = .ok (v, σ') at h
  cases hk : mkNatLitHMkF2 m σ with
  | error e => rw [ConLecheX86.Prove.F7.RM.bind_err hk] at h; cases h
  | ok p =>
    obtain ⟨r, σ1⟩ := p
    rw [bind_run hk] at h
    cases h
    exact ⟨r, rfl⟩

omit [XHost] in
theorem o_mem {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t : MachineData} {y : KImg V} {φ : Nat}
    {r : BitVec 64} {m : DataMem} (hr : r = t.regs.rsp.toBitVec - 24#64)
    (h24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat) (hm : m ⊨ PMem V x R ra t y φ r) :
    m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells V x.S x.B y ∗ KnotWords x.S x.lim φ x.e ∗ emp ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := by
  subst hr
  simp only [PMem] at hm
  have e8 : t.regs.rsp.toBitVec - 24#64 + 8#64 = t.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : t.regs.rsp.toBitVec - 24#64 + 16#64 = t.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24 : t.regs.rsp.toBitVec - 24#64 + 24#64 = t.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e8, e16, e24] at hm
  have hm' := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (pointsTo64_memRegion _ _)))) hm
  simp only [KCells, KnotWords, LimitCell, StoreCells2, emp_sepConj]
  rw [frame3 h24]
  xsep hm'

end Region

/-! ## `defeq_list` -/

section ListModel

variable {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat}

theorem dl_cons {a b : H} {as bs : List H} {σ σ' : RState} {v : Bool} (h : k.defeq d a b σ = .ok (v, σ')) :
    defEqListH fe e k d (a :: as) (b :: bs) σ =
      (if v then defEqListH fe e k d as bs σ' else .ok (false, σ')) := by
  rw [defEqListH, bind_run h]
  cases v <;> rfl

theorem dl_step {as bs : List (BitVec 32)} {i : Nat} (hi : i < as.length) (hib : i < bs.length) {σ σ' : RState}
    {v : Bool} (h : k.defeq d as[i].toNat bs[i].toNat σ = .ok (v, σ')) :
    defEqListH fe e k d ((as.drop i).map BitVec.toNat) ((bs.drop i).map BitVec.toNat) σ =
      (if v then defEqListH fe e k d ((as.drop (i + 1)).map BitVec.toNat) ((bs.drop (i + 1)).map BitVec.toNat) σ'
        else .ok (false, σ')) := by
  rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hib, List.map_cons, List.map_cons]
  exact dl_cons h

theorem dl_end {as bs : List (BitVec 32)} {i : Nat} (h : as.length ≤ i) (hb : bs.length ≤ i) {σ : RState} :
    defEqListH fe e k d ((as.drop i).map BitVec.toNat) ((bs.drop i).map BitVec.toNat) σ = .ok (true, σ) := by
  rw [List.drop_eq_nil_of_le h, List.drop_eq_nil_of_le hb]
  rfl

end ListModel

theorem dl_fuel_sub1 {φ : Nat} (h1 : 1 ≤ φ) (h2 : φ < 2 ^ 64) :
    BitVec.ofNat 64 φ - 1#64 = BitVec.ofNat 64 (φ - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

theorem dl_fuel_pos {φ : Nat} (h : (BitVec.ofNat 64 φ).ult 1#64 = false) (h2 : φ < 2 ^ 64) : 1 ≤ φ := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
  lia

theorem p32_split (a : BitVec 64) (l : List (BitVec 32)) {i : Nat} (hi : i ≤ l.length) :
    ConLecheX86.Prove.Store.pointsToWords32 a l = ConLecheX86.Prove.Store.pointsToWords32 a (l.take i) ∗
      ConLecheX86.Prove.Store.pointsToWords32 (a + BitVec.ofNat 64 (4 * i)) (l.drop i) := by
  conv => lhs; rw [← List.take_append_drop i l]
  rw [pointsToWords32_append, List.length_take, Nat.min_eq_left hi]

theorem p32_take_succ (a : BitVec 64) (l : List (BitVec 32)) {i : Nat} (hi : i < l.length) :
    ConLecheX86.Prove.Store.pointsToWords32 a (l.take (i + 1)) = ConLecheX86.Prove.Store.pointsToWords32 a (l.take i) ∗
      ((a + BitVec.ofNat 64 (4 * i)) ↦₃₂ l[i]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, pointsToWords32_append, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt hi), ConLecheX86.Prove.Store.pointsToWords32_cons, ConLecheX86.Prove.Store.pointsToWords32_nil, sepConj_emp]

theorem p32_drop (a : BitVec 64) (l : List (BitVec 32)) {i : Nat} (hi : i < l.length) :
    ConLecheX86.Prove.Store.pointsToWords32 a (l.drop i) =
      ((a ↦₃₂ l[i]) ∗ ConLecheX86.Prove.Store.pointsToWords32 (a + 4#64) (l.drop (i + 1))) := by
  rw [List.drop_eq_getElem_cons hi, ConLecheX86.Prove.Store.pointsToWords32_cons]

/-- **The stack area at a frame of five words** (four pushes and one reserved word, `[r - 40, r)`). -/
theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
        memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 40) h, show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + 32) = r - 40#64 := rfl
  have e2 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r.toNat - (8 + 32) - lo.toNat = (r - 40#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5, e6, sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc]

section ListRegion

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The memory of `defeq_list`'s frame at `r` (the cut's `rsp`): the reserved word, the saved `r13 r12 rbp rbx`
of the entry `t`, the return cell, the reduction state at `y`, `φ`, the two buffers split at `i` (the rest at
`bx`, `bp`: the cut's `rbx`, `rbp`), the stack area below `r`, the caller's frame. -/
def LMem (x : KArgs V LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (y : KImg V) (φ i : Nat)
    (r bx bp : BitVec 64) : SepProp :=
  memRegion r 8 ∗ ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((r + 40#64) ↦₆₄ ra.toBitVec) ∗
    ((X86WP.Heap.pointsToWords32 x.B y.img.us) ∗ ((x.S + 72#64) ↦₆₄ BitVec.ofNat 64 y.img.top) ∗
      ((x.S + 80#64) ↦₆₄ BitVec.ofNat 64 y.img.limit) ∗ ((x.S + 88#64) ↦₆₄ BitVec.ofNat 64 (y.img.limit - 3)) ∗
      HotCellsApp2 x.S y.img.tapp ∗
      HotCellsLam2 x.S y.img.tlam ∗
      HotCellsPi2 x.S y.img.tpi) ∗
    V.T.cells x.S y.tv ∗ V.envCells x.S x.B y.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) y.hs ∗
    V.keptCells x.S x.B y.kept ∗
    ((x.S + 56#64) ↦₆₄ x.lim) ∗ FuelCell x.S φ ∗ TowerCell x.S x.e ∗
    ConLecheX86.Prove.Store.pointsToWords32 x.a.pa (x.a.as.take i) ∗
    ConLecheX86.Prove.Store.pointsToWords32 bx (x.a.as.drop i) ∗
    ConLecheX86.Prove.Store.pointsToWords32 x.a.pb (x.a.bs.take i) ∗
    ConLecheX86.Prove.Store.pointsToWords32 bp (x.a.bs.drop i) ∗
    memRegion x.lo (r.toNat - x.lo.toNat) ∗ R

/-- The registers at `defeq_list`'s cuts (the loop at step `i`, the out). -/
def LRegs (n : Nat) (x : KArgs V LArgs) (t s : MachineData) (i : Nat) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
    x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧
    s.regs.r13.toBitVec.toNat = x.a.d ∧ i ≤ x.a.as.length ∧ s.regs.r12.toBitVec.toNat = x.a.as.length - i ∧
    s.regs.rbx.toBitVec = x.a.pa + BitVec.ofNat 64 (4 * i) ∧ s.regs.rbp.toBitVec = x.a.pb + BitVec.ofNat 64 (4 * i) ∧
    x.φ ≤ n ∧ x.φ ≤ fuelTop ∧ KAcc V x.S x.B x.x ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
    x.a.bs.length = x.a.as.length ∧ x.a.as.length < 2 ^ 62 ∧
    (∀ c ∈ x.a.as, LiveE x.σ.store c.toNat) ∧ (∀ c ∈ x.a.bs, LiveE x.σ.store c.toNat) ∧
    RdOK x.a.pa (4 * x.a.as.length) ∧ RdOK x.a.pb (4 * x.a.bs.length)

/-- The model state at a cut of `defeq_list`. -/
def LState (x : KArgs V LArgs) (σ : RState) (y : KImg V) (φ : Nat) : Prop :=
  KRep V x.fe y σ ∧ KGeom V x.x y ∧ x.σ.store.Ext σ.store ∧ φ ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ.store x.x.img y.img

inductive LCut (V : KView)
  | entry
  | loop (i : Nat) (σ : RState) (y : KImg V) (φ : Nat)
  | next (i : Nat) (σ : RState) (y : KImg V) (φ : Nat)
  | out (v : Bool) (σ : RState) (y : KImg V) (φ i : Nat)

def lcuts (n : Nat) (x : KArgs V LArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (LCut V) where
  lab
    | .entry => "defeq_list"
    | .loop .. => "defeq_list__loop"
    | .next .. => "defeq_list__next"
    | .out .. => "defeq_list__out"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        (listC V K n).args x s ∧ (listC V K n).acc x s ∧ Kraken.X64.Stack.EntryAligned s
    | .loop i σ y φ => fun s => LRegs V n x t s i ∧ i < x.a.as.length ∧ LState V x σ y φ ∧
        defEqListH x.fe x.e (K x.fe n x.e) x.a.d (x.a.as.map BitVec.toNat) (x.a.bs.map BitVec.toNat) x.σ =
          defEqListH x.fe x.e (K x.fe n x.e) x.a.d ((x.a.as.drop i).map BitVec.toNat)
            ((x.a.bs.drop i).map BitVec.toNat) σ
    | .next i σ y φ => fun s => LRegs V n x t s i ∧ i < x.a.as.length ∧ LState V x σ y φ ∧
        defEqListH x.fe x.e (K x.fe n x.e) x.a.d (x.a.as.map BitVec.toNat) (x.a.bs.map BitVec.toNat) x.σ =
          defEqListH x.fe x.e (K x.fe n x.e) x.a.d ((x.a.as.drop (i + 1)).map BitVec.toNat)
            ((x.a.bs.drop (i + 1)).map BitVec.toNat) σ
    | .out v σ y φ i => fun s => LRegs V n x t s i ∧ LState V x σ y φ ∧
        s.regs.rax.toBitVec.toNat = v.toNat ∧
        defEqListH x.fe x.e (K x.fe n x.e) x.a.d (x.a.as.map BitVec.toNat) (x.a.bs.map BitVec.toNat) x.σ =
          .ok (v, σ)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
          (((StoreCells2 x.B x.S x.x.img ∗ V.T.cells x.S x.x.tv ∗ V.envCells x.S x.B x.x.env ∗
              ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.x.hs ∗ V.keptCells x.S x.B x.x.kept) ∗
            KnotWords x.S x.lim x.φ x.e ∗ (ConLecheX86.Prove.Store.pointsToWords32 x.a.pa x.a.as ∗
              ConLecheX86.Prove.Store.pointsToWords32 x.a.pb x.a.bs) ∗
            memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .loop i _ y φ => fun s => SepProp.Satisfies
        (LMem V x R ra t y φ i s.regs.rsp.toBitVec s.regs.rbx.toBitVec s.regs.rbp.toBitVec)
    | .next i _ y φ => fun s => SepProp.Satisfies
        (LMem V x R ra t y φ i s.regs.rsp.toBitVec s.regs.rbx.toBitVec s.regs.rbp.toBitVec)
    | .out _ _ y φ i => fun s => SepProp.Satisfies
        (LMem V x R ra t y φ i s.regs.rsp.toBitVec s.regs.rbx.toBitVec s.regs.rbp.toBitVec)
  meas
    | .entry => fun _ => 2 * x.a.as.length + 2
    | .loop i .. => fun _ => 2 * (x.a.as.length - i) + 1
    | .next i .. => fun _ => 2 * (x.a.as.length - i)
    | .out .. => fun _ => 0

omit [XHost] in
theorem zx3264 (c : BitVec 32) : (BitVec.setWidth 64 c).toNat = c.toNat := by
  rw [BitVec.toNat_setWidth]; have := c.isLt; lia

theorem lregs_entry {n : Nat} {x : KArgs V LArgs} {t s s' : MachineData}
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false)
    (hkept : Kept t s) (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat)
    (hlo : x.lo.toNat + cStackSlack ≤ x.lim.toNat) (h14 : s.regs.r14.toBitVec = x.S)
    (h15 : s.regs.r15.toBitVec = x.B) (hdi : s.regs.rdi.toBitVec = x.a.pa) (hsi : s.regs.rsi.toBitVec = x.a.pb)
    (hdx : s.regs.rdx.toBitVec.toNat = x.a.as.length) (hcx : s.regs.rcx.toBitVec.toNat = x.a.d)
    (hbl : x.a.bs.length = x.a.as.length) (hlen : x.a.as.length < 2 ^ 62)
    (hlas : ∀ c ∈ x.a.as, LiveE x.σ.store c.toNat) (hlbs : ∀ c ∈ x.a.bs, LiveE x.σ.store c.toNat)
    (hRA : RdOK x.a.pa (4 * x.a.as.length)) (hRB : RdOK x.a.pb (4 * x.a.bs.length))
    (hφn : x.φ ≤ n) (hφt : x.φ ≤ fuelTop) (hka : KAcc V x.S x.B x.x)
    (harea : StackArea x.lo s.regs.rsp.toBitVec)
    (e1 : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64) (e14 : s'.regs.r14 = s.regs.r14)
    (e15 : s'.regs.r15 = s.regs.r15) (edf : s'.df = s.df) (ek : Kept s s') (e13 : s'.regs.r13 = s.regs.rcx)
    (e12 : s'.regs.r12 = s.regs.rdx) (ebx : s'.regs.rbx = s.regs.rdi) (ebp : s'.regs.rbp = s.regs.rsi) :
    LRegs V n x t s' 0 := by
  refine ⟨?_, ?_, ?_, ?_, ConLecheX86.Prove.Exit.kept_trans hkept ek, ?_, ?_, hlo, ?_, ?_, ?_, Nat.zero_le _, ?_,
    ?_, ?_, hφn, hφt, hka, ?_, hbl, hlen, hlas, hlbs, hRA, hRB⟩
  · rw [e1, hsp]
  · rw [e14, hsaved.2.2.2.2.1]
  · rw [e15, hsaved.2.2.2.2.2]
  · rw [edf, hdf]
  · rw [← hsp]; exact hal
  · rw [← hsp]; exact hge
  · rw [e14]; exact h14
  · rw [e15]; exact h15
  · rw [e13]; exact hcx
  · rw [e12, hdx]; rfl
  · rw [ebx, hdi, Nat.mul_zero]; exact (BitVec.add_zero _).symm
  · rw [ebp, hsi, Nat.mul_zero]; exact (BitVec.add_zero _).symm
  · rw [← hsp]; exact harea

theorem lregs_step {n : Nat} {x : KArgs V LArgs} {t s s' : MachineData} {i : Nat} (h : LRegs V n x t s i)
    (e1 : s'.regs.rsp = s.regs.rsp) (e14 : s'.regs.r14 = s.regs.r14) (e15 : s'.regs.r15 = s.regs.r15)
    (edf : s'.df = false) (ek : Kept s s') (e13 : s'.regs.r13 = s.regs.r13) (e12 : s'.regs.r12 = s.regs.r12)
    (ebx : s'.regs.rbx = s.regs.rbx) (ebp : s'.regs.rbp = s.regs.rbp) : LRegs V n x t s' i := by
  obtain ⟨h1, h2, h3, -, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23,
    h24, h25⟩ := h
  exact ⟨by rw [e1]; exact h1, by rw [e14]; exact h2, by rw [e15]; exact h3, edf,
    ConLecheX86.Prove.Exit.kept_trans h5 ek, h6, h7, h8, by rw [e14]; exact h9, by rw [e15]; exact h10,
    by rw [e13]; exact h11, h12, by rw [e12]; exact h13, by rw [ebx]; exact h14, by rw [ebp]; exact h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25⟩

theorem lregs_next {n : Nat} {x : KArgs V LArgs} {t s s' : MachineData} {i : Nat} (h : LRegs V n x t s i)
    (hi : i < x.a.as.length)
    (e1 : s'.regs.rsp = s.regs.rsp) (e14 : s'.regs.r14 = s.regs.r14) (e15 : s'.regs.r15 = s.regs.r15)
    (edf : s'.df = false) (ek : Kept s s') (e13 : s'.regs.r13 = s.regs.r13)
    (e12 : s'.regs.r12.toBitVec = s.regs.r12.toBitVec - 1#64)
    (ebx : s'.regs.rbx.toBitVec = s.regs.rbx.toBitVec + 4#64)
    (ebp : s'.regs.rbp.toBitVec = s.regs.rbp.toBitVec + 4#64) : LRegs V n x t s' (i + 1) := by
  obtain ⟨h1, h2, h3, -, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23,
    h24, h25⟩ := h
  have e4 : BitVec.ofNat 64 (4 * i) + 4#64 = BitVec.ofNat 64 (4 * (i + 1)) := by
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]; congr 1
  refine ⟨by rw [e1]; exact h1, by rw [e14]; exact h2, by rw [e15]; exact h3, edf,
    ConLecheX86.Prove.Exit.kept_trans h5 ek, h6, h7, h8, by rw [e14]; exact h9, by rw [e15]; exact h10,
    by rw [e13]; exact h11, hi, ?_, ?_, ?_, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩
  · rw [e12, BitVec.toNat_sub, h13]; simp only [BitVec.toNat_ofNat]; lia
  · rw [ebx, h14, BitVec.add_assoc, e4]
  · rw [ebp, h15, BitVec.add_assoc, e4]

omit [XHost] in
theorem lmem_ret {x : KArgs V LArgs} {R : SepProp} {ra : Int64} {t : MachineData} {y : KImg V} {φ i : Nat}
    {r bx bp : BitVec 64} {m : DataMem} (hr : r = t.regs.rsp.toBitVec - 40#64)
    (hbx : bx = x.a.pa + BitVec.ofNat 64 (4 * i)) (hbp : bp = x.a.pb + BitVec.ofNat 64 (4 * i))
    (hile : i ≤ x.a.as.length) (hbl : x.a.bs.length = x.a.as.length)
    (h40 : x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat) (hm : m ⊨ LMem V x R ra t y φ i r bx bp) :
    m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells V x.S x.B y ∗ KnotWords x.S x.lim φ x.e ∗
      (ConLecheX86.Prove.Store.pointsToWords32 x.a.pa x.a.as ∗ ConLecheX86.Prove.Store.pointsToWords32 x.a.pb x.a.bs) ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := by
  subst hr hbx hbp
  simp only [LMem] at hm
  have e8 : t.regs.rsp.toBitVec - 40#64 + 8#64 = t.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : t.regs.rsp.toBitVec - 40#64 + 16#64 = t.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24 : t.regs.rsp.toBitVec - 40#64 + 24#64 = t.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e32 : t.regs.rsp.toBitVec - 40#64 + 32#64 = t.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e40 : t.regs.rsp.toBitVec - 40#64 + 40#64 = t.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e8, e16, e24, e32, e40] at hm
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _)))))) hm
  simp only [KCells, KnotWords, LimitCell, StoreCells2]
  rw [frame5 h40, p32_split x.a.pa x.a.as hile, p32_split x.a.pb x.a.bs (hbl ▸ hile)]
  xsep hm'

set_option maxHeartbeats 4000000 in
theorem l_entry {k : Nat} (hk : XInfixAt lcode k) {n : Nat} (x : KArgs V LArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (lcuts V K n x R ra t).Region ((listC V K n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hargs, hacc, hal⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hbl, hlen, hlas, hlbs⟩, hrep, hφn, hφt, hlo, hneed⟩ := hargs
  obtain ⟨hka, ⟨hRA, hRB⟩, harea⟩ := hacc
  obtain ⟨⟨hwS, -, -, -, -⟩, -, -, -, -⟩ := id hka
  have hr56 : X86WP.RdOK (s.regs.r14.toBitVec + 56#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 56 8 (by lia))
  have hsl : cStackSlack = 331776 := rfl
  have hrr : X86WP.RdOK s.regs.rsp.toBitVec 8 := by
    have := (StackArea.guard (slack := 0) harea (by have := harea.1; lia)).1; simpa using this
  have hrsp' : s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64 := by rw [hsp]
  simp only [KnotWords, LimitCell, StoreCells2] at hmem ⊢
  rw [← h14, ← h15, ← hsp] at hmem ⊢
  xrun hk
  all_goals try (
    have hg : s.regs.rsp.toBitVec.ult x.lim = true := by assumption
    xend
    exact rmC_end ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (by rw [← sepConj_assoc] at hm; exact hm))
  all_goals try (
    have hz : s.regs.rdx.toBitVec = 0#64 := by assumption
    have hl0 : x.a.as.length = 0 := by rw [← hdx, hz]; rfl
    xend
    refine rmC_ret_same (w := ra.toBitVec) true hrsp' hdf hsaved hkept ?_ rfl hrep ?_
    · have h0 := dl_end (fe := x.fe) (e := x.e) (k := K x.fe n x.e) (d := x.a.d) (as := x.a.as) (bs := x.a.bs)
        (i := 0) (by lia) (by lia) (σ := x.σ)
      simpa only [List.drop_zero] using h0
    · simp only [KCells, KnotWords, LimitCell, StoreCells2]
      rw [← h14, ← h15, ← hsp]
      xsep hm)
  all_goals (
  have hg : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
  have hnz : (s.regs.rdx.toBitVec == 0#64) = false := by assumption
  have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
  have hpos : 0 < x.a.as.length := by
    have h1 : s.regs.rdx.toBitVec ≠ 0#64 := beq_eq_false_iff_ne.mp hnz
    have h2 : s.regs.rdx.toBitVec.toNat ≠ 0 := fun h0 => h1 ((bv0 _).mpr h0)
    lia
  have h40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hal8 : s.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  rw [memRegion_split_below (n := 40) h40]
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by lia)
  xrun hk
  have hr40 : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  xcut (.loop 0 x.σ x.x x.φ)
  · exact ⟨lregs_entry V hsp hsaved hdf hkept hal8 hge hlo h14 h15 hdi hsi hdx hcx hbl hlen hlas hlbs hRA hRB
      hφn hφt hka harea rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hpos,
      ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩, rfl⟩
  · simp only [LMem]
    have e8 : s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e16 : s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e24 : s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e32 : s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e40 : s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e8, e16, e24, e32, e40, hr40, hdi, hsi, ← h14, ← h15, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1,
      ← hsaved.2.2.2.1]
    simp only [List.take_zero, List.drop_zero, ConLecheX86.Prove.Store.pointsToWords32_nil, emp_sepConj]
    xsep hm
  all_goals lia)

set_option maxHeartbeats 4000000 in
theorem l_loop {k : Nat} (hk : XInfixAt lcode k) {n : Nat} (hK : KnotMeets V K n)
    (hrefl : ∀ fe f e d a σ, (K fe (f + 1) e).defeq d a a σ = .ok (true, σ)) (x : KArgs V LArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) (σ : RState) (y : KImg V) (φ : Nat) :
    (lcuts V K n x R ra t).Region ((listC V K n).Outcome 0 x R ra t) (.loop i σ y φ) := by
  xenter hk
  obtain ⟨hL, hi, ⟨hrepY, hgeo, hext, hφ, hext_pk⟩, hM⟩ := hpre
  have hL0 := hL
  obtain ⟨hsp40, h14e, h15e, hdf, hkept, hal, hge, hlo, h14, h15, h13, hile, h12, hbx, hbp, hφn, hφt, hka0, harea,
    hbl, hlen, hlas, hlbs, hRA, hRB⟩ := hL0
  have hka := hka0.of_geom hgeo
  obtain ⟨⟨hwS, -, -, -, -⟩, -, -, -, -⟩ := id hka
  have hsl : cStackSlack = 331776 := rfl
  have hr40 : (t.regs.rsp.toBitVec - 40#64).toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hib : i < x.a.bs.length := by lia
  have hRbx : X86WP.RdOK s.regs.rbx.toBitVec 4 := by rw [hbx]; exact hRA.sub (4 * i) 4 (by lia)
  have hRbp : X86WP.RdOK s.regs.rbp.toBitVec 4 := by rw [hbp]; exact hRB.sub (4 * i) 4 (by lia)
  have hW64 : X86WP.WrOK (s.regs.r14.toBitVec + 64#64) 8 := by rw [h14]; exact hwS.sub 64 8 (by lia)
  have hR64 : X86WP.RdOK (s.regs.r14.toBitVec + 64#64) 8 := X86WP.RdOK.of_wr hW64
  have hla : LiveE σ.store x.a.as[i].toNat := (hlas _ (List.getElem_mem hi)).ext hext
  have hlb : LiveE σ.store x.a.bs[i].toNat := (hlbs _ (List.getElem_mem hib)).ext hext
  have hφ64 : φ < 2 ^ 64 := by
    have : fuelTop = 4611686018427387904 := rfl
    lia
  simp only [LMem, FuelCell] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  rw [p32_drop _ _ hi, p32_drop _ _ hib] at hmem
  try rw [p32_drop _ _ hi, p32_drop _ _ hib]
  xrun hk
  all_goals try (
    have hb : (BitVec.ofNat 64 φ).ult 1#64 = true := by assumption
    xend
    have h1 := any_frame hm
    repeat (replace h1 := any_absorb h1)
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted h14e h15e hdf hkept h1)
  all_goals try (
    have hb : (BitVec.ofNat 64 φ).ult 1#64 = false := by assumption
    have heq : x.a.as[i] = x.a.bs[i] := by assumption
    have h1 : 1 ≤ φ := dl_fuel_pos hb hφ64
    have hq : (K x.fe n x.e).defeq x.a.d x.a.as[i].toNat x.a.bs[i].toNat σ = .ok (true, σ) := by
      obtain ⟨f, hf⟩ : ∃ f, n = f + 1 := ⟨n - 1, by lia⟩
      have e2 : x.a.bs[i].toNat = x.a.as[i].toNat := by rw [heq]
      rw [hf, e2]
      exact hrefl x.fe f x.e x.a.d _ σ
    xcut (.next i σ y (φ - 1))
    · exact ⟨lregs_step V hL rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hi,
        ⟨hrepY, hgeo, hext, Nat.le_trans (Nat.sub_le φ 1) hφ, hext_pk⟩, hM.trans (dl_step hi hib hq)⟩
    · simp only [LMem, FuelCell]
      rw [← h14, ← h15, p32_drop _ _ hi, p32_drop _ _ hib]
      rw [dl_fuel_sub1 h1 hφ64] at hm
      xsep hm
    all_goals lia)
  all_goals (
    refine wpS_callK V (by xtgt) hK.defeq
      ⟨x.S, x.B, x.fe, y, σ, φ, x.e, x.lo, x.lim, ⟨x.a.as[i].toNat, x.a.bs[i].toNat, x.a.d⟩⟩
      (F := (memRegion s.regs.rsp.toBitVec 8 ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ConLecheX86.Prove.Store.pointsToWords32 x.a.pa (x.a.as.take i) ∗ (s.regs.rbx.toBitVec ↦₃₂ x.a.as[i]) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (s.regs.rbx.toBitVec + 4#64) (x.a.as.drop (i + 1)) ∗
        ConLecheX86.Prove.Store.pointsToWords32 x.a.pb (x.a.bs.take i) ∗ (s.regs.rbp.toBitVec ↦₃₂ x.a.bs[i]) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (s.regs.rbp.toBitVec + 4#64) (x.a.bs.drop (i + 1))) ∗ R)
      ?_ h14 h15 ?_ hrepY (Nat.le_trans hφ hφn) (Nat.le_trans hφ hφt) hlo ?_ hka trivial ?_ ?_ hdf ?_ ?_
    · simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, StoreCells2]
      rw [← h14, ← h15]
      xent
    · simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨zx3264 _, zx3264 _, h13, hla, hlb⟩
    · show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
      rw [hsp40, hr40]; lia
    · rw [hsp40, show t.regs.rsp.toBitVec - 40#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact harea.below (by lia)
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp40, hr40]; lia
    · intro s3 v3 σ3 x3 φ3 hq3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
      simp only [KAt, KCells, KnotWords, LimitCell, StoreCells2]
      xrun hk
      all_goals try (
        have hv := resB_false hres3 (by assumption)
        subst hv
        xcut (.out false σ3 x3 φ3 i)
        · exact ⟨lregs_step V hL rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl,
            ⟨hrep3, hgeo.trans hgeo3, hext.trans hext3, Nat.le_trans hφ3 hφ,
              (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext3 hext_pk hext3_pk)⟩, rfl,
            hM.trans (dl_step hi hib hq3)⟩
        · simp only [LMem]; rw [p32_drop _ _ hi, p32_drop _ _ hib]; xsep hm
        all_goals lia)
      all_goals (
        have hv := resB_true hres3 (by assumption)
        subst hv
        xcut (.next i σ3 x3 φ3)
        · exact ⟨lregs_step V hL rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hi,
            ⟨hrep3, hgeo.trans hgeo3, hext.trans hext3, Nat.le_trans hφ3 hφ,
              (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext3 hext_pk hext3_pk)⟩,
            hM.trans (dl_step hi hib hq3)⟩
        · simp only [LMem]; rw [p32_drop _ _ hi, p32_drop _ _ hib]; xsep hm
        all_goals lia)
    · intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14e h15e hkept (any_absorb hm'))))

set_option maxHeartbeats 4000000 in
theorem l_next {k : Nat} (hk : XInfixAt lcode k) {n : Nat} (x : KArgs V LArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) (σ : RState) (y : KImg V) (φ : Nat) :
    (lcuts V K n x R ra t).Region ((listC V K n).Outcome 0 x R ra t) (.next i σ y φ) := by
  xenter hk
  obtain ⟨hL, hi, hS, hM⟩ := hpre
  obtain ⟨hsp40, h14e, h15e, hdf, hkept, hal, hge, hlo, h14, h15, h13, hile, h12, hbx, hbp, -, -, -, harea, hbl, -,
    -, -, -, -⟩ := id hL
  have hib : i < x.a.bs.length := by lia
  simp only [LMem] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  rw [p32_drop _ _ hi, p32_drop _ _ hib] at hmem ⊢
  xrun hk
  all_goals try (
    have hnz : (s.regs.r12.toBitVec == 1#64) = false := by assumption
    have hi1 : i + 1 < x.a.as.length := by
      have h1 : s.regs.r12.toBitVec ≠ 1#64 := beq_eq_false_iff_ne.mp hnz
      have h2 : s.regs.r12.toBitVec.toNat ≠ 1 := fun h0 => h1 (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
      lia
    xcut (.loop (i + 1) σ y φ)
    · exact ⟨lregs_next V hL hi rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hi1, hS, hM⟩
    · simp only [LMem]
      rw [← h14, ← h15, p32_take_succ _ _ hi, p32_take_succ _ _ hib, ← hbx, ← hbp]
      xsep hm
    all_goals lia)
  all_goals (
    have hz : s.regs.r12.toBitVec = 1#64 := by assumption
    have hi1 : i + 1 = x.a.as.length := by
      have h2 : s.regs.r12.toBitVec.toNat = 1 := by rw [hz]; rfl
      lia
    xcut (.out true σ y φ (i + 1))
    · exact ⟨lregs_next V hL hi rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hS, rfl,
        hM.trans (dl_end (by lia) (by lia))⟩
    · simp only [LMem]
      rw [← h14, ← h15, p32_take_succ _ _ hi, p32_take_succ _ _ hib, ← hbx, ← hbp]
      xsep hm
    all_goals lia)

set_option maxHeartbeats 4000000 in
theorem l_out {k : Nat} (hk : XInfixAt lcode k) {n : Nat} (x : KArgs V LArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) (v : Bool) (σ : RState) (y : KImg V) (φ i : Nat) :
    (lcuts V K n x R ra t).Region ((listC V K n).Outcome 0 x R ra t) (.out v σ y φ i) := by
  xenter hk
  obtain ⟨hL, ⟨hrepY, hgeo, hext, hφ, hext_pk⟩, hrax, hM⟩ := hpre
  obtain ⟨hsp40, h14e, h15e, hdf, hkept, hal, hge, hlo, h14, h15, -, hile, -, hbx, hbp, -, -, -, harea, hbl, -, -,
    -, -, -⟩ := hL
  have hsl : cStackSlack = 331776 := rfl
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by lia)
  have hsr' : X86WP.RdOK s.regs.rsp.toBitVec 48 := by rw [hsp40]; exact hsr
  have hsw' : X86WP.WrOK s.regs.rsp.toBitVec 48 := by rw [hsp40]; exact hsw
  simp only [LMem] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
  xend
  have hm2 : m ⊨ LMem V x R ra t y φ i s.regs.rsp.toBitVec s.regs.rbx.toBitVec s.regs.rbp.toBitVec := by
    simp only [LMem]; rw [← h14, ← h15]; xsep hm
  refine rmC_ret (w := ra.toBitVec) v σ y φ ?_ hdf ⟨rfl, rfl, rfl, rfl, h14e, h15e⟩ hkept
    ⟨hM, hrax, hrepY, hgeo, hext, hφ, hext_pk⟩ (lmem_ret V hsp40 hbx hbp hile hbl (by lia) hm2)
  rw [hsp40]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- **`defeq_list` meets its contract** on the hand-written blocks, relative to the knot's `defeq` at rank `n` and
its answer `true` on two equal handles at every rank `f + 1`. -/
theorem defeq_list_meets_code {k : Nat} (hk : XInfixAt lcode k) {n : Nat} (hK : KnotMeets V K n)
    (hrefl : ∀ fe f e d a σ, (K fe (f + 1) e).defeq d a a σ = .ok (true, σ)) :
    (listC V K n).Meets 0 (Kraken.Labels.label! "defeq_list") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (lcuts V K n x R ra t).runs_label
    (fun
      | .entry => l_entry V K hk x R ra t
      | .loop i σ y φ => l_loop V K hk hK hrefl x R ra t i σ y φ
      | .next i σ y φ => l_next V K hk x R ra t i σ y φ
      | .out v σ y φ i => l_out V K hk x R ra t v σ y φ i)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hal⟩ hmem

end ListRegion

end ConLecheX86.F2.Prove.F7.Offset
