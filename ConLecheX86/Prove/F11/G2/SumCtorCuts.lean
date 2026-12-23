import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86.Prove.F11.G2.EnvForms
import ConLecheX86.Prove.F11.LeafCall
import ConLecheX86.Prove.F11.StreamRecs
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.StreamForm
import ConLecheX86.Compose.Bridge.B17
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.Prove.F11.G0.Strip
import ConLecheX86Text.F11G2_1
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G2.SumCtor

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

def b0 : Program := ⸨prog|
ib_check_sum_ctor:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $56, %rsp
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq %rdx, %r12
  movq %rcx, 0(%rsp)
  movl 12(%rbx), %r13d
  movl 0(%r12), %edi
  movq 16(%r12), %rsi
  movl 4(%r12), %edx
  xorl %ecx, %ecx
  callq check_constant_val
  movl 8(%r12), %edi
  addq %r13, %rdi
  movl 4(%r12), %esi
  callq ib_strip_pis_body
  testl %eax, %eax
  je cl_decline
  movl %eax, %r9d
  movl 0(%rbp), %edi
  movq 32(%rbx), %rsi
  movq %r13, %rdx
  movl 8(%r12), %ecx
  movl 12(%rbp), %r8d
  callq ib_struct_ctor_resid
  testl %eax, %eax
  je cl_reject
  movq %r13, %rdi
  movl 4(%r12), %esi
  xorl %edx, %edx
  callq ib_open_pis
  testq %rax, %rax
  je cl_decline
  movq %rax, 32(%rsp)
  movq %rdx, 8(%rsp)
  movq %r13, %rdi
  movl 4(%rbp), %esi
  xorl %edx, %edx
  callq ib_open_pis
  testq %rax, %rax
  je cl_decline
  movq %rdx, %rsi
  movq 8(%rsp), %rdi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq ib_check_struct_doms
  testl %eax, %eax
  je cl_decline
  movl 8(%r12), %edi
  movq 32(%rsp), %rsi
  movq %r13, %rdx
  callq ib_open_pis
  testq %rax, %rax
  je cl_decline
  movq %rax, 32(%rsp)
  movq %rdx, 16(%rsp)
  movq 32(%rbx), %rdi
  callq ib_param_levels
  movl 0(%rbp), %edi
  movl %eax, %esi
  callq st_mk_const
  movq %rax, 40(%rsp)
  movq 32(%rsp), %rdi
  callq spine_len
  cmpl 40(%rsp), %edx
  jne cl_decline
  movl 12(%rbp), %ecx
  addq %r13, %rcx
  cmpq %rcx, %rax
  jne cl_decline
  leaq 0(,%rax,4), %rdi
  callq ib_alloc
  movq %rax, 24(%rsp)
  movq 32(%rsp), %rdi
  movq %rax, %rsi
  movl 12(%rbp), %edx
  addq %r13, %rdx
  callq spine_fill
  movq 24(%rsp), %rsi
  movq 8(%rsp), %rdi
  xorl %ecx, %ecx⸩

def b1 : Program := ⸨prog|
ib_check_sum_ctor__pins:
  cmpq %r13, %rcx
  je ib_check_sum_ctor__pins_done
  movl (%rsi,%rcx,4), %eax
  cmpl (%rdi,%rcx,4), %eax
  jne cl_decline
  incq %rcx
  jmp ib_check_sum_ctor__pins⸩

def b2 : Program := ⸨prog|
ib_check_sum_ctor__pins_done:
  movl 20(%rbx), %eax
  movq %rax, 48(%rsp)
  xorl %ebx, %ebx⸩

def b4 : Program := ⸨prog|
ib_check_sum_ctor__doms_done:
  xorl %ebx, %ebx⸩

def b5 : Program := ⸨prog|
ib_check_sum_ctor__idx:
  movl 12(%rbp), %eax
  cmpq %rax, %rbx
  je ib_check_sum_ctor__idx_done
  movq 24(%rsp), %rax
  leaq (%rax,%r13,4), %rax
  movl (%rax,%rbx,4), %edi
  callq consts_resolve
  testl %eax, %eax
  je cl_reject
  incq %rbx
  jmp ib_check_sum_ctor__idx⸩

def b6 : Program := ⸨prog|
ib_check_sum_ctor__idx_done:
  movq 16(%rsp), %rdi
  movl 8(%r12), %esi
  movq %r13, %rdx
  movl 48(%rsp), %ecx
  movl 12(%rbp), %r8d
  shlq $32, %r8
  orq 0(%rsp), %r8
  movq 24(%rsp), %r9
  leaq (%r9,%r13,4), %r9
  callq ib_field_sorts
  addq $56, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-! ## The model, step by step -/

section Model

variable {σ : Type} [I : IndCtx σ]

omit I in
theorem am_get_bind {α : Type} (f : σ → AM σ α) (s : σ) : ((get : AM σ σ) >>= f) s = f s s := rfl

omit I in
theorem am_bind_ok {α β : Type} {m : AM σ α} {f : α → AM σ β} {s s1 : σ} {a : α}
    (h : m s = .ok (a, s1)) : (m >>= f) s = f a s1 := by
  show (do let p ← m s; f p.1 p.2 : Except Exit (β × σ)) = _
  rw [h]; rfl

omit I in
theorem am_bind_inv {α β : Type} {m : AM σ α} {f : α → AM σ β} {s s' : σ} {v : β}
    (h : (m >>= f) s = .ok (v, s')) : ∃ a s1, m s = .ok (a, s1) ∧ f a s1 = .ok (v, s') := by
  have e : (m >>= f) s = (do let p ← m s; f p.1 p.2 : Except Exit (β × σ)) := rfl
  rw [e] at h
  cases hm : m s with
  | error e' => rw [hm] at h; cases h
  | ok p => rw [hm] at h; exact ⟨p.1, p.2, rfl, h⟩

omit I in
theorem am_pure_inv {α : Type} {a v : α} {s s' : σ} (h : (Pure.pure a : AM σ α) s = .ok (v, s')) :
    v = a ∧ s' = s := by
  have h' : (Except.ok (a, s) : Except Exit (α × σ)) = .ok (v, s') := h
  cases h'; exact ⟨rfl, rfl⟩

omit I in
theorem am_pure_eq {α : Type} (a : α) (s : σ) : (Pure.pure a : AM σ α) s = .ok (a, s) := rfl

omit I in
theorem am_unwrap {α : Type} (a : α) (e : CheckError) (s : σ) : (unwrapOr (some a) e : AM σ α) s = .ok (a, s) := rfl

omit I in
theorem am_fail_ne {α : Type} {e : CheckError} {s s' : σ} {v : α} : ¬ ((fail e : AM σ α) s = .ok (v, s')) := by
  intro h; cases h

theorem viewApp_eq {s : σ} {e f a : Handle} (hv : (I.store s).viewE? e = some (.app f a)) :
    viewApp e s = .ok (some (f, a), s) := by
  unfold viewApp getStore
  simp only [bind_assoc, pure_bind]
  rw [am_get_bind, hv]; rfl

theorem viewFVarTy_eq {s : σ} {e i ty : Handle} (hv : (I.store s).viewE? e = some (.fvar i ty)) :
    viewFVarTy e s = .ok (some ty, s) := by
  unfold viewFVarTy getStore
  simp only [bind_assoc, pure_bind]
  rw [am_get_bind, hv]; rfl

/-- The tag `tagOf` answers for a node. -/
def etag : NodeE → ETag
  | .bvar _ => .bvar | .fvar _ _ => .fvar | .sort _ => .sort | .const _ _ => .const | .app _ _ => .app
  | .lam _ _ => .lam | .forallE _ _ => .forallE | .letE _ _ _ => .letE | .natLit _ => .lit
  | .strLit _ => .lit | .proj _ _ _ => .proj

theorem tagOf_eq {s : σ} {e : Handle} {v : NodeE} (hv : (I.store s).viewE? e = some v) :
    Ind.tagOf e s = .ok (etag v, s) := by
  unfold Ind.tagOf getStore
  simp only [bind_assoc, pure_bind]
  rw [am_get_bind, hv]; cases v <;> rfl

theorem tagOf_none {α : Type} {s s' : σ} {e : Handle} {f : ETag → AM σ α} {v : α}
    (hv : (I.store s).viewE? e = none) : ¬ ((Ind.tagOf e >>= f) s = .ok (v, s')) := by
  intro h
  unfold Ind.tagOf getStore at h
  simp only [bind_assoc, pure_bind] at h
  rw [am_get_bind, hv] at h
  cases h

/-- **`getAppFn` only reads.** -/
theorem getAppFn_ro : ∀ (n : Nat) (e : Handle) (s s' : σ) (r : Handle),
    getAppFn n e s = .ok (r, s') → s' = s
  | 0, e, s, s', r, h => by
    simp [getAppFn, fail] at h
    cases h
  | n + 1, e, s, s', r, h => by
    unfold getAppFn at h
    cases hv : (I.store s).viewE? e with
    | none => exact absurd h (tagOf_none hv)
    | some v =>
      rw [am_bind_ok (tagOf_eq hv)] at h
      cases v with
      | app f a =>
        have hc : (etag (NodeE.app f a) == ETag.app) = true := rfl
        simp only [hc, ↓reduceIte] at h
        rw [am_bind_ok (viewApp_eq hv)] at h
        exact getAppFn_ro n f s s' r h
      | _ => simp only [etag, reduceCtorEq, beq_iff_eq, ↓reduceIte] at h; exact (am_pure_inv h).2

/-- **`getAppArgs` only reads, and every argument it answers is a live expression node** (in a well-formed store). -/
theorem getAppArgs_ro : ∀ (n : Nat) (e : Handle) (s s' : σ) (r : List Handle), (I.store s).WF →
    getAppArgs n e s = .ok (r, s') → s' = s ∧ ∀ x ∈ r, LiveE (I.store s) x
  | 0, e, s, s', r, _, h => by
    simp [getAppArgs, fail] at h
    cases h
  | n + 1, e, s, s', r, hwf, h => by
    unfold getAppArgs at h
    cases hv : (I.store s).viewE? e with
    | none => exact absurd h (tagOf_none hv)
    | some v =>
      rw [am_bind_ok (tagOf_eq hv)] at h
      cases v with
      | app f a =>
        have hc : (etag (NodeE.app f a) == ETag.app) = true := rfl
        simp only [hc, ↓reduceIte] at h
        rw [am_bind_ok (viewApp_eq hv)] at h
        obtain ⟨as, s1, h1, h2⟩ := am_bind_inv h
        obtain ⟨hs1, hl⟩ := getAppArgs_ro n f s s1 as hwf h1
        rw [hs1] at h2
        obtain ⟨hr, hs'⟩ := am_pure_inv h2
        refine ⟨hs', fun x hx => ?_⟩
        rw [hr] at hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hl x hx
        · rw [List.mem_singleton] at hx
          subst hx
          have hd := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
          obtain ⟨ex, hex⟩ := Option.isSome_iff_exists.1 hd
          have hd2 := hex
          rw [Store.decodeE.eq_def, hv] at hd2
          simp only at hd2
          split at hd2
          · split at hd2
            · cases hda : (IndCtx.store s).decodeE x with
              | none =>
                rw [hda] at hd2
                cases hfa : (IndCtx.store s).decodeE f <;> rw [hfa] at hd2 <;> cases hd2
              | some ea =>
                obtain ⟨w, hw⟩ := live_of_decodeE (st := IndCtx.store s) (h := x) (by rw [hda]; rfl)
                unfold LiveE Store.viewE?
                rw [hw]; rfl
            · cases hd2
          · cases hd2
      | _ =>
        simp only [etag, reduceCtorEq, beq_iff_eq, ↓reduceIte] at h
        obtain ⟨rfl, rfl⟩ := am_pure_inv h
        exact ⟨rfl, fun x hx => by cases hx⟩

/-- `fvarTypeD` of a free-variable node: its type, the state as it was. -/
theorem fvarTypeD_fvar {s : σ} {e i ty : Handle} (hv : (I.store s).viewE? e = some (.fvar i ty)) :
    fvarTypeD e s = .ok (ty, s) := by
  unfold fvarTypeD
  rw [am_bind_ok (tagOf_eq hv)]
  have hc : (etag (NodeE.fvar i ty) == ETag.fvar) = true := rfl
  simp only [hc, ↓reduceIte]
  rw [am_bind_ok (viewFVarTy_eq hv)]
  rfl

/-- **The walk of `ib_check_struct_doms` answering `true` is a run of `checkStructDomsAt`.** -/
theorem structDomsB_ok (mode : ConLeche.CheckMode) (fe : EnvV) (off : Nat) (fvs doms : List Handle) :
    ∀ (n : Nat) (s s' : σ), Leaf.structDomsB mode fe off fvs doms n s = .ok (true, s') →
      checkStructDomsAt mode fe off fvs doms n s = .ok ((), s')
  | 0, s, s', h => by
    simp only [Leaf.structDomsB] at h
    obtain ⟨-, rfl⟩ := am_pure_inv h
    rfl
  | j + 1, s, s', h => by
    simp only [Leaf.structDomsB] at h
    obtain ⟨a, s1, h1, h⟩ := am_bind_inv h
    obtain ⟨b, s2, h2, h⟩ := am_bind_inv h
    obtain ⟨aT, s3, h3, h⟩ := am_bind_inv h
    obtain ⟨c, s4, h4, h⟩ := am_bind_inv h
    cases c with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases (am_pure_inv h).1
    | true =>
      simp only [↓reduceIte] at h
      have ih := structDomsB_ok mode fe off fvs doms j s4 s' h
      simp only [checkStructDomsAt]
      rw [am_bind_ok h1, am_bind_ok h2, am_bind_ok h3, am_bind_ok h4]
      simp only [↓reduceIte]
      exact ih

/-! ### The two resolution loops, one element at a time -/

/-! ### The whole run -/

end Model

/-! ## Small tools -/

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))`. -/
syntax "xdropS " term : tactic
macro_rules
  | `(tactic| xdropS $h) => `(tactic|
      (have h0 := ConLecheX86.Prove.F7.any_frame $h
       repeat (first
         | exact h0
         | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

theorem zx (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = (BitVec.setWidth 32 w).toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))

section Tools

variable [XHost]

theorem wpS_ent' {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) :
    wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- The access fact of a record of the chunks. -/
theorem roAcc_rd {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hacc : ROAcc R) (h : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  induction R with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hacc.1.sub (8 * o) (8 * rec.length) (by omega)
    · exact ih hacc.2 ⟨c', hc', o, rfl, hl, hr⟩

omit [XHost] in
/-- **Two records of the chunks at one address agree** (the memory holds one word there). -/
theorem ro_agree {R : RO} {a : BitVec 64} {e e' : List (BitVec 64)} {m : Mem 64} {P Q : SepProp}
    (h : InRO R a e) (h' : InRO R a e') (he : P ⊢ ROCells R ∗ Q) (hm : m ⊨ P) (k : Nat) (hk : k < e.length)
    (hk' : k < e'.length) (hs : 8 * k < 2 ^ 64) : e.getD k 0#64 = e'.getD k 0#64 := by
  have e1 : ROCells R ∗ Q ⊢ (a ↦₆₄ᵣ* e) ∗ ((a ↦₆₄ᵣ* e') ∗ (ROCells R ∗ Q)) :=
    SepProp.entails_trans (sepConj_mono_left (SepProp.entails_trans (ro_take h) (sepConj_mono_left (ro_take h'))))
      (by xent)
  have hm2 := SepProp.Satisfies.mono (SepProp.entails_trans he e1) hm
  have hk8 : ((a + BitVec.ofNat 64 (8 * k)) - a).toNat = 8 * k := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  have r1 := MemRd.of_words64RO_in (P := (a ↦₆₄ᵣ* e) ∗ ((a ↦₆₄ᵣ* e') ∗ (ROCells R ∗ Q))) (SepProp.entails_refl _)
    hk8 (by omega) (by omega)
  have r2 := MemRd.of_words64RO_in (P := (a ↦₆₄ᵣ* e) ∗ ((a ↦₆₄ᵣ* e') ∗ (ROCells R ∗ Q)))
    (ws := e') (F := (a ↦₆₄ᵣ* e) ∗ (ROCells R ∗ Q)) (by xent) hk8 (by omega) (by omega)
  obtain ⟨i1, h1, v1⟩ := r1 m hm2
  obtain ⟨i2, h2, v2⟩ := r2 m hm2
  rw [h1] at h2
  cases h2
  have e8 : 8 * k / 8 = k := by omega
  rw [e8] at v1 v2
  rw [← v1, ← v2]

end Tools

/-! ## The cut table -/

section Proof

variable [XHost] (T : TierI)

/-- Member `i` of the block. -/
abbrev sms (x : SumA) : MemberShape := x.p.members.getD x.i default

/-- Its constructor `j`: the common data and the field count `nF`. -/
abbrev sc (x : SumA) : CValH × Nat := (sms x).ctors.getD x.j default

/-- **What the straight part leaves for the loops**: the SHAPE header, the MS and CS entries (records of the
chunks), the first opened telescope `cq` (its W_IB list at `cqL`), the field telescope `xq` (at `xqL`), the spine
buffer `A` (the residual's arguments `xargs`), the family's head `hd`, the model state `σ9` after the spine, the
room's top `rtN`. -/
structure St where
  hdr : List (BitVec 64)
  e : List (BitVec 64)
  cw : List (BitVec 64)
  cq : List Handle × Handle
  cqL : BitVec 64
  xq : List Handle × Handle
  xqL : BitVec 64
  A : BitVec 64
  xargs : List Handle
  hd : Handle
  σ9 : RState
  rtN : BitVec 64

end Proof

end ConLecheX86.Prove.F11.G2.SumCtor
