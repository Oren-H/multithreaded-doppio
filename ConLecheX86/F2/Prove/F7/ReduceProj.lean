-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.F2.Prove.F7.ByteLitC
import ConLecheX86.F2.Prove.F7.ReduceProjC
import ConLecheX86.F2.Prove.F7.ProjLit
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.Env.Contracts
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.Hand.Prove.F7.ProjLazyCode

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.ReduceProj
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open_if_ns ConLecheX86.F2.Prove.F7

/-! ## The code (the text's `reduce_proj.s`, first function) -/

/-- `reduce_proj:` (4 instructions). -/
def b0 : Program := ⸨prog|
reduce_proj:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  cmpb $10, 0(%r15,%rdx,4)
  je reduce_proj__lit⸩

/-- `reduce_proj__nolit:` (4 instructions). -/
def b0n : Program := ⸨prog|
reduce_proj__nolit:
  movl %edx, %r9d
  xorl %r10d, %r10d
  cmpb $5, 0(%r15,%r9,4)
  jne reduce_proj__head⸩

/-- `reduce_proj__walk:` (4 instructions). -/
def b1 : Program := ⸨prog|
reduce_proj__walk:
  movl 4(%r15,%r9,4), %r9d
  addq $1, %r10
  cmpb $5, 0(%r15,%r9,4)
  je reduce_proj__walk⸩

/-- `reduce_proj__head:` (19 instructions). -/
def b2 : Program := ⸨prog|
reduce_proj__head:
  cmpb $4, 0(%r15,%r9,4)
  jne reduce_proj__none
  movl 16(%r15,%rdi,4), %eax
  testl %eax, %eax
  je reduce_proj__fp0
  movq 1248(%r14), %rcx
  leaq (%rcx,%rax,8), %r11
  cmpb $4, 0(%r11)
  jne reduce_proj__fp0
  movl 40(%r11), %eax
  testl %eax, %eax
  je reduce_proj__fp0
  leaq (%rcx,%rax,8), %rax
  movl 4(%rax), %r8d
  cmpq %r8, %rsi
  jae reduce_proj__fp0
  movq %rax, %rdi
  movl 12(%r11), %eax
  movl (%rcx,%rax,8), %r8d⸩

/-- `reduce_proj__hit:` (17 instructions). -/
def b2h : Program := ⸨prog|
reduce_proj__hit:
  movl 8(%r15,%r9,4), %ecx
  cmpl 0(%rdi), %ecx
  jne reduce_proj__none
  movl 4(%rdi), %eax
  movl 8(%rdi), %r11d
  addq %r11, %rax
  cmpq %rax, %r10
  jne reduce_proj__none
  movl 12(%r15,%r9,4), %eax
  movq 8(%r15,%rax,4), %rax
  cmpq %r8, %rax
  jne reduce_proj__none
  movl 4(%rdi), %eax
  subq %rsi, %rax
  subq $1, %rax
  testq %rax, %rax
  je reduce_proj__take⸩

/-- `reduce_proj__step:` (3 instructions). -/
def b3 : Program := ⸨prog|
reduce_proj__step:
  movl 4(%r15,%rdx,4), %edx
  subq $1, %rax
  jne reduce_proj__step⸩

/-- `reduce_proj__take:` (7 instructions). -/
def b4 : Program := ⸨prog|
reduce_proj__take:
  movl 8(%r15,%rdx,4), %esi
  movl %ecx, %edi
  movl 16(%r15,%rdi,4), %eax
  testl %eax, %eax
  je reduce_proj__ef_a0
  movq 1248(%r14), %rdx
  leaq (%rdx,%rax,8), %rax⸩

/-- `reduce_proj__ef_a_k:` (5 instructions). -/
def b4k : Program := ⸨prog|
reduce_proj__ef_a_k:
  cmpb $5, 0(%rax)
  jne reduce_proj__none
  movl 16(%rax), %edx
  testq %r10, %r10
  je reduce_proj__ok⸩

/-- `reduce_proj__peel:` (5 instructions). -/
def b5 : Program := ⸨prog|
reduce_proj__peel:
  cmpb $7, 0(%r15,%rdx,4)
  jne reduce_proj__none
  movl 8(%r15,%rdx,4), %edx
  subq $1, %r10
  jne reduce_proj__peel⸩

/-- `reduce_proj__ok:` (2 instructions). -/
def b6 : Program := ⸨prog|
reduce_proj__ok:
  movl %esi, %eax
  retq⸩

/-- `reduce_proj__none:` (2 instructions). -/
def b7 : Program := ⸨prog|
reduce_proj__none:
  xorl %eax, %eax
  retq⸩

/-- `reduce_proj__fp0:` (4 instructions). -/
def b8 : Program := ⸨prog|
reduce_proj__fp0:
  xorl %eax, %eax
  xorl %edx, %edx
  xorl %ecx, %ecx
  jmp reduce_proj__none⸩

/-- `reduce_proj__lit:` (1 instruction): the literal's projection, in this call's place. -/
def bL : Program := ⸨prog|
reduce_proj__lit:
  jmp lit_proj⸩

/-- `reduce_proj__ef_a0:` (10 instructions). -/
def b9 : Program := ⸨prog|
reduce_proj__ef_a0:
  pushq %rsi
  pushq %r10
  subq $8, %rsp
  callq env_find
  addq $8, %rsp
  popq %r10
  popq %rsi
  testq %rax, %rax
  je reduce_proj__none
  jmp reduce_proj__ef_a_k⸩

def code : Program := b0 ++ b0n ++ b1 ++ b2 ++ b2h ++ b3 ++ b4 ++ b4k ++ b5 ++ b6 ++ b7 ++ b8 ++ bL ++ b9

/-! ## The model's runs -/

theorem readS_run {α : Type} {σ : RState} {f : Store → Option α} {a : α} (h : f σ.store = some a) :
    Red.readS f σ = .ok (a, σ) := by
  simp [Red.readS, h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
    StateT.pure, Except.pure, Except.bind]

theorem findProj_run {fe : EnvV} {σ : RState} {sn i : Nat} :
    Red.findProj fe sn i σ = .ok (fe.findProjV σ.store sn i, σ) := by
  simp [Red.findProj, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
    StateT.pure, Except.pure, Except.bind]

theorem findC_run {fe : EnvV} {σ : RState} {n : Nat} :
    Red.findC fe n σ = .ok (fe.findV σ.store n, σ) := by
  simp [Red.findC, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
    StateT.pure, Except.pure, Except.bind]

theorem cert_ctor {fe : EnvV} {σ : RState} {kk : Nat} {args : List Handle} {cv : CValH} {a b c : Nat}
    (hf : fe.findV σ.store kk = some (.ctorInfo cv a b c)) :
    projCertH fe kk args σ = .ok ((Red.peelPisS σ.store args.length cv.type).isSome, σ) := by
  unfold projCertH
  rw [RM.bind_ok findC_run, hf]
  simp [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
    StateT.pure, Except.pure, Except.bind]

theorem cert_other {fe : EnvV} {σ : RState} {kk : Nat} {args : List Handle}
    (hf : ∀ cv a b c, fe.findV σ.store kk ≠ some (.ctorInfo cv a b c)) :
    projCertH fe kk args σ = .ok (false, σ) := by
  unfold projCertH
  rw [RM.bind_ok findC_run]
  cases h : fe.findV σ.store kk with
  | none => rfl
  | some ciF2 =>
    cases ciF2 with
    | ctorInfo cv a b c => exact absurd h (hf cv a b c)
    | _ => rfl

variable {fe : EnvV} {σ σ₁ : RState} {sn i c e' : Nat}

/-- The walk starts at `c` itself, in the entry's state: `c` is no literal of bytes. -/
def Start (c : Handle) (σ : RState) (e' : Handle) (σ₁ : RState) : Prop :=
  e' = c ∧ σ₁ = σ ∧ ∃ v, σ.store.viewE? c = some v ∧ ∀ w, v ≠ .strLit w

/-- On a node whose tag byte is not 10. -/
theorem start_of_tag {σ : RState} {us : List (BitVec 32)} {c : Handle}
    (har : ArenaOK2 σ.store us) (hl : LiveE σ.store c)
    (ht : (BitVec.setWidth 8 (us.getD c 0#32) == 10#8) = false) : Start c σ c σ := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  exact ⟨rfl, rfl, v, hv, ConLecheX86.F2.Prove.F7.ProjLit.not_strLit_of_tag har hv ht⟩

/-- `reduceProjCoreH` at a scrutinee that is no literal of bytes: the projection table's lookup and what follows it. -/
noncomputable def coreRest (fe : EnvV) (sn : Handle) (i : Nat) (c : Handle) : RM (Option Handle) := do
  match ← Red.findProj fe sn i with
  | some entry =>
    match ← Red.view (← Red.appFn c) with
    | .const kk us => do
      let args ← Red.appArgs c
      let nus ← Red.lsLen us
      if kk == entry.ctor ∧ i < entry.numFields ∧
          args.length = entry.numParams + entry.numFields ∧ nus = entry.levelParams.length then do
        let arg ← match args[entry.numParams + i]? with
          | some a => pure a
          | none => Red.mkEF2 (.bvar 0)
        if ← projCertH fe kk args then pure (some arg) else pure none
      else pure none
    | _ => pure none
  | none => pure none

theorem core_start (hp : Start c σ e' σ₁) : reduceProjCoreHF2 fe sn i c σ = coreRest fe sn i e' σ₁ := by
  obtain ⟨rfl, rfl, v, hv, hn⟩ := hp
  unfold reduceProjCoreHF2
  rw [RM.bind_ok (ProjLit.view_run hv)]
  cases v <;> first | rfl | exact absurd rfl (hn _)

/-- At a literal of bytes the answer is the literal's projection. -/
theorem core_lit {w : Nat} (hv : σ.store.viewE? c = some (.strLit w)) :
    reduceProjCoreHF2 fe sn i c σ = Red.litProjHF2 fe sn i w σ := by
  unfold reduceProjCoreHF2
  rw [RM.bind_ok (ProjLit.view_run hv)]

theorem run_none (hp : Start c σ e' σ₁) (hfp : fe.findProjV σ₁.store sn i = none) :
    reduceProjCoreHF2 fe sn i c σ = .ok (none, σ₁) := by
  rw [core_start hp]
  unfold coreRest
  rw [RM.bind_ok findProj_run, hfp]
  rfl

theorem appFn_run {σ : RState} {e h : Nat} (hfn : Red.appFnS σ.store e = some h) : Red.appFn e σ = .ok (h, σ) :=
  readS_run (f := fun st => Red.appFnS st e) hfn

theorem appArgs_run {σ : RState} {e : Nat} {args : List Handle} (ha : Red.appArgsAccS σ.store e [] = some args) :
    Red.appArgs e σ = .ok (args, σ) :=
  readS_run (f := fun st => Red.appArgsAccS st e []) ha

theorem lsLen_run {σ : RState} {us n : Nat} (hu : σ.store.lsLen? us = some n) : Red.lsLen us σ = .ok (n, σ) :=
  readS_run (f := fun st => st.lsLen? us) hu

theorem run_notconst {en : ProjEntryH} {h : Nat} {v : NodeE}
    (hp : Start c σ e' σ₁) (hfp : fe.findProjV σ₁.store sn i = some en)
    (hfn : Red.appFnS σ₁.store e' = some h) (hv : σ₁.store.viewE? h = some v) (hnc : ∀ kk us, v ≠ .const kk us) :
    reduceProjCoreHF2 fe sn i c σ = .ok (none, σ₁) := by
  rw [core_start hp]
  unfold coreRest
  rw [RM.bind_ok findProj_run, hfp]
  simp only
  rw [RM.bind_ok (appFn_run hfn), RM.bind_ok (ProjLit.view_run hv)]
  cases v <;> first | rfl | exact absurd rfl (hnc _ _)

/-- A head that is not a constant: the model answers none, whatever `findProjV` gives. -/
theorem run_notconst0 {h : Nat} {v : NodeE}
    (hp : Start c σ e' σ₁)
    (hfn : Red.appFnS σ₁.store e' = some h) (hv : σ₁.store.viewE? h = some v) (hnc : ∀ kk us, v ≠ .const kk us) :
    reduceProjCoreHF2 fe sn i c σ = .ok (none, σ₁) := by
  cases hfp : fe.findProjV σ₁.store sn i with
  | none => exact run_none hp hfp
  | some en => exact run_notconst hp hfp hfn hv hnc

theorem run_condfalse {en : ProjEntryH} {h kk us nus : Nat} {args : List Handle}
    (hp : Start c σ e' σ₁) (hfp : fe.findProjV σ₁.store sn i = some en)
    (hfn : Red.appFnS σ₁.store e' = some h) (hv : σ₁.store.viewE? h = some (.const kk us))
    (ha : Red.appArgsAccS σ₁.store e' [] = some args) (hu : σ₁.store.lsLen? us = some nus)
    (hc : ¬(kk = en.ctor ∧ i < en.numFields ∧ args.length = en.numParams + en.numFields ∧
          nus = en.levelParams.length)) :
    reduceProjCoreHF2 fe sn i c σ = .ok (none, σ₁) := by
  rw [core_start hp]
  unfold coreRest
  rw [RM.bind_ok findProj_run, hfp]
  simp only
  rw [RM.bind_ok (appFn_run hfn), RM.bind_ok (ProjLit.view_run hv)]
  simp only
  rw [RM.bind_ok (appArgs_run ha), RM.bind_ok (lsLen_run hu)]
  simp only [beq_iff_eq]
  rw [if_neg hc]
  rfl

theorem run_take {en : ProjEntryH} {h kk us nus a : Nat} {args : List Handle} {b : Bool}
    (hp : Start c σ e' σ₁) (hfp : fe.findProjV σ₁.store sn i = some en)
    (hfn : Red.appFnS σ₁.store e' = some h) (hv : σ₁.store.viewE? h = some (.const kk us))
    (ha : Red.appArgsAccS σ₁.store e' [] = some args) (hu : σ₁.store.lsLen? us = some nus)
    (hc : kk = en.ctor ∧ i < en.numFields ∧ args.length = en.numParams + en.numFields ∧
          nus = en.levelParams.length)
    (hget : args[en.numParams + i]? = some a) (hcert : projCertH fe kk args σ₁ = .ok (b, σ₁)) :
    reduceProjCoreHF2 fe sn i c σ = .ok (if b then some a else none, σ₁) := by
  rw [core_start hp]
  unfold coreRest
  rw [RM.bind_ok findProj_run, hfp]
  simp only
  rw [RM.bind_ok (appFn_run hfn), RM.bind_ok (ProjLit.view_run hv)]
  simp only
  rw [RM.bind_ok (appArgs_run ha), RM.bind_ok (lsLen_run hu)]
  simp only [beq_iff_eq]
  rw [if_pos hc, hget]
  show (projCertH fe kk args >>= fun x => if x = true then pure (some a) else pure none) σ₁ = _
  rw [RM.bind_ok hcert]
  cases b <;> rfl

/-! ## Store facts: tags, the spine's arguments, the binders, the level list -/

theorem tag8_val {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 8 (us.getD h 0#32) = BitVec.ofNat 8 (tagOf (.e e)) :=
  ConLecheX86.F2.Prove.F7.ProjLit.tag8 har hv

theorem tag8_is {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) {c : Nat} (hc : c < 256) (h8 : BitVec.setWidth 8 (us.getD h 0#32) = BitVec.ofNat 8 c) :
    tagOf (.e e) = c := by
  rw [tag8_val har hv] at h8
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]
  have := congrArg BitVec.toNat h8
  simp only [BitVec.toNat_ofNat] at this
  lia

theorem tag8_not {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) {c : Nat} (hc : c < 256)
    (h8 : (BitVec.setWidth 8 (us.getD h 0#32) == BitVec.ofNat 8 c) = false) : tagOf (.e e) ≠ c := by
  rw [tag8_val har hv] at h8
  intro he
  rw [he] at h8
  simp at h8

theorem live_of_decode {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) : LiveE st h := by
  rw [Store.decodeE.eq_def] at hd
  unfold LiveE
  cases hvb : st.viewE? h with
  | none => rw [hvb] at hd; simp at hd
  | some _ => rfl

theorem forall_kids2 {st : Store} (hwf : st.WF) {h ty b : Nat} (hv : st.viewE? h = some (.forallE ty b)) :
    ty < h ∧ b < h ∧ LiveE st ty ∧ LiveE st b := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE'
  obtain ⟨et, eb, ht, hb, rfl⟩ := ConLecheX86.Link.opt2_eq_some.1 hE'
  obtain ⟨ty', b', hv', hty, hbb, -, -⟩ := ConLecheX86.Link.decodeE_forallE_inv hE
  rw [hv] at hv'
  cases hv'
  exact ⟨hty, hbb, live_of_decode (by rw [ht]; rfl), live_of_decode (by rw [hb]; rfl)⟩

theorem acc_none {st : Store} {h : Handle} (hv : st.viewE? h = none) (acc : List Handle) :
    Red.appArgsAccS st h acc = none := by
  rw [Red.appArgsAccS, hv]

/-- The accumulator of `appArgsAccS` is appended at the end. -/
theorem acc_map (st : Store) (h : Handle) : ∀ (acc : List Handle),
    Red.appArgsAccS st h acc = (Red.appArgsAccS st h []).map (· ++ acc) := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc
    cases hv : st.viewE? h with
    | none => rw [acc_none hv, acc_none hv]; rfl
    | some v =>
      by_cases hap : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hap
        by_cases hf : f < h
        · rw [ConLecheX86.Prove.F5.Spine.appArgsAccS_app hv hf, ConLecheX86.Prove.F5.Spine.appArgsAccS_app hv hf,
            ih f hf (a :: acc), ih f hf [a]]
          cases Red.appArgsAccS st f [] <;> simp
        · rw [Red.appArgsAccS, hv, Red.appArgsAccS, hv]; simp [hf]
      · have hna : ∀ f a, v ≠ .app f a := fun f a he => hap ⟨f, a, he⟩
        rw [ConLecheX86.Prove.F5.Spine.appArgsAccS_other hv hna, ConLecheX86.Prove.F5.Spine.appArgsAccS_other hv hna]
        simp

/-- One step towards the head: a spine with a nonempty argument list is an app node whose function child has
the list without its last element. -/
theorem step_split {st : Store} {cur : Handle} {L : List Handle} (h : Red.appArgsAccS st cur [] = some L)
    (hL : L ≠ []) :
    ∃ f a L', st.viewE? cur = some (.app f a) ∧ f < cur ∧ Red.appArgsAccS st f [] = some L' ∧ L = L' ++ [a] := by
  cases hv : st.viewE? cur with
  | none => rw [acc_none hv] at h; cases h
  | some v =>
    by_cases hap : ∃ f a, v = .app f a
    · obtain ⟨f, a, rfl⟩ := hap
      by_cases hf : f < cur
      · rw [ConLecheX86.Prove.F5.Spine.appArgsAccS_app hv hf, acc_map] at h
        cases hf' : Red.appArgsAccS st f [] with
        | none => rw [hf'] at h; cases h
        | some L' =>
          rw [hf'] at h
          simp only [Option.map_some, Option.some.injEq] at h
          exact ⟨f, a, L', rfl, hf, hf', h.symm⟩
      · rw [Red.appArgsAccS, hv] at h; simp [hf] at h
    · have hna : ∀ f a, v ≠ .app f a := fun f a he => hap ⟨f, a, he⟩
      rw [ConLecheX86.Prove.F5.Spine.appArgsAccS_other hv hna] at h
      cases h
      exact absurd rfl hL

theorem peel_forall {st : Store} {h a b : Handle} (hv : st.viewE? h = some (.forallE a b)) (r : Nat) :
    Red.peelPisS st (r + 1) h = Red.peelPisS st r b := by
  simp only [Red.peelPisS, hv]

theorem peel_other {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hn : ∀ a b, v ≠ .forallE a b) (r : Nat) : Red.peelPisS st (r + 1) h = none := by
  simp only [Red.peelPisS, hv]
  cases v <;> first | rfl | exact absurd rfl (hn _ _)

theorem node_of_decodeN' {st : Store} {h : Handle} {n : ConLeche.Name} (hd : st.decodeN h = some n) :
    ∃ v, st.node? h = some (.n v) := by
  have := ConLecheX86.Link.decodeN_inv hd
  cases n with
  | anonymous => exact ⟨_, ConLecheX86.Link.node?_of_viewN this⟩
  | str p x =>
    obtain ⟨ph, xh, hv, -⟩ := this
    exact ⟨_, ConLecheX86.Link.node?_of_viewN hv⟩
  | num p k =>
    obtain ⟨ph, hv, -⟩ := this
    exact ⟨_, ConLecheX86.Link.node?_of_viewN hv⟩

/-- The level list of a live const node: its count word and its length. -/
theorem const_ls {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h kk us : Nat}
    (hv : st.viewE? h = some (.const kk us)) :
    ∃ l : List Handle, st.viewLs? us = some l ∧ u64At img.us (us + 2) = BitVec.ofNat 64 l.length ∧
      us + 4 ≤ img.us.length ∧ us < 2 ^ 32 ∧ kk < 2 ^ 32 ∧ ∃ v, st.node? kk = some (.n v) := by
  have hn := ConLecheX86.Prove.F5.Spine.node_of_viewE hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  have hd := hok.wf.decodes h ent hent
  rw [hev] at hd
  change (st.decodeE h).isSome at hd
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  rw [Store.decodeE.eq_def, hv] at hE
  simp only at hE
  obtain ⟨N, U, hN, hU, -⟩ := ConLecheX86.Link.opt2_eq_some.mp hE
  have hU' : (st.decodeLs us).isSome := by
    unfold below at hU; split at hU
    · rw [hU]; rfl
    · cases hU
  have hN' : (st.decodeN kk).isSome := by
    unfold below at hN; split at hN
    · rw [hN]; rfl
    · cases hN
  unfold Store.decodeLs at hU'
  cases hls : st.viewLs? us with
  | none => rw [hls] at hU'; simp at hU'
  | some l =>
    have hn2 := ConLecheX86.Link.node?_of_viewLs hls
    obtain ⟨ent2, hent2, hev2⟩ := node?_eq_some hn2
    obtain ⟨-, hF⟩ := hok.arena.node us ent2 hent2
    rw [hev2] at hF
    have h1 := hok.wf2.span us ent2 hent2
    have h2 : 4 ≤ ent2.node.units := by
      rw [hev2]
      have := two_le_words (Node.ls l)
      simp only [Node.units, Node.small, Bool.false_eq_true, ite_false]
      lia
    have h3 := hok.wf2.top_le
    have h4 := hok.wf2.cap_le
    have h5 := hok.arena.len
    obtain ⟨Nn, hNn'⟩ := Option.isSome_iff_exists.mp hN'
    have hNn : ∃ v, st.node? kk = some (.n v) := node_of_decodeN' hNn'
    obtain ⟨vn, hvn⟩ := hNn
    have hkk := (handle_bounds hok.wf hvn).2
    refine ⟨l, rfl, hF.1, ?_, ?_, hkk, vn, hvn⟩ <;> simp only [Handle] at h1 ⊢ <;> lia

theorem app_kids2 {st : Store} (hwf : st.WF) {h f a : Nat} (hv : st.viewE? h = some (.app f a)) :
    f < h ∧ a < h ∧ LiveE st f ∧ LiveE st a := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE'
  obtain ⟨ef, ea, hf, ha, rfl⟩ := ConLecheX86.Link.opt2_eq_some.1 hE'
  obtain ⟨f', a', hv', hff, haa, -, -⟩ := ConLecheX86.Link.decodeE_app_inv hE
  rw [hv] at hv'
  cases hv'
  exact ⟨hff, haa, live_of_decode (by rw [hf]; rfl), live_of_decode (by rw [ha]; rfl)⟩

/-- One step of the step loop: the spine whose arguments are the first `m + 1` of `args` is an app node whose
argument is `args[m]` and whose function has the first `m`. -/
theorem step_take {st : Store} {cur : Handle} {args : List Handle} {m : Nat} (hm : m < args.length)
    (h : Red.appArgsAccS st cur [] = some (args.take (m + 1))) :
    ∃ f, st.viewE? cur = some (.app f args[m]) ∧ f < cur ∧ Red.appArgsAccS st f [] = some (args.take m) := by
  have hne : args.take (m + 1) ≠ [] := by
    intro h0
    have := congrArg List.length h0
    simp only [List.length_take, List.length_nil] at this
    lia
  obtain ⟨f, a, L', hv, hf, hL', hL⟩ := step_split h hne
  rw [List.take_add_one, List.getElem?_eq_getElem hm] at hL
  simp only [Option.toList_some] at hL
  obtain ⟨h1, h2⟩ := List.append_inj' hL rfl
  simp only [List.cons.injEq, and_true] at h2
  rw [← h2] at hv
  exact ⟨f, hv, hf, by rw [hL', h1]⟩

/-- The two words of a CREC that `reduce_proj` reads (the kind byte at `0(%rax)`, the type at `16(%rax)`) split
out of one list of the environment's cells. -/
theorem crec_words (base rax : BitVec 64) (ws : List (BitVec 64)) (o : Nat) (ho : o + 2 < ws.length)
    (hax : rax = base + BitVec.ofNat 64 (8 * o)) :
    ∃ Rest : SepProp, (base ↦₆₄* ws) = (rax ↦₆₄ ws.getD o 0#64) ∗ ((rax + 16#64) ↦₆₄ ws.getD (o + 2) 0#64) ∗ Rest := by
  have h1 : 1 < (ws.drop (o + 1)).length := by simp only [List.length_drop]; lia
  refine ⟨((rax + 8#64) ↦₆₄* (ws.drop (o + 1)).take 1) ∗ ((base ↦₆₄* ws.take o) ∗
    ((rax + 8#64 + BitVec.ofNat 64 (8 * 1) + 8#64) ↦₆₄* (ws.drop (o + 1)).drop (1 + 1))), ?_⟩
  rw [words_cell base ws o (by lia), ← hax, words_cell (rax + 8#64) (ws.drop (o + 1)) 1 h1]
  have e : rax + 8#64 + BitVec.ofNat 64 (8 * 1) = rax + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have g : (ws.drop (o + 1)).getD 1 0#64 = ws.getD (o + 2) 0#64 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [e, g]
  ac_rfl

/-- **The CREC `env_find` found, as two cells**: its kind byte and its type word, with the read rights. -/
theorem crec_cells [XHost] {st : Store} {fe : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH} {rax rdx : BitVec 64}
    (S : BitVec 64) (hr : EnvRep st fe img e) (ha : EnvAcc e) (h : CRecAt e c rax rdx) :
    ∃ (w0 w2 : BitVec 64) (Rest : SepProp),
      EnvCells S e = (rax ↦₆₄ w0) ∗ ((rax + 16#64) ↦₆₄ w2) ∗ Rest ∧
      w0.toNat % 256 = ckOf c ∧ fld w2 0 32 = c.cv.type ∧ RdOK rax 8 ∧ RdOK (rax + 16#64) 8 := by
  obtain ⟨o, ⟨h1, -, hc⟩ | ⟨h1, -, hc⟩⟩ := h
  · have hl := hc.1
    have := hr.et_le
    have hg := hr.eb_geom
    obtain ⟨Rest, hR⟩ := crec_words e.eb rax e.ews o (by lia) h1
    have hk := hc.kind
    unfold kindOf ConLecheX86.Prove.Store.fld at hk
    have hsub : (rax - e.eb).toNat = 8 * o := by
      rw [show rax - e.eb = BitVec.ofNat 64 (8 * o) by rw [h1]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat]; lia
    have hsub2 : (rax + 16#64 - e.eb).toNat = 8 * o + 16 := by
      rw [h1, show e.eb + BitVec.ofNat 64 (8 * o) + 16#64 - e.eb = BitVec.ofNat 64 (8 * o + 16) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        BitVec.toNat_ofNat]; lia
    refine ⟨_, _, (((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb)) ∗ Rest ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws), ?_,
      by simpa using hk, hc.2.2.2.1, RdOK.within_wr ha.1 (by lia), RdOK.within_wr ha.1 (by lia)⟩
    simp only [EnvCells, hR, sepConj_assoc]
    ac_rfl
  · have hl := hc.1
    have := hr.rt_le
    have hg := hr.rb_geom
    obtain ⟨Rest, hR⟩ := crec_words e.rb rax e.rws o (by lia) h1
    have hk := hc.kind
    unfold kindOf ConLecheX86.Prove.Store.fld at hk
    have hsub : (rax - e.rb).toNat = 8 * o := by
      rw [show rax - e.rb = BitVec.ofNat 64 (8 * o) by rw [h1]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat]; lia
    have hsub2 : (rax + 16#64 - e.rb).toNat = 8 * o + 16 := by
      rw [h1, show e.rb + BitVec.ofNat 64 (8 * o) + 16#64 - e.rb = BitVec.ofNat 64 (8 * o + 16) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        BitVec.toNat_ofNat]; lia
    refine ⟨_, _, (((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb)) ∗ Rest ∗ (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws), ?_,
      by simpa using hk, hc.2.2.2.1, RdOK.within_wr ha.2.2.2 (by lia), RdOK.within_wr ha.2.2.2 (by lia)⟩
    simp only [EnvCells, hR, sepConj_assoc]
    ac_rfl

/-! ## The cut table -/

section Region

variable (W : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

/-- The image `x1`, state `σ1`, fuel `φ1` and node `e'` the walk starts at (the entry's, and `c`: `Start`), and the
projection table `tb` at word `p` of ENV. -/
structure G where
  x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)
  σ1 : RState
  φ1 : Nat
  e' : Handle
  tb : ProjTableH
  p : Nat

/-- The environment image of the ghost. -/
def G.en {W : KView} [XHost] (g : G W) : EnvImg := g.x1.env

/-- What holds from the end of the entry block to the return (but the memory and the cut's own registers). -/
def Base (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RPArgs) (t : MachineData) (g : G W) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec ∧ s.df = false ∧ Kept t s ∧ Kraken.X64.SysV.SavedRegs t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
  x.φ ≤ n ∧ x.φ ≤ fuelTop ∧ x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧
  KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe g.x1 g.σ1 ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x g.x1 ∧ x.σ.store.Ext g.σ1.store ∧
  g.φ1 ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store g.σ1.store x.x.img g.x1.img ∧
  Start x.a.c x.σ g.e' g.σ1 ∧ LiveE g.σ1.store g.e' ∧
  x.fe.findProjV g.σ1.store x.a.sn x.a.i = some (g.tb.entryH x.a.i) ∧ x.a.i < g.tb.numFields ∧
  fld (g.en.ews.getD g.p 0) 0 32 = g.tb.ctor ∧ fld (g.en.ews.getD g.p 0) 32 32 = g.tb.numFields ∧
  fld (g.en.ews.getD (g.p + 1) 0) 0 32 = g.tb.numParams ∧ g.p + 2 ≤ g.en.ews.length

/-- The registers of the hit and the step: `rdi` = the table, `rsi` = i, `r8` = the level count. -/
def Regs1 (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RPArgs) (g : G W) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec = g.en.eb + BitVec.ofNat 64 (8 * g.p) ∧ s.regs.rsi.toBitVec.toNat = x.a.i ∧
  s.regs.r8.toBitVec.toNat = g.tb.levelParams.length

/-- The head facts the step and the peel carry: the spine's head `h` is `const kk us`, its arguments `args`,
`us` has `nus` levels, and the three comparisons of the text hold. -/
def Head (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RPArgs) (g : G W) (h kk us nus : Nat) (args : List Handle) : Prop :=
  Red.appFnS g.σ1.store g.e' = some h ∧ g.σ1.store.viewE? h = some (.const kk us) ∧
  Red.appArgsAccS g.σ1.store g.e' [] = some args ∧ g.σ1.store.lsLen? us = some nus ∧
  kk = g.tb.ctor ∧ args.length = g.tb.numParams + g.tb.numFields ∧ nus = g.tb.levelParams.length ∧
  args.length < 2 ^ 32 ∧ kk < 2 ^ 32

/-- The memory in the body: the return cell at `rsp`, the cells at the image `x1` and fuel `φ`, the stack area
below `rsp`, the caller's frame. -/
def BodyMem (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RPArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ : Nat) (s : MachineData) : SepProp :=
  (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x1 ∗ KnotWords x.S x.lim φ x.e ∗
      memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)

/-- What holds at the join `reduce_proj__nolit` (but the memory): `Base`'s facts before the table's lookup, at the
image `x1`, state `σ1`, fuel `φ1` and node `e'` the walk starts at (`Start`); `rdi` = `sn`, `rsi` = `i`, `rdx` = `e'`, and
`sn` is a name node at `σ1`. -/
def Mid (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RPArgs) (t : MachineData) (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (σ1 : RState) (φ1 : Nat) (e' : Handle)
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec ∧ s.df = false ∧ Kept t s ∧ Kraken.X64.SysV.SavedRegs t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
  x.φ ≤ n ∧ x.φ ≤ fuelTop ∧ x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧
  KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x1 σ1 ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x1 ∧ x.σ.store.Ext σ1.store ∧
  φ1 ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ1.store x.x.img x1.img ∧
  Start x.a.c x.σ e' σ1 ∧ LiveE σ1.store e' ∧
  s.regs.rdi.toBitVec.toNat = x.a.sn ∧ s.regs.rsi.toBitVec.toNat = x.a.i ∧ s.regs.rdx.toBitVec.toNat = e' ∧
  ∃ v, σ1.store.node? x.a.sn = some (.n v)

inductive Cut
  | entry
  /-- `reduce_proj__nolit`: the image, state, fuel and node the walk starts at -/
  | join (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (σ1 : RState) (φ1 : Nat) (e' : Handle)
  /-- `reduce_proj__walk`: the walk's body, at an application `cur` -/
  | walk (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (σ1 : RState) (φ1 : Nat) (e' : Handle) (cur : Nat)
      (acc : List Handle)
  /-- `reduce_proj__head`: the spine's head `cur` (not an application) -/
  | head (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (σ1 : RState) (φ1 : Nat) (e' : Handle) (cur : Nat)
      (acc : List Handle)
  /-- `reduce_proj__hit`: a constant head `cur`, the table found, its level count in `r8` -/
  | hit (g : G W) (cur : Nat) (acc : List Handle)
  /-- `reduce_proj__step`: the step loop's body, `s ≥ 1` steps left -/
  | step (g : G W) (h kk us nus : Nat) (args : List Handle) (cur s : Nat)
  /-- `reduce_proj__take`: at the field's argument's application -/
  | take (g : G W) (h kk us nus : Nat) (args : List Handle) (cur : Nat)
  /-- `reduce_proj__ef_a_k`: `env_find`'s answer for the constructor `kk` found, at fuel `φ2` -/
  | efk (g : G W) (h kk us nus : Nat) (args : List Handle) (a : Nat) (φ2 : Nat)
  /-- `reduce_proj__peel`: the peel loop's body, `r ≥ 1` binders left -/
  | peel (g : G W) (h kk us nus : Nat) (args : List Handle) (a : Nat) (cv : CValH) (np nf ind : Nat) (φ2 : Nat)
      (cur r : Nat)

def WalkPre (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RPArgs) (t : MachineData)
    (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (σ1 : RState) (φ1 : Nat) (e' : Handle) (cur : Nat)
    (acc : List Handle) (s : MachineData) : Prop :=
  Mid W n x t x1 σ1 φ1 e' s ∧ s.regs.r9.toBitVec.toNat = cur ∧
  s.regs.r10.toBitVec.toNat = acc.length ∧ Red.appFnS σ1.store e' = Red.appFnS σ1.store cur ∧
  Red.appArgsAccS σ1.store e' [] = Red.appArgsAccS σ1.store cur acc ∧ LiveE σ1.store cur ∧
  acc.length + cur ≤ e'

/-- At the head's tests: the table, the spine walked to its constant head `cur`. -/
def HitPre (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RPArgs) (t : MachineData) (g : G W)
    (cur : Nat) (acc : List Handle) (s : MachineData) : Prop :=
  Base W n x t g s ∧ Regs1 W x g s ∧ s.regs.rdx.toBitVec.toNat = g.e' ∧ s.regs.r9.toBitVec.toNat = cur ∧
  s.regs.r10.toBitVec.toNat = acc.length ∧ Red.appFnS g.σ1.store g.e' = Red.appFnS g.σ1.store cur ∧
  Red.appArgsAccS g.σ1.store g.e' [] = Red.appArgsAccS g.σ1.store cur acc ∧ LiveE g.σ1.store cur ∧
  acc.length + cur ≤ g.e' ∧ ∃ kk us, g.σ1.store.viewE? cur = some (.const kk us)

def cuts (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RPArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut W) where
  lab
    | .entry => "reduce_proj"
    | .join .. => "reduce_proj__nolit"
    | .walk .. => "reduce_proj__walk"
    | .head .. => "reduce_proj__head"
    | .hit .. => "reduce_proj__hit"
    | .step .. => "reduce_proj__step"
    | .take .. => "reduce_proj__take"
    | .efk .. => "reduce_proj__ef_a_k"
    | .peel .. => "reduce_proj__peel"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ConLecheX86.F2.Prove.F7.rpC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).args x s ∧
        (ConLecheX86.F2.Prove.F7.rpC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).acc x s
    | .join x1 σ1 φ1 e' => fun s => Mid W n x t x1 σ1 φ1 e' s
    | .walk x1 σ1 φ1 e' cur acc => fun s => WalkPre W n x t x1 σ1 φ1 e' cur acc s ∧
        ∃ f a, σ1.store.viewE? cur = some (.app f a)
    | .head x1 σ1 φ1 e' cur acc => fun s => WalkPre W n x t x1 σ1 φ1 e' cur acc s ∧
        ∀ f a, σ1.store.viewE? cur ≠ some (.app f a)
    | .hit g cur acc => fun s => HitPre W n x t g cur acc s
    | .step g h kk us nus args cur s' => fun s => Base W n x t g s ∧ Regs1 W x g s ∧
        Head W x g h kk us nus args ∧ s.regs.r10.toBitVec.toNat = args.length ∧
        s.regs.rcx.toBitVec.toNat = kk ∧ s.regs.rdx.toBitVec.toNat = cur ∧ s.regs.rax.toBitVec.toNat = s' ∧
        Red.appArgsAccS g.σ1.store cur [] = some (args.take (g.tb.numParams + x.a.i + 1 + s')) ∧
        g.tb.numParams + x.a.i + 1 + s' ≤ args.length ∧ 1 ≤ s'
    | .take g h kk us nus args cur => fun s => Base W n x t g s ∧ Regs1 W x g s ∧
        Head W x g h kk us nus args ∧ s.regs.r10.toBitVec.toNat = args.length ∧
        s.regs.rcx.toBitVec.toNat = kk ∧ s.regs.rdx.toBitVec.toNat = cur ∧
        Red.appArgsAccS g.σ1.store cur [] = some (args.take (g.tb.numParams + x.a.i + 1)) ∧
        g.tb.numParams + x.a.i + 1 ≤ args.length
    | .efk g h kk us nus args a φ2 => fun s => Base W n x t g s ∧
        Head W x g h kk us nus args ∧ args[g.tb.numParams + x.a.i]? = some a ∧ LiveE g.σ1.store a ∧
        φ2 ≤ g.φ1 ∧ s.regs.rsi.toBitVec.toNat = a ∧ s.regs.r10.toBitVec.toNat = args.length ∧
        ∃ c, x.fe.findV g.σ1.store kk = some c ∧ ConLecheX86.Prove.Env.CRecAt g.x1.env c s.regs.rax.toBitVec s.regs.rdx.toBitVec
    | .peel g h kk us nus args a cv np nf ind φ2 cur r => fun s => Base W n x t g s ∧
        Head W x g h kk us nus args ∧ args[g.tb.numParams + x.a.i]? = some a ∧ LiveE g.σ1.store a ∧
        x.fe.findV g.σ1.store kk = some (.ctorInfo cv np nf ind) ∧ φ2 ≤ g.φ1 ∧
        s.regs.rsi.toBitVec.toNat = a ∧ s.regs.r10.toBitVec.toNat = r ∧ s.regs.rdx.toBitVec.toNat = cur ∧
        Red.peelPisS g.σ1.store r cur = Red.peelPisS g.σ1.store args.length cv.type ∧ LiveE g.σ1.store cur ∧
        1 ≤ r
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗
          KnotWords x.S x.lim x.φ x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .join x1 _ φ1 _ => fun s => SepProp.Satisfies (BodyMem W x R ra t x1 φ1 s)
    | .walk x1 _ φ1 .. => fun s => SepProp.Satisfies (BodyMem W x R ra t x1 φ1 s)
    | .head x1 _ φ1 .. => fun s => SepProp.Satisfies (BodyMem W x R ra t x1 φ1 s)
    | .hit g .. => fun s => SepProp.Satisfies (BodyMem W x R ra t g.x1 g.φ1 s)
    | .step g .. => fun s => SepProp.Satisfies (BodyMem W x R ra t g.x1 g.φ1 s)
    | .take g .. => fun s => SepProp.Satisfies (BodyMem W x R ra t g.x1 g.φ1 s)
    | .efk g _ _ _ _ _ _ φ2 => fun s => SepProp.Satisfies (BodyMem W x R ra t g.x1 φ2 s)
    | .peel g _ _ _ _ _ _ _ _ _ _ φ2 .. => fun s => SepProp.Satisfies (BodyMem W x R ra t g.x1 φ2 s)
  meas
    | .entry => fun _ => 2 ^ 64
    | .join .. => fun _ => 2 ^ 63
    | .walk _ _ _ _ cur _ => fun _ => 2 ^ 42 + cur
    | .head _ _ _ _ cur _ => fun _ => 2 ^ 42 + cur
    | .hit .. => fun _ => 2 ^ 41
    | .step _ _ _ _ _ _ _ s' => fun _ => 2 ^ 40 + s'
    | .take .. => fun _ => 2 ^ 39
    | .efk .. => fun _ => 2 ^ 38
    | .peel _ _ _ _ _ _ _ _ _ _ _ _ _ r => fun _ => r

/-- The stack area above `lo` up to `b + 24`, split at `b` (the two pushed words and the pad of a call path). -/
theorem area_split3 {lo b : BitVec 64} (h : lo.toNat ≤ b.toNat) (hb : b.toNat + 24 < 2 ^ 64) :
    memRegion lo ((b + 24#64).toNat - lo.toNat) =
      memRegion b 8 ∗ (memRegion (b + 8#64) 8 ∗ (memRegion (b + 16#64) 8 ∗ memRegion lo (b.toNat - lo.toNat))) := by
  have e : (b + 24#64).toNat = b.toNat + 24 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [frame3 (r := b + 24#64) (by lia)]
  have e1 : b + 24#64 - 24#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 24#64 - 16#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 24#64 - 8#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3]

/-- The stack area above `lo` up to `r`, split at `r - 24`, `r - 16`, `r - 8` (the pad and the two pushed words
of a call path). -/
theorem area_split3r {lo r : BitVec 64} (h : lo.toNat ≤ (r - 24#64).toNat) (hb : (r - 24#64).toNat + 24 < 2 ^ 64) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
        memRegion lo ((r - 24#64).toNat - lo.toNat))) := by
  have e : r - 24#64 + 24#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r - 24#64 + 8#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : r - 24#64 + 16#64 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have := area_split3 h hb
  rw [e, e8, e16] at this
  exact this

/-- The arguments of a callee: the caller's `S`, `B`, `fe`, tower, stack area; a new image, state, fuel, own part. -/
def re (V : KView) {α β : Type} (x : KArgs V α) (xi : KImg V) (σ : RState) (φ : Nat) (a : β) : KArgs V β :=
  { S := x.S, B := x.B, fe := x.fe, x := xi, σ := σ, φ := φ, e := x.e, lo := x.lo, lim := x.lim, a := a }

/-- **A return of `reduce_proj`**: the return cell into a region; the callee-saved registers were never written. -/
theorem ret_out {n : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RPArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    {b : BitVec 64} (v : Option Handle) (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat)
    (hb : b = t.regs.rsp.toBitVec) (hrsp : st.regs.rsp.toBitVec = b + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : reduceProjCoreHF2 x.fe x.a.sn x.a.i x.a.c x.σ = .ok (v, σ') ∧ resOH v σ' st.noMem ∧
      KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x' σ' ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x' ∧ x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    {P : SepProp} (hm : st.dmem ⊨ P)
    (hP : P ⊢ memRegion b 8 ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ emp ∗
      memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)) :
    (ConLecheX86.F2.Prove.F7.rpC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret (ConLecheX86.F2.Prove.F7.KView.withEnv W) v σ' x' φ' ?_ hdf hsaved hkept hres ?_
  · rw [hrsp, hb]
  · rw [← hb]
    exact Satisfies.mono hP hm

/-! ## The peel loop -/

set_option maxHeartbeats 8000000 in
theorem r_peel {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RPArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) (g : G W) (h kk us nus : Nat) (args : List Handle) (a : Nat) (cv : CValH)
    (np nf ind φ2 cur r : Nat) :
    (cuts W K n x R ra t).Region ((ConLecheX86.F2.Prove.F7.rpC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 x R ra t)
      (.peel g h kk us nus args a cv np nf ind φ2 cur r) := by
  xenter hk
  obtain ⟨hb, hhd, hget, hla, hfv, hφ2, h12, h13, hdx, hpeel, hlc, hr1⟩ := hpre
  have hb0 := hb
  obtain ⟨hsp, hdf, hkept, hbp, h14', h15', h14, h15, hal, hlim, hφn, hφt, hlo, hacc, harea, hrep, hgeo, hext, hφ1, hext_pk,
    hp, hle', hfp, hi, hw0, hw1, hw2, hp2⟩ := hb
  have hok := hrep.1
  have hwf := hok.wf
  have hcur32 := hlc.lt32 hwf
  have hacc1 := hacc.of_geom hgeo
  have hRd : RdOK s.regs.r15.toBitVec (4 * g.x1.img.us.length) := by
    rw [h15]; exact hacc1.1.2.1
  have hsl : cStackSlack = 331776 := rfl
  have htr := t.regs.rsp.toBitVec.isLt
  have hsr := s.regs.rsp.toBitVec.isLt
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlc
  obtain ⟨-, hfl, -, hl2, -⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  have hdx' : s.regs.rdx.toBitVec.toNat + 3 ≤ g.x1.img.us.length := by lia
  obtain ⟨hfp', hc⟩ : x.fe.findProjV g.σ1.store x.a.sn x.a.i = some (g.tb.entryH x.a.i) ∧
      (kk = (g.tb.entryH x.a.i).ctor ∧ x.a.i < (g.tb.entryH x.a.i).numFields ∧
        args.length = (g.tb.entryH x.a.i).numParams + (g.tb.entryH x.a.i).numFields ∧
        nus = (g.tb.entryH x.a.i).levelParams.length) :=
    ⟨hfp, hhd.2.2.2.2.1, hi, hhd.2.2.2.2.2.1, hhd.2.2.2.2.2.2.1⟩
  have hla32 := hla.lt32 hwf
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by lia⟩
  simp only [BodyMem, KCells, StoreCells2]
  rw [← h15]
  have hretS : RdOK s.regs.rsp.toBitVec 8 := by
    rw [hsp]; exact StackOK.ret (t := t) (harea.guard (slack := 0) (by have := harea.1; lia)) (by decide)
  xrun hk
  ·
    rename_i h7 hrz
    rw [hdx] at h7
    have ht7 := tag8_is hok.arena hv (by decide) h7
    obtain ⟨ty, bd, rfl⟩ : ∃ ty bd, v = .forallE ty bd := by
      cases v <;> simp [tagOf] at ht7 <;> exact ⟨_, _, rfl⟩
    obtain ⟨hty, hbd, -, hlbd⟩ := forall_kids2 hwf hv
    have hpk : g.x1.img.us.getD (cur + 2) 0 = BitVec.ofNat 32 bd := hfl.2
    have hr' : r' ≠ 0 := by
      intro h0; subst h0
      have : s.regs.r10.toBitVec = 1#64 := BitVec.eq_of_toNat_eq (by rw [h13]; rfl)
      rw [this] at hrz; exact absurd hrz (by decide)
    xcut (.peel g h kk us nus args a cv np nf ind φ2 bd r')
    · refine ⟨hb0, hhd, hget, hla, hfv, hφ2, h12, ?_, ?_, ?_, hlbd, by lia⟩
      · show (s.regs.r10.toBitVec - 1#64).toNat = r'
        rw [BitVec.toNat_sub, h13]; simp only [BitVec.toNat_ofNat]; lia
      · show (BitVec.setWidth 64 (g.x1.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = bd
        have hbd32 : bd < 2 ^ 32 := Nat.lt_trans hbd hcur32
        rw [hdx]
        exact unit_val hpk hbd32
      · rw [← hpeel, peel_forall hv]
    · simp only [BodyMem, KCells, StoreCells2]
      rw [← h15]
      xsep hm
    · lia
  ·
    have h7 := ‹(BitVec.setWidth 8 (g.x1.img.us.getD _ 0#32) == 7#8) = false›
    rw [hdx] at h7
    have ht7 := tag8_not hok.arena hv (by decide) h7
    have hnf : ∀ a b, v ≠ .forallE a b := by
      rintro a b rfl; exact ht7 rfl
    have hcert : projCertH x.fe kk args g.σ1 = .ok (false, g.σ1) := by
      rw [cert_ctor hfv, ← hpeel, peel_other hv hnf]; rfl
    xend
    refine ret_out W K none g.σ1 g.x1 φ2 hsp rfl hdf hbp hkept
      ⟨run_take hp hfp' hhd.1 hhd.2.1 hhd.2.2.1 hhd.2.2.2.1 hc hget hcert, rfl, hrep, hgeo, hext,
        Nat.le_trans hφ2 hφ1, hext_pk⟩ hm ?_
    simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    rw [← h14, ← h15]
    xent
  ·
    rename_i h7 hrz
    rw [hdx] at h7
    have ht7 := tag8_is hok.arena hv (by decide) h7
    obtain ⟨ty, bd, rfl⟩ : ∃ ty bd, v = .forallE ty bd := by
      cases v <;> simp [tagOf] at ht7 <;> exact ⟨_, _, rfl⟩
    have hr0 : r' = 0 := by
      have := congrArg BitVec.toNat hrz; rw [h13] at this; simp at this; lia
    subst hr0
    have hcert : projCertH x.fe kk args g.σ1 = .ok (true, g.σ1) := by
      rw [cert_ctor hfv, ← hpeel, peel_forall hv]; rfl
    xend
    refine ret_out W K (some a) g.σ1 g.x1 φ2 hsp rfl hdf hbp hkept
      ⟨run_take hp hfp' hhd.1 hhd.2.1 hhd.2.2.1 hhd.2.2.2.1 hc hget hcert, ⟨?_, hla⟩, hrep, hgeo, hext,
        Nat.le_trans hφ2 hφ1, hext_pk⟩ hm ?_
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = a
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h12, Nat.mod_eq_of_lt hla32,
        Nat.mod_eq_of_lt (by lia)]
    · simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [← h14, ← h15]
      xent

end Region

end ConLecheX86.F2.Prove.F7.ReduceProj
