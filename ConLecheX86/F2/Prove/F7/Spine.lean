import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.Prove.F7.QuickDefeq
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Loop.Tactic
import X86WP.Heap.Narrow
import Kraken.X64.Parser
import ConLecheX86.M1.LinkBase
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Spine
open_if_ns ConLecheX86.Prove

open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

/-! ## The code (the text's blocks, in order) -/

def b0 : Program := ⸨prog|
defeq_spine:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq %rdi, %rbx
    movq %rsi, %rbp
    movq %rdx, %r13
    movq %rdi, %rax
    movq %rsi, %r9⸩

def b1 : Program := ⸨prog|
defeq_spine__hw:
    cmpb $5, 0(%r15,%rax,4)
    jne defeq_spine__hw_done
    cmpb $5, 0(%r15,%r9,4)
    jne defeq_spine__false
    movl 4(%r15,%rax,4), %eax
    movl 4(%r15,%r9,4), %r9d
    jmp defeq_spine__hw⸩

def b2 : Program := ⸨prog|
defeq_spine__hw_done:
    cmpb $4, 0(%r15,%rax,4)
    jne defeq_spine__false
    cmpb $4, 0(%r15,%r9,4)
    jne defeq_spine__false
    movl 8(%r15,%rax,4), %ecx
    cmpl 8(%r15,%r9,4), %ecx
    jne defeq_spine__false
    movq %rax, %r12
    movl 12(%r15,%rax,4), %edi
    movl 12(%r15,%r9,4), %esi
    callq lvl_equiv_list
    cmpl $1, %eax
    jne defeq_spine__false
    cmpq %r12, %rbx
    je defeq_spine__true⸩

def b3 : Program := ⸨prog|
defeq_spine__loop:
    movl 8(%r15,%rbx,4), %edi
    movl 8(%r15,%rbp,4), %esi
    cmpl %esi, %edi
    jne defeq_spine__call
    subq $1, 64(%r14)
    jb cl_exhausted⸩

def b4 : Program := ⸨prog|
defeq_spine__next:
    movl 4(%r15,%rbx,4), %ebx
    movl 4(%r15,%rbp,4), %ebp
    cmpq %r12, %rbx
    jne defeq_spine__loop⸩

def b5 : Program := ⸨prog|
defeq_spine__true:
    movl $1, %eax
    jmp defeq_spine__out⸩

def b6 : Program := ⸨prog|
defeq_spine__false:
    xorl %eax, %eax⸩

def b7 : Program := ⸨prog|
defeq_spine__out:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq⸩

def b8 : Program := ⸨prog|
defeq_spine__call:
    movq %r13, %rdx
    callq defeq
    testl %eax, %eax
    jne defeq_spine__next
    jmp defeq_spine__false⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8

section Model

theorem appArgsAccS_acc (st : Store) : ∀ (h : Handle) (acc : List Handle),
    Red.appArgsAccS st h acc = (Red.appArgsAccS st h []).map (· ++ acc) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc
    rw [Red.appArgsAccS.eq_def st h acc, Red.appArgsAccS.eq_def st h []]
    rcases hv : st.viewE? h with _ | v
    · simp
    · cases v with
      | app f y =>
        simp only
        by_cases hf : f < h
        · simp only [hf, ite_true]
          rw [ih f hf (y :: acc), ih f hf [y]]
          cases Red.appArgsAccS st f [] <;> simp
        · simp [hf]
      | _ => simp

/-- After both heads: the level lists, then the reversed argument lists. -/
noncomputable def spD (e : Bool) (k : KnotH) (fe : EnvV) (d : Nat) (us us' : Handle) (LA LB : List Handle) : RM Bool := do
  match ← isEquivLsHF2 us us' with
  | some true => defEqListH fe e k d LA.reverse LB.reverse
  | _ => pure false

/-- After `a`'s head and `b`'s head: the two argument lists, the name and length test. -/
noncomputable def spC (e : Bool) (k : KnotH) (fe : EnvV) (d a b : Nat) (n us n' us' : Handle) : RM Bool := do
  let aargs ← Red.appArgs a
  let bargs ← Red.appArgs b
  if n = n' ∧ aargs.length = bargs.length then spD e k fe d us us' aargs bargs else pure false

/-- After `a`'s head `const n us`: `b`'s head. -/
noncomputable def spB (e : Bool) (k : KnotH) (fe : EnvV) (d a b : Nat) (n us : Handle) : RM Bool := do
  match ← headViewH b with
  | .const n' us' => spC e k fe d a b n us n' us'
  | _ => pure false

theorem ds_unf (e : Bool) (k : KnotH) (fe : EnvV) (d a b : Nat) :
    defeqSpineHF2 e k fe d a b = (do
      match ← headViewH a with
      | .const n us => spB e k fe d a b n us
      | _ => pure false : RM Bool) := rfl

theorem get_bind {β : Type} (g : RState → RM β) (σ : RState) : ((get : RM RState) >>= g) σ = g σ σ := rfl

theorem readS_run {α : Type} {f : Store → Option α} {σ : RState} {v : α} (h : f σ.store = some v) :
    Red.readS f σ = .ok (v, σ) := by
  delta Red.readS
  rw [get_bind, h]
  rfl

theorem appFn_run {σ : RState} {a h : Nat} (hf : Red.appFnS σ.store a = some h) :
    Red.appFn a σ = .ok (h, σ) :=
  readS_run (f := fun x => Red.appFnS x a) hf

theorem viewE_run {σ : RState} {h : Nat} {v : NodeE} (hv : σ.store.viewE? h = some v) :
    viewE h σ = .ok (v, σ) := by
  show (match σ.store.viewE? h with | some x => (pure x : RM NodeE) | none => throw Stop.exhausted) σ = _
  rw [hv]; rfl

theorem hv_run {σ : RState} {a h : Nat} {v : NodeE} (hf : Red.appFnS σ.store a = some h)
    (hv : σ.store.viewE? h = some v) : headViewH a σ = .ok (v, σ) := by
  rw [show headViewH a = (Red.appFn a >>= fun x => viewE x) from rfl,
    ConLecheX86.Prove.F7.RM.bind_ok (appFn_run hf)]
  exact viewE_run hv

theorem aa_run {σ : RState} {a : Nat} {L : List Handle} (h : Red.appArgsAccS σ.store a [] = some L) :
    Red.appArgs a σ = .ok (L, σ) :=
  readS_run (f := fun x => Red.appArgsAccS x a []) h

theorem spine_false_a {e : Bool} {k : KnotH} {fe : EnvV} {d a b ha : Nat} {va : NodeE} {σ : RState}
    (hfa : Red.appFnS σ.store a = some ha) (hva : σ.store.viewE? ha = some va)
    (hnc : ∀ n us, va ≠ .const n us) : defeqSpineHF2 e k fe d a b σ = .ok (false, σ) := by
  rw [ds_unf]
  refine (ConLecheX86.Prove.F7.RM.bind_ok (hv_run hfa hva)).trans ?_
  cases va <;> first | exact absurd rfl (hnc _ _) | rfl

theorem spine_b {e : Bool} {k : KnotH} {fe : EnvV} {d a b ha n us : Nat} {σ : RState}
    (hfa : Red.appFnS σ.store a = some ha) (hva : σ.store.viewE? ha = some (.const n us)) :
    defeqSpineHF2 e k fe d a b σ = spB e k fe d a b n us σ := by
  rw [ds_unf]
  exact ConLecheX86.Prove.F7.RM.bind_ok (hv_run hfa hva)

theorem spine_false_b {e : Bool} {k : KnotH} {fe : EnvV} {d a b ha hb n us : Nat} {vb : NodeE} {σ : RState}
    (hfa : Red.appFnS σ.store a = some ha) (hva : σ.store.viewE? ha = some (.const n us))
    (hfb : Red.appFnS σ.store b = some hb) (hvb : σ.store.viewE? hb = some vb)
    (hnc : ∀ n us, vb ≠ .const n us) : defeqSpineHF2 e k fe d a b σ = .ok (false, σ) := by
  rw [spine_b hfa hva, spB]
  refine (ConLecheX86.Prove.F7.RM.bind_ok (hv_run hfb hvb)).trans ?_
  cases vb <;> first | exact absurd rfl (hnc _ _) | rfl

theorem spine_c {e : Bool} {k : KnotH} {fe : EnvV} {d a b ha hb n us n' us' : Nat} {LA LB : List Handle}
    {σ : RState}
    (hfa : Red.appFnS σ.store a = some ha) (hva : σ.store.viewE? ha = some (.const n us))
    (hfb : Red.appFnS σ.store b = some hb) (hvb : σ.store.viewE? hb = some (.const n' us'))
    (hLA : Red.appArgsAccS σ.store a [] = some LA) (hLB : Red.appArgsAccS σ.store b [] = some LB) :
    defeqSpineHF2 e k fe d a b σ =
      (if n = n' ∧ LA.length = LB.length then spD e k fe d us us' LA LB else pure false) σ := by
  rw [spine_b hfa hva, spB]
  refine (ConLecheX86.Prove.F7.RM.bind_ok (hv_run hfb hvb)).trans ?_
  show spC e k fe d a b n us n' us' σ = _
  rw [spC]
  exact (ConLecheX86.Prove.F7.RM.bind_ok (aa_run hLA)).trans (ConLecheX86.Prove.F7.RM.bind_ok (aa_run hLB))

theorem spine_false_c {e : Bool} {k : KnotH} {fe : EnvV} {d a b ha hb n us n' us' : Nat} {LA LB : List Handle}
    {σ : RState}
    (hfa : Red.appFnS σ.store a = some ha) (hva : σ.store.viewE? ha = some (.const n us))
    (hfb : Red.appFnS σ.store b = some hb) (hvb : σ.store.viewE? hb = some (.const n' us'))
    (hLA : Red.appArgsAccS σ.store a [] = some LA) (hLB : Red.appArgsAccS σ.store b [] = some LB)
    (hne : ¬ (n = n' ∧ LA.length = LB.length)) : defeqSpineHF2 e k fe d a b σ = .ok (false, σ) := by
  rw [spine_c hfa hva hfb hvb hLA hLB]
  split
  · exact absurd ‹_› hne
  · rfl

theorem spine_lvl {e : Bool} {k : KnotH} {fe : EnvV} {d a b ha hb n us n' us' : Nat} {LA LB : List Handle}
    {σ σ1 : RState} {r : Option Bool}
    (hfa : Red.appFnS σ.store a = some ha) (hva : σ.store.viewE? ha = some (.const n us))
    (hfb : Red.appFnS σ.store b = some hb) (hvb : σ.store.viewE? hb = some (.const n' us'))
    (hLA : Red.appArgsAccS σ.store a [] = some LA) (hLB : Red.appArgsAccS σ.store b [] = some LB)
    (heq : n = n') (hlen : LA.length = LB.length) (hq : isEquivLsHF2 us us' σ = .ok (r, σ1)) :
    defeqSpineHF2 e k fe d a b σ =
      (match r with
        | some true => defEqListH fe e k d LA.reverse LB.reverse
        | _ => pure false) σ1 := by
  rw [spine_c hfa hva hfb hvb hLA hLB]
  split
  case isFalse h => exact absurd ⟨heq, hlen⟩ h
  rw [spD]
  refine (ConLecheX86.Prove.F7.RM.bind_ok hq).trans ?_
  cases r with
  | none => rfl
  | some b => cases b <;> rfl

theorem spine_lvl_true {e : Bool} {k : KnotH} {fe : EnvV} {d a b ha hb n us n' us' : Nat}
    {LA LB : List Handle} {σ σ1 : RState}
    (hfa : Red.appFnS σ.store a = some ha) (hva : σ.store.viewE? ha = some (.const n us))
    (hfb : Red.appFnS σ.store b = some hb) (hvb : σ.store.viewE? hb = some (.const n' us'))
    (hLA : Red.appArgsAccS σ.store a [] = some LA) (hLB : Red.appArgsAccS σ.store b [] = some LB)
    (heq : n = n') (hlen : LA.length = LB.length) (hq : isEquivLsHF2 us us' σ = .ok (some true, σ1)) :
    defeqSpineHF2 e k fe d a b σ = defEqListH fe e k d LA.reverse LB.reverse σ1 :=
  spine_lvl hfa hva hfb hvb hLA hLB heq hlen hq

theorem spine_lvl_false {e : Bool} {k : KnotH} {fe : EnvV} {d a b ha hb n us n' us' : Nat}
    {LA LB : List Handle} {σ σ1 : RState} {r : Option Bool}
    (hfa : Red.appFnS σ.store a = some ha) (hva : σ.store.viewE? ha = some (.const n us))
    (hfb : Red.appFnS σ.store b = some hb) (hvb : σ.store.viewE? hb = some (.const n' us'))
    (hLA : Red.appArgsAccS σ.store a [] = some LA) (hLB : Red.appArgsAccS σ.store b [] = some LB)
    (heq : n = n') (hlen : LA.length = LB.length) (hq : isEquivLsHF2 us us' σ = .ok (r, σ1))
    (hr : r ≠ some true) : defeqSpineHF2 e k fe d a b σ = .ok (false, σ1) := by
  rw [spine_lvl hfa hva hfb hvb hLA hLB heq hlen hq]
  cases r with
  | none => rfl
  | some b => cases b with
    | false => rfl
    | true => exact absurd rfl hr

theorem dl_cons_unf (fe : EnvV) (e : Bool) (k : KnotH) (d x y : Nat) (xs ys : List Handle) :
    defEqListH fe e k d (x :: xs) (y :: ys) =
      (do if ← k.defeq d x y then defEqListH fe e k d xs ys else pure false : RM Bool) := rfl

theorem dl_nil {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {σ : RState} :
    defEqListH fe e k d [] [] σ = .ok (true, σ) := rfl

theorem dl_true {fe : EnvV} {e : Bool} {k : KnotH} {d x y : Nat} {xs ys : List Handle} {σ σ' : RState}
    (h : k.defeq d x y σ = .ok (true, σ')) :
    defEqListH fe e k d (x :: xs) (y :: ys) σ = defEqListH fe e k d xs ys σ' := by
  rw [dl_cons_unf]; exact ConLecheX86.Prove.F7.RM.bind_ok h

theorem dl_false {fe : EnvV} {e : Bool} {k : KnotH} {d x y : Nat} {xs ys : List Handle} {σ σ' : RState}
    (h : k.defeq d x y σ = .ok (false, σ')) :
    defEqListH fe e k d (x :: xs) (y :: ys) σ = .ok (false, σ') := by
  rw [dl_cons_unf]; exact ConLecheX86.Prove.F7.RM.bind_ok h

/-- A handle that decodes is live. -/
theorem live_of_decode {st : Store} {h : Handle} {E : Expr} (hd : st.decodeE h = some E) : LiveE st h := by
  have hd' : (st.decodeE h).isSome := by rw [hd]; rfl
  rw [Store.decodeE.eq_def] at hd'
  show (st.viewE? h).isSome
  cases hv : st.viewE? h with
  | none => rw [hv] at hd'; simp at hd'
  | some _ => rfl

/-- The children of a live app node: below it, live. -/
theorem app_kids {st : Store} (hwf : st.WF) {h f y : Nat} (hv : st.viewE? h = some (.app f y)) :
    f < h ∧ y < h ∧ LiveE st f ∧ LiveE st y := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE'
  obtain ⟨ef, ea, hf, ha, rfl⟩ := ConLecheX86.Link.opt2_eq_some.1 hE'
  obtain ⟨f', y', hv', hfh, hyh, -, -⟩ := ConLecheX86.Link.decodeE_app_inv hE
  rw [hv] at hv'; cases hv'
  exact ⟨hfh, hyh, live_of_decode hf, live_of_decode ha⟩

/-- The name and the level list of a live const node: below it; the level list decodes. -/
theorem const_kids2 {st : Store} (hwf : st.WF) {h n us : Nat} (hv : st.viewE? h = some (.const n us)) :
    n < h ∧ us < h ∧ (st.decodeLs us).isSome := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE'
  obtain ⟨en, l, -, -, rfl⟩ := ConLecheX86.Link.opt2_eq_some.1 hE'
  obtain ⟨n', us', hv', hn', hus', -, hl⟩ := ConLecheX86.Link.decodeE_const_inv hE
  rw [hv] at hv'; cases hv'
  exact ⟨hn', hus', by rw [hl]; rfl⟩

theorem walk_app {st : Store} {h f y : Nat} (hv : st.viewE? h = some (.app f y)) (hf : f < h) (L : List Handle) :
    Red.appFnS st h = Red.appFnS st f ∧ Red.appArgsAccS st h L = Red.appArgsAccS st f (y :: L) := by
  constructor
  · rw [Red.appFnS.eq_def st h, hv]; simp [hf]
  · rw [Red.appArgsAccS.eq_def st h L, hv]; simp [hf]

theorem walk_end {st : Store} {h : Nat} {v : NodeE} (hv : st.viewE? h = some v) (hna : ∀ f y, v ≠ .app f y)
    (L : List Handle) : Red.appFnS st h = some h ∧ Red.appArgsAccS st h L = some L := by
  constructor
  · rw [Red.appFnS.eq_def st h, hv]; cases v <;> first | exact absurd rfl (hna _ _) | rfl
  · rw [Red.appArgsAccS.eq_def st h L, hv]; cases v <;> first | exact absurd rfl (hna _ _) | rfl

/-- A spine with at least one argument: its top node is an app node, its last argument the app's. -/
theorem args_snoc {st : Store} {A : Nat} {LA : List Handle} (hA : Red.appArgsAccS st A [] = some LA)
    (hne : LA ≠ []) : ∃ f y LA', st.viewE? A = some (.app f y) ∧ Red.appArgsAccS st f [] = some LA' ∧
      LA = LA' ++ [y] := by
  rw [Red.appArgsAccS.eq_def st A []] at hA
  cases hv : st.viewE? A with
  | none => rw [hv] at hA; cases hA
  | some v =>
    rw [hv] at hA
    cases v with
    | app f y =>
      simp only at hA
      by_cases hf : f < A
      · simp only [hf, ite_true] at hA
        rw [appArgsAccS_acc] at hA
        cases hL : Red.appArgsAccS st f [] with
        | none => rw [hL] at hA; cases hA
        | some LA' =>
          rw [hL] at hA
          simp only [Option.map_some, Option.some.injEq] at hA
          exact ⟨f, y, LA', rfl, hL, hA.symm⟩
      · simp [hf] at hA
    | _ => simp only [Option.some.injEq] at hA; exact absurd hA.symm hne

/-- The list pushed onto `acc` is at least as long as `acc`. -/
theorem acc_le {st : Store} {h : Handle} {acc L : List Handle} (hL : Red.appArgsAccS st h acc = some L) :
    acc.length ≤ L.length := by
  rw [appArgsAccS_acc] at hL
  cases h0 : Red.appArgsAccS st h [] with
  | none => rw [h0] at hL; cases hL
  | some L0 =>
    rw [h0] at hL
    simp only [Option.map_some, Option.some.injEq] at hL
    subst hL
    simp

/-- **A spine's head and its arguments**: the head lies at least as many handles below the node as the node has
arguments, and the head is the node when it has none. -/
theorem spine_len {st : Store} : ∀ (h : Nat) (acc LA : List Handle) (hA : Nat),
    Red.appFnS st h = some hA → Red.appArgsAccS st h acc = some LA →
    hA + LA.length ≤ h + acc.length ∧ (LA.length = acc.length → hA = h) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc LA hA hf ha
    rcases hv : st.viewE? h with _ | v
    · rw [Red.appFnS.eq_def st h, hv] at hf; cases hf
    · by_cases happ : ∃ f y, v = .app f y
      · obtain ⟨f, y, rfl⟩ := happ
        by_cases hfh : f < h
        · have hw := walk_app hv hfh acc
          rw [hw.1] at hf; rw [hw.2] at ha
          obtain ⟨h1, -⟩ := ih f hfh (y :: acc) LA hA hf ha
          have h2 := acc_le ha
          have hfh' : h > f := hfh
          simp only [List.length_cons] at h1 h2
          exact ⟨by lia, fun hl => by lia⟩
        · rw [Red.appFnS.eq_def st h, hv] at hf; simp [hfh] at hf
      · have hw := walk_end hv (fun f y he => happ ⟨f, y, he⟩) acc
        rw [hw.1] at hf; rw [hw.2] at ha
        cases hf; cases ha
        exact ⟨Nat.le_refl _, fun _ => rfl⟩

/-- **The walk of a live node ends** (a well-formed store): its head, the head's view (not an app node), the
arguments pushed onto `acc`. -/
theorem head_total {st : Store} (hwf : st.WF) : ∀ (h : Handle), LiveE st h → ∀ acc : List Handle,
    ∃ hd v L, Red.appFnS st h = some hd ∧ st.viewE? hd = some v ∧ (∀ f y, v ≠ .app f y) ∧
      Red.appArgsAccS st h acc = some L ∧ acc.length ≤ L.length := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro hl acc
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
    by_cases happ : ∃ f y, v = .app f y
    · obtain ⟨f, y, rfl⟩ := happ
      obtain ⟨hfh, -, hlf, -⟩ := app_kids hwf hv
      have hw := walk_app hv hfh acc
      obtain ⟨hd, v', L, h1, h2, h3, h4, h5⟩ := ih f hfh hlf (y :: acc)
      exact ⟨hd, v', L, hw.1.trans h1, h2, h3, hw.2.trans h4, by simp only [List.length_cons] at h5; lia⟩
    · have hna : ∀ f y, v ≠ .app f y := fun f y he => happ ⟨f, y, he⟩
      have hw := walk_end hv hna acc
      exact ⟨h, v, acc, hw.1, hv, hna, hw.2, Nat.le_refl _⟩

/-- **Spines of different lengths answer false** (whatever the heads are). -/
theorem spine_false_len {e : Bool} {k : KnotH} {fe : EnvV} {d a b ha hb : Nat} {va vb : NodeE}
    {LA LB : List Handle} {σ : RState}
    (hfa : Red.appFnS σ.store a = some ha) (hva : σ.store.viewE? ha = some va)
    (hfb : Red.appFnS σ.store b = some hb) (hvb : σ.store.viewE? hb = some vb)
    (hLA : Red.appArgsAccS σ.store a [] = some LA) (hLB : Red.appArgsAccS σ.store b [] = some LB)
    (hne : LA.length ≠ LB.length) : defeqSpineHF2 e k fe d a b σ = .ok (false, σ) := by
  cases va with
  | const n us =>
    cases vb with
    | const n' us' => exact spine_false_c hfa hva hfb hvb hLA hLB (fun h => hne h.2)
    | _ => exact spine_false_b hfa hva hfb hvb (by intro _ _ h; cases h)
  | _ => exact spine_false_a hfa hva (by intro _ _ h; cases h)

/-- **An app node's walk**: one argument more than the walk of its function part carries. -/
theorem walk_app_total {st : Store} (hwf : st.WF) {h f y : Nat} (hv : st.viewE? h = some (.app f y))
    (L : List Handle) : ∃ hd v LA, Red.appFnS st h = some hd ∧ st.viewE? hd = some v ∧
      Red.appArgsAccS st h L = some LA ∧ L.length + 1 ≤ LA.length := by
  obtain ⟨hfh, -, hlf, -⟩ := app_kids hwf hv
  have hw := walk_app hv hfh L
  obtain ⟨hd, v, LA, h1, h2, -, h4, h5⟩ := head_total hwf f hlf (y :: L)
  exact ⟨hd, v, LA, hw.1.trans h1, h2, hw.2.trans h4, by simpa using h5⟩

end Model

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- The store's and the view's cells besides the arena. -/
def KRest (V : KView) (S B : BitVec 64) (x : KImg V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
      V.keptCells S B x.kept

theorem KCells_eq (V : KView) (S B : BitVec 64) (x : KImg V) :
    KCells V S B x = X86WP.Heap.pointsToWords32 B x.img.us ∗ KRest V S B x := by
  simp only [KCells, StoreCells2, KRest, sepConj_assoc]

theorem knotWords_unf (S lim : BitVec 64) (φ : Nat) (e : Bool) :
    KnotWords S lim φ e = ((S + 56#64) ↦₆₄ lim) ∗ ((S + 64#64) ↦₆₄ BitVec.ofNat 64 φ) ∗
      ((S + 1240#64) ↦₆₄ BitVec.ofNat 64 e.toNat) := rfl

theorem cSlack_eq : cStackSlack = 331776 := rfl

/-- A live handle is below `2^32` (stated over `Nat`, for `omega`). -/
theorem live32 {st : Store} {h : Nat} (hwf : st.WF) (hl : LiveE st h) : h < 2 ^ 32 := hl.lt32 hwf

/-- A measure step stated over `Nat` (`omega` does not read `Handle`-typed goals). -/
theorem meas_lt {a b h : Nat} (hab : a + 2 ^ 32 ≤ b) (hh : h < 2 ^ 32) : a + h < b := by lia

theorem zext32 {v : BitVec 64} {n : Nat} (h : v.toNat = n) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 v)).toNat = n := by
  simp only [BitVec.toNat_setWidth]
  lia

theorem sub40_toNat {r : BitVec 64} (h : 40 ≤ r.toNat) : (r - 40#64).toNat = r.toNat - 40 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

/-- The saved registers and the pad below the return cell (`t` the entry). -/
def FrameCells (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8

/-- The frame relative to the stack pointer `b` of the loops (`b = t.rsp - 40`). -/
def FrameS (ra : Int64) (t : MachineData) (b : BitVec 64) : SepProp :=
  ((b + 40#64) ↦₆₄ ra.toBitVec) ∗ ((b + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion b 8

theorem frame_rel {ra : Int64} {t : MachineData} {b : BitVec 64} (hb : t.regs.rsp.toBitVec = b + 40#64) :
    FrameCells ra t = FrameS ra t b := by
  have e1 : b + 40#64 - 8#64 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 40#64 - 16#64 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 40#64 - 24#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 40#64 - 32#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 40#64 - 40#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [FrameCells, FrameS, hb, e1, e2, e3, e4, e5]

theorem t_of_s {s t : BitVec 64} (h : s = t - 40#64) : t = s + 40#64 := by
  rw [h]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- **The stack area at the frame of four pushed words and the pad** (`[r - 40, r)`, `r` the entry's `rsp`). -/
theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
        memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 40) h, show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + 8)))) = r - 40#64 := rfl
  have e2 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r.toNat - (8 + (8 + (8 + (8 + 8)))) - lo.toNat = (r - 40#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5, e6]
  simp only [sepConj_assoc]

/-- **The memory at the return**: the return cell, the four saved words and the pad given back to the stack
area, the post's parts `A B C`, the caller's frame. -/
theorem ret_mem {m : DataMem} {r lo ra v1 v2 v3 v4 : BitVec 64} {A B C R : SepProp}
    (h40 : lo.toNat + 40 ≤ r.toNat)
    (hm : m ⊨ (r ↦₆₄ ra) ∗ ((r - 8#64) ↦₆₄ v1) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 24#64) ↦₆₄ v3) ∗
      ((r - 32#64) ↦₆₄ v4) ∗ memRegion (r - 40#64) 8 ∗ memRegion lo ((r - 40#64).toNat - lo.toNat) ∗
      A ∗ B ∗ C ∗ R) :
    m ⊨ memRegion r 8 ∗ ((A ∗ B ∗ C ∗ memRegion lo (r.toNat - lo.toNat)) ∗ R) := by
  rw [frame5 h40]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _)))))) ?_
  xent

/-- The return memory in the frame's `b`-relative form. -/
theorem ret_mem_b {m : DataMem} {b lo ra v1 v2 v3 v4 : BitVec 64} {A B C R : SepProp}
    (h40 : lo.toNat + 40 ≤ (b + 40#64).toNat) (hb : b.toNat + 40 < 2 ^ 64)
    (hm : m ⊨ ((b + 40#64) ↦₆₄ ra) ∗ ((b + 32#64) ↦₆₄ v1) ∗ ((b + 24#64) ↦₆₄ v2) ∗ ((b + 16#64) ↦₆₄ v3) ∗
      ((b + 8#64) ↦₆₄ v4) ∗ memRegion b 8 ∗ memRegion lo (b.toNat - lo.toNat) ∗ A ∗ B ∗ C ∗ R) :
    m ⊨ memRegion (b + 40#64) 8 ∗ ((A ∗ B ∗ C ∗ memRegion lo ((b + 40#64).toNat - lo.toNat)) ∗ R) := by
  have e1 : b + 40#64 - 8#64 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 40#64 - 16#64 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 40#64 - 24#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 40#64 - 32#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 40#64 - 40#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have := @ret_mem m (b + 40#64) lo ra v1 v2 v3 v4 A B C R h40
  rw [e1, e2, e3, e4, e5] at this
  exact this hm

/-! ## The callee off the cycle: `lvl_equiv_list` -/

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

abbrev lelC : Contract (KArgs V ConLecheX86.Prove.Lvl.Equiv.HH) := F2.Prove.Lvl.Equiv.equivListK V fuelTop

/-! ## The cut table -/

inductive Cut (V : KView) where
  | entry
  | hw (h1 h2 : Nat) (L1 L2 : List Handle)
  | loop (σc : RState) (xc : KImg V) (φc A B hA : Nat) (LA LB : List Handle)
  | next (σc : RState) (xc : KImg V) (φc A B hA f g : Nat) (LA LB : List Handle)

/-- What holds after the frame is pushed, at every cut but the entry. -/
def FrPre (n : Nat) (y : KArgs V HHD) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  y.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea y.lo t.regs.rsp.toBitVec ∧
  y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧ y.φ ≤ n ∧ y.φ ≤ fuelTop ∧
  s.regs.r13.toBitVec.toNat = y.a.d ∧ KRep V y.fe y.x y.σ ∧ KAcc V y.S y.B y.x ∧
  LiveE y.σ.store y.a.a ∧ LiveE y.σ.store y.a.b

def HwPre (n : Nat) (y : KArgs V HHD) (t : MachineData) (h1 h2 : Nat) (L1 L2 : List Handle) (s : MachineData) :
    Prop :=
  FrPre V n y t s ∧ s.regs.rbx.toBitVec.toNat = y.a.a ∧ s.regs.rbp.toBitVec.toNat = y.a.b ∧
  s.regs.rax.toBitVec.toNat = h1 ∧ s.regs.r9.toBitVec.toNat = h2 ∧ LiveE y.σ.store h1 ∧ LiveE y.σ.store h2 ∧
  Red.appFnS y.σ.store y.a.a = Red.appFnS y.σ.store h1 ∧
  Red.appArgsAccS y.σ.store y.a.a [] = Red.appArgsAccS y.σ.store h1 L1 ∧
  Red.appFnS y.σ.store y.a.b = Red.appFnS y.σ.store h2 ∧
  Red.appArgsAccS y.σ.store y.a.b [] = Red.appArgsAccS y.σ.store h2 L2 ∧ L1.length = L2.length

/-- The model state and the image after pairs answered true. -/
def LState (n : Nat) (y : KArgs V HHD) (σc : RState) (xc : KImg V) (φc : Nat) (LA LB : List Handle) : Prop :=
  defeqSpineHF2 y.e (K y.fe n y.e) y.fe y.a.d y.a.a y.a.b y.σ =
    defEqListH y.fe y.e (K y.fe n y.e) y.a.d LA.reverse LB.reverse σc ∧
  KRep V y.fe xc σc ∧ KGeom V y.x xc ∧ y.σ.store.Ext σc.store ∧ φc ≤ y.φ ∧
  ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σc.store y.x.img xc.img ∧ KAcc V y.S y.B xc

def LoopPre (n : Nat) (y : KArgs V HHD) (t : MachineData) (σc : RState) (xc : KImg V) (φc A B hA : Nat)
    (LA LB : List Handle) (s : MachineData) : Prop :=
  FrPre V n y t s ∧ s.regs.rbx.toBitVec.toNat = A ∧ s.regs.rbp.toBitVec.toNat = B ∧
  s.regs.r12.toBitVec.toNat = hA ∧ Red.appFnS y.σ.store A = some hA ∧
  Red.appArgsAccS y.σ.store A [] = some LA ∧ Red.appArgsAccS y.σ.store B [] = some LB ∧
  LA.length = LB.length ∧ LA ≠ [] ∧ LiveE y.σ.store A ∧ LiveE y.σ.store B ∧ LState V K n y σc xc φc LA LB

def NextPre (n : Nat) (y : KArgs V HHD) (t : MachineData) (σc : RState) (xc : KImg V) (φc A B hA f g : Nat)
    (LA LB : List Handle) (s : MachineData) : Prop :=
  FrPre V n y t s ∧ s.regs.rbx.toBitVec.toNat = A ∧ s.regs.rbp.toBitVec.toNat = B ∧
  s.regs.r12.toBitVec.toNat = hA ∧ (∃ yA, y.σ.store.viewE? A = some (.app f yA)) ∧
  (∃ yB, y.σ.store.viewE? B = some (.app g yB)) ∧ Red.appFnS y.σ.store f = some hA ∧
  Red.appArgsAccS y.σ.store f [] = some LA ∧ Red.appArgsAccS y.σ.store g [] = some LB ∧
  LA.length = LB.length ∧ LiveE y.σ.store f ∧ LiveE y.σ.store g ∧ LState V K n y σc xc φc LA LB

/-- The memory at the cuts after the entry: the frame, the reduction state at the image `xc` and fuel `φc`, the
stack area below the frame, the caller's frame. -/
def LMem (y : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (xc : KImg V) (φc : Nat) : SepProp :=
  FrameCells ra t ∗ ((KCells V y.S y.B xc ∗ KnotWords y.S y.lim φc y.e ∗
    memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat)) ∗ R)

def cuts (n : Nat) (y : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab | .entry => "defeq_spine" | .hw .. => "defeq_spine__hw" | .loop .. => "defeq_spine__loop"
      | .next .. => "defeq_spine__next"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (spineC V K n).args y s ∧ (spineC V K n).acc y s
    | .hw h1 h2 L1 L2 => HwPre V n y t h1 h2 L1 L2
    | .loop σc xc φc A B hA LA LB => LoopPre V K n y t σc xc φc A B hA LA LB
    | .next σc xc φc A B hA f g LA LB => NextPre V K n y t σc xc φc A B hA f g LA LB
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V y.S y.B y.x ∗ (((y.S + 56#64) ↦₆₄ y.lim) ∗ ((y.S + 64#64) ↦₆₄ BitVec.ofNat 64 y.φ) ∗
          ((y.S + 1240#64) ↦₆₄ BitVec.ofNat 64 y.e.toNat)) ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗
          R))
    | .hw .. => fun _ => SepProp.Satisfies (LMem V y R ra t y.x y.φ)
    | .loop _ xc φc .. => fun _ => SepProp.Satisfies (LMem V y R ra t xc φc)
    | .next _ xc φc .. => fun _ => SepProp.Satisfies (LMem V y R ra t xc φc)
  meas
    | .entry => fun _ => 2 ^ 40
    | .hw h1 .. => fun _ => 2 ^ 36 + h1
    | .loop _ _ _ _ _ _ LA _ => fun _ => 2 * LA.length + 1
    | .next _ _ _ _ _ _ _ _ LA _ => fun _ => 2 * LA.length + 2

theorem r_entry {k : Nat} (hk : XInfixAt code k) (n : Nat) (y : KArgs V HHD) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts V K n y R ra t).Region ((spineC V K n).Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hla, hlb⟩, hrep, hφn, hφt, hlim, -⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  rw [← h14]
  xrun hk
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (any_absorb (any_frame hm))
  case h.hf =>
    rename_i hg
    have hge : y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
    have h40 : y.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by rw [cSlack_eq] at hlim; lia
    rw [memRegion_split_below (n := 40) h40]
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by lia)
    have ha32 := live32 hrep.1.wf hla
    have hsub : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := sub40_toNat (by lia)
    xrun hk
    xcut (.hw y.a.a y.a.b [] [])
    · refine ⟨⟨?_, hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, ?_, ?_, ?_, ?_, ?_, hlim, hφn, hφt, hdx, hrep,
        hacc, hla, hlb⟩, hdi, hsi, hdi, hsi, hla, hlb, rfl, rfl, rfl, rfl, rfl⟩
      · show s.regs.rsp.toBitVec - 40#64 = t.regs.rsp.toBitVec - 40#64; rw [hsp]
      · rw [← hsaved.2.2.2.2.1]; exact h14
      · rw [← hsaved.2.2.2.2.2]; exact h15
      · rw [← hsp]; exact hal
      · rw [← hsp]; lia
      · rw [← hsp]; exact harea
    · simp only [LMem, FrameCells, knotWords_unf]
      rw [← hsp, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← h14, hsub]
      xsep hm
    · exact meas_lt (by lia) ha32

/-! ## Word facts (stated over `Nat`; `pack` and `tagOf` read through `rfl` lemmas of this file) -/

theorem tag_app {v : NodeE} (h : BitVec.ofNat 32 (tagOf (.e v)) = 5#32) : ∃ f y, v = .app f y := by
  cases v <;> first | exact ⟨_, _, rfl⟩ | exact absurd h (ne_of_beq_false rfl)

theorem tag_not_app {v : NodeE} (h : (BitVec.ofNat 32 (tagOf (.e v)) == 5#32) = false) : ∀ f y, v ≠ .app f y := by
  rintro f y rfl; exact absurd (h.symm.trans rfl) Bool.false_ne_true

theorem tag_const {v : NodeE} (h : BitVec.ofNat 32 (tagOf (.e v)) = 4#32) : ∃ n us, v = .const n us := by
  cases v <;> first | exact ⟨_, _, rfl⟩ | exact absurd h (ne_of_beq_false rfl)

theorem tag_not_const {v : NodeE} (h : (BitVec.ofNat 32 (tagOf (.e v)) == 4#32) = false) :
    ∀ n us, v ≠ .const n us := by
  rintro n us rfl; exact absurd (h.symm.trans rfl) Bool.false_ne_true

/-- Every node takes at least 3 units (a 12-byte node 3, any other twice its words, at least 2). -/
theorem units3 (v : Node) : 3 ≤ v.units := by
  unfold Node.units
  split
  · exact Nat.le_refl 3
  · have := two_le_words v; lia

/-- A const node takes 8 units (M1's 4 words, twice). -/
theorem units_const (n us : Nat) : (Node.e (.const n us)).units = 8 := by
  simp [Node.units, Node.small, Node.words]

theorem tag32F2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD h 0#32)) = BitVec.ofNat 32 (tagOf (.e v)) :=
  tagXu (live_facts2 hok hv).1 (by have := ConLecheX86.Prove.F7.QuickDefeq.tagOf_lt (.e v); lia)

/-- `lvl_equiv_list`'s answer `1` is the model's `some true`. -/
theorem ob_one {r : BitVec 64} {v : Option Bool} (hr : r.toNat = obCode v) (h1 : BitVec.setWidth 32 r = 1#32) :
    v = some true := by
  have h1' := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_setWidth] at h1'
  cases v with
  | none => simp [obCode] at hr; rw [hr] at h1'; simp at h1'
  | some b => cases b with
    | false => simp [obCode] at hr; rw [hr] at h1'; simp at h1'
    | true => rfl

theorem ob_ne {r : BitVec 64} {v : Option Bool} (hr : r.toNat = obCode v)
    (h1 : (BitVec.setWidth 32 r == 1#32) = false) : v ≠ some true := by
  rintro rfl
  have : BitVec.setWidth 32 r = 1#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    simp [obCode] at hr
    rw [hr]; rfl
  rw [this] at h1; simp at h1

/-- `spcallK hc with y (frame := f)`: a call to a function in the knot form. -/
syntax "spcallK " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| spcallK $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F7.wpS_callK _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-- `KAt` unfolded (an `rfl` lemma of this file). -/
theorem kat_unf {β : Type} (y : KArgs V β) (x : KImg V) (φ : Nat) (xc : SepProp) (r : BitVec 64) (F : SepProp) :
    KAt V y x φ xc r F = KCells V y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗ xc ∗ memRegion y.lo (r.toNat - y.lo.toNat) ∗ F :=
  rfl

/-- `defeq`'s answer, read by `testl %eax, %eax`. -/
theorem b_true {r : BitVec 64} {v : Bool} (hr : r.toNat = v.toNat) (h : (BitVec.setWidth 32 r == 0#32) = false) :
    v = true := by
  cases v with
  | true => rfl
  | false =>
    have : r = 0#64 := BitVec.eq_of_toNat_eq (by rw [hr]; rfl)
    subst this
    exact absurd h (by decide)

theorem b_false {r : BitVec 64} {v : Bool} (hr : r.toNat = v.toNat) (h : BitVec.setWidth 32 r = 0#32) :
    v = false := by
  cases v with
  | false => rfl
  | true =>
    have h' := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, hr] at h'
    simp at h'

/-- The tag byte of a live node's header unit (`cmpb $t, 0(%r15,%rax,4)`). -/
theorem tag8F2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) :
    BitVec.setWidth 8 (img.us.getD h 0#32) = BitVec.ofNat 8 (tagOf (.e v)) := by
  have h32 := congrArg BitVec.toNat (tag32F2 hok hv)
  have hlt := ConLecheX86.Prove.F7.QuickDefeq.tagOf_lt (.e v)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h32 ⊢
  lia

theorem tag_app8 {v : NodeE} (h : BitVec.ofNat 8 (tagOf (.e v)) = 5#8) : ∃ f y, v = .app f y := by
  cases v <;> first | exact ⟨_, _, rfl⟩ | exact absurd h (ne_of_beq_false rfl)

theorem tag_not_app8 {v : NodeE} (h : (BitVec.ofNat 8 (tagOf (.e v)) == 5#8) = false) : ∀ f y, v ≠ .app f y := by
  rintro f y rfl; exact absurd (h.symm.trans rfl) Bool.false_ne_true

theorem tag_const8 {v : NodeE} (h : BitVec.ofNat 8 (tagOf (.e v)) = 4#8) : ∃ n us, v = .const n us := by
  cases v <;> first | exact ⟨_, _, rfl⟩ | exact absurd h (ne_of_beq_false rfl)

theorem tag_not_const8 {v : NodeE} (h : (BitVec.ofNat 8 (tagOf (.e v)) == 4#8) = false) :
    ∀ n us, v ≠ .const n us := by
  rintro n us rfl; exact absurd (h.symm.trans rfl) Bool.false_ne_true

theorem fuelS_sub1 {φ : Nat} (h1 : 1 ≤ φ) (h2 : φ < 2 ^ 64) :
    BitVec.ofNat 64 φ - 1#64 = BitVec.ofNat 64 (φ - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

theorem fuelS_pos {φ : Nat} (h : (BitVec.ofNat 64 φ).ult 1#64 = false) (h2 : φ < 2 ^ 64) : 1 ≤ φ := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
  lia

/-- Two 32-bit units equal as words: the handles they hold are equal. -/
theorem units_eq {us : List (BitVec 32)} {i j a b : Nat} (hi : us.getD i 0#32 = BitVec.ofNat 32 a)
    (hj : us.getD j 0#32 = BitVec.ofNat 32 b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : us.getD i 0#32 = us.getD j 0#32) : a = b := by
  rw [hi, hj] at h
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

set_option maxHeartbeats 1600000 in
theorem r_hw {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (hlel : (lelC V).Meets 0 (Kraken.Labels.label! "lvl_equiv_list"))
    (y : KArgs V HHD) (R : SepProp) (ra : Int64)
    (t : MachineData) (h1 h2 : Nat) (L1 L2 : List Handle) :
    (cuts V K n y R ra t).Region ((spineC V K n).Outcome 0 y R ra t) (.hw h1 h2 L1 L2) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hS14, hB15, hal, hlo1, harea, hlo, hφn, hφt, h13, hrep, hacc, hla, hlb⟩,
    hbx, hbp, hax, h9, hl1, hl2, hfn1, hargs1, hfn2, hargs2, hlen⟩ := hpre
  have hb := t_of_s hsp
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have ha32 := live32 hrep.1.wf hla
  have hb32 := live32 hrep.1.wf hlb
  obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp hl1
  obtain ⟨v2, hv2⟩ := Option.isSome_iff_exists.mp hl2
  obtain ⟨-, hfld1, -, hend1, hh1⟩ := live_facts2 hrep.1 hv1
  obtain ⟨-, hfld2, -, hend2, hh2⟩ := live_facts2 hrep.1 hv2
  have hu1 := units3 (.e v1)
  have hu2 := units3 (.e v2)
  have hrd : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := hB ▸ hacc.1.2.1
  have hix1 : s.regs.rax.toBitVec.toNat + 2 < y.x.img.us.length := by rw [hax]; lia
  have hix2 : s.regs.r9.toBitVec.toNat + 2 < y.x.img.us.length := by rw [h9]; lia
  have htag1 := tag8F2 hrep.1 hv1
  have htag2 := tag8F2 hrep.1 hv2
  have ht40 : 40 ≤ t.regs.rsp.toBitVec.toNat := by rw [cSlack_eq] at hlo1; lia
  obtain ⟨hsr, hsw⟩ : StackAt 40 t.regs.rsp.toBitVec := harea.guard (by rw [cSlack_eq] at hlo1; lia)
  rw [hb] at hsr hsw
  refine wpS_ent (P' := FrameS ra t s.regs.rsp.toBitVec ∗ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec y.x.img.us ∗
      KRest V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗
      memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)) ?_ ?_
  · rw [LMem, frame_rel hb, ← hsp, KCells_eq, hB]
    xent
  have e40 : s.regs.rsp.toBitVec + 40#64 - 40#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e40] at hsr hsw
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by rw [hsp]; exact sub40_toNat ht40
  have htop := harea.2.1
  simp only [FrameS]
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := y.x.img.us) (by xent) hrd (fun hU => ?_)
  obtain ⟨ra0, aa0⟩ := hU.tag s.regs.rax.toBitVec (by lia)
  obtain ⟨rb0, ab0⟩ := hU.tag s.regs.r9.toBitVec (by lia)
  obtain ⟨ra1, aa1⟩ := hU.unit s.regs.rax.toBitVec 4 1 rfl (by lia)
  obtain ⟨rb1, ab1⟩ := hU.unit s.regs.r9.toBitVec 4 1 rfl (by lia)
  obtain ⟨ra2, aa2⟩ := hU.unit s.regs.rax.toBitVec 8 2 rfl (by lia)
  obtain ⟨rb2, ab2⟩ := hU.unit s.regs.r9.toBitVec 8 2 rfl (by lia)
  xrun hk
  ·
    rename_i h5a h5b
    rw [hax, htag1] at h5a
    rw [h9, htag2] at h5b
    obtain ⟨f1, y1, rfl⟩ := tag_app8 h5a
    obtain ⟨f2, y2, rfl⟩ := tag_app8 h5b
    obtain ⟨hf1, -, hlf1, -⟩ := app_kids hrep.1.wf hv1
    obtain ⟨hf2, -, hlf2, -⟩ := app_kids hrep.1.wf hv2
    have hF1 : y.x.img.us.getD (h1 + 1) 0#32 = BitVec.ofNat 32 f1 := hfld1.1
    have hF2 : y.x.img.us.getD (h2 + 1) 0#32 = BitVec.ofNat 32 f2 := hfld2.1
    have hf1_32 := live32 hrep.1.wf hlf1
    have hf2_32 := live32 hrep.1.wf hlf2
    have hw1 := walk_app hv1 hf1 L1
    have hw2 := walk_app hv2 hf2 L2
    xcut (.hw f1 f2 (y1 :: L1) (y2 :: L2))
    · refine ⟨⟨hsp, hdf, hkept, h14, h15, hS14, hB15, hal, hlo1, harea, hlo, hφn, hφt, h13, hrep, hacc, hla, hlb⟩,
        hbx, hbp, ?_, ?_, hlf1, hlf2, hfn1.trans hw1.1, hargs1.trans hw1.2, hfn2.trans hw2.1, hargs2.trans hw2.2,
        ?_⟩
      · show (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 1) 0#32)).toNat = f1
        rw [hax]; exact unit_val hF1 hf1_32
      · show (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.r9.toBitVec.toNat + 1) 0#32)).toNat = f2
        rw [h9]; exact unit_val hF2 hf2_32
      · simp only [List.length_cons, hlen]
    · rw [← hB] at hm
      rw [LMem, frame_rel hb, ← hsp, KCells_eq]
      simp only [FrameS]
      xsep hm
    · exact Nat.add_lt_add_left hf1 _
  ·
    rename_i h5 h4a h4b hnm
    rw [hax, htag1] at h5 h4a
    rw [h9, htag2] at h4b
    obtain ⟨nA, usA, rfl⟩ := tag_const8 h4a
    obtain ⟨nB, usB, rfl⟩ := tag_const8 h4b
    have hw1 := walk_end hv1 (by intro _ _ h; cases h) L1
    have hw2 := walk_end hv2 (by intro _ _ h; cases h) L2
    obtain ⟨hnA, husA, hdA⟩ := const_kids2 hrep.1.wf hv1
    obtain ⟨hnB, husB, hdB⟩ := const_kids2 hrep.1.wf hv2
    have hFA := u64At_pack hfld1 (by lia) (by lia)
    have hFB := u64At_pack hfld2 (by lia) (by lia)
    have hFA1 : y.x.img.us.getD (h1 + 2) 0#32 = BitVec.ofNat 32 nA := hFA.1
    have hFB1 : y.x.img.us.getD (h2 + 2) 0#32 = BitVec.ofNat 32 nB := hFB.1
    rw [hax, h9] at hnm
    have hnn : nA = nB := units_eq hFA1 hFB1 (by lia) (by lia) hnm
    have hLA := hargs1.trans hw1.2
    have hLB := hargs2.trans hw2.2
    have hfA := hfn1.trans hw1.1
    have hfB := hfn2.trans hw2.1
    have hsl := spine_len y.a.a [] L1 h1 hfA hLA
    have hiA3 : s.regs.rax.toBitVec.toNat + 3 < y.x.img.us.length := by rw [hax]; rw [units_const] at hend1; lia
    have hiB3 : s.regs.r9.toBitVec.toNat + 3 < y.x.img.us.length := by rw [h9]; rw [units_const] at hend2; lia
    clear ra0 aa0 rb0 ab0 ra1 aa1 rb1 ab1 ra2 aa2 rb2 ab2
    obtain ⟨ra3, aa3⟩ := hU.unit s.regs.rax.toBitVec 12 3 rfl (by lia)
    obtain ⟨rb3, ab3⟩ := hU.unit s.regs.r9.toBitVec 12 3 rfl (by lia)
    xrun hk
    clear hU ra3 aa3 rb3 ab3
    spcallK hlel with (⟨y.S, y.B, y.fe, y.x, y.σ, y.φ, y.e, y.lo, y.lim, ⟨usA, usB⟩⟩ : KArgs V ConLecheX86.Prove.Lvl.Equiv.HH) (frame := F1)
    case hmem =>
      simp only [kat_unf, KCells_eq, ConLecheX86.Prove.Lvl.Equiv.sigEqL]
      rw [← hB]
      xent
    case h14 => show s.regs.r14.toBitVec = y.S; rw [h14]; exact hS14
    case h15 => show s.regs.r15.toBitVec = y.B; rw [h15]; exact hB15
    case hregs =>
      refine ⟨?_, ?_, Nat.lt_trans husA hh1, Nat.lt_trans husB hh2, hdA, hdB⟩
      · show (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 3) 0#32)).toNat = usA
        rw [hax]; exact unit_val hFA.2 (by lia)
      · show (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.r9.toBitVec.toNat + 3) 0#32)).toNat = usB
        rw [h9]; exact unit_val hFB.2 (by lia)
    case hrep => exact hrep
    case hn => exact hφt
    case htop => exact hφt
    case hlo => exact hlo
    case hneed =>
      show y.lo.toNat + 96 + 8 ≤ s.regs.rsp.toBitVec.toNat
      rw [cSlack_eq] at hlo1; lia
    case hacc => exact hacc
    case hxacc => trivial
    case harea =>
      have := harea.below (n := 48) (by rw [cSlack_eq] at hlo1; lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (any_absorb hm')))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hq hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      have hq' : isEquivLsHF2 usA usB y.σ = .ok (v1, σ1) := hq
      have hr1 : s1.regs.rax.toBitVec.toNat = obCode v1 := by rcases v1 with _ | _ | _ <;> exact hres1
      simp only [kat_unf, ConLecheX86.Prove.Lvl.Equiv.sigEqL]
      xrun hk
      ·
        rename_i hc1 hz
        have hvt := ob_one hr1 hc1
        subst hvt
        have hne' : s.regs.rbx.toBitVec ≠ s.regs.rax.toBitVec := fun he => by
          rw [he, beq_self_eq_true] at hz; exact Bool.noConfusion hz
        have hah : y.a.a ≠ h1 := fun he => hne' (BitVec.eq_of_toNat_eq (hbx.trans (he.trans hax.symm)))
        have hL1 : L1 ≠ [] := by
          rintro rfl
          exact hah ((spine_len y.a.a [] [] h1 hfA hLA).2 rfl).symm
        have hM := spine_lvl_true (e := y.e) (k := K y.fe n y.e) (fe := y.fe) (d := y.a.d)
          hfA hv1 hfB hv2 hLA hLB hnn hlen hq'
        xcut (.loop σ1 x1 φ1 y.a.a y.a.b h1 L1 L2)
        · refine ⟨⟨hsp, rfl, hkept, h14, h15, hS14, hB15, hal, hlo1, harea, hlo, hφn, hφt, h13, hrep, hacc, hla,
            hlb⟩, hbx, hbp, hax, hfA, hLA, hLB, hlen, hL1, hla, hlb, hM, hrep1, hgeo1, hext1, hφ1, hext1_pk,
            hacc.of_geom hgeo1⟩
        · rw [LMem, frame_rel hb, ← hsp]
          simp only [FrameS]
          xsep hm
        · show 2 * L1.length + 1 < 2 ^ 36 + h1
          have h0 := hsl.1
          simp only [List.length_nil, Nat.add_zero] at h0
          lia
      ·
        rename_i hc1 _
        have hM := spine_lvl_false (e := y.e) (k := K y.fe n y.e) (fe := y.fe) (d := y.a.d)
          hfA hv1 hfB hv2 hLA hLB hnn hlen hq' (ob_ne hr1 hc1)
        xend
        refine ConLecheX86.F2.Prove.F7.rmC.out_ret V false σ1 x1 φ1 ?_ rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
          ⟨hM, rfl, hrep1, hgeo1, hext1, hφ1, hext1_pk⟩ ?_
        · show _ = t.regs.rsp.toBitVec + 8#64
          rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · rw [hb]
          refine ret_mem_b (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
            (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec)
            (A := KCells V y.S y.B x1) (B := KnotWords y.S y.lim φ1 y.e)
            (C := ({ regs := HHD.regs, res := resB } : KSig HHD Bool).xcells y.a)
            (by rw [← hb]; rw [cSlack_eq] at hlo1; lia) (by lia)
            (SepProp.Satisfies.mono ?_ hm)
          xent
      ·
        rename_i hc1 hz
        have hvt := ob_one hr1 hc1
        subst hvt
        have he : y.a.a = h1 := hbx.symm.trans ((congrArg BitVec.toNat hz).trans hax)
        have h0 := hsl.1
        rw [he] at h0
        simp only [List.length_nil, Nat.add_zero] at h0
        obtain rfl : L1 = [] := List.eq_nil_of_length_eq_zero (by lia)
        obtain rfl : L2 = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen]; rfl)
        have hM : defeqSpineHF2 y.e (K y.fe n y.e) y.fe y.a.d y.a.a y.a.b y.σ = .ok (true, σ1) :=
          (spine_lvl_true (e := y.e) (k := K y.fe n y.e) (fe := y.fe) (d := y.a.d)
            hfA hv1 hfB hv2 hLA hLB hnn hlen hq').trans dl_nil
        xend
        refine ConLecheX86.F2.Prove.F7.rmC.out_ret V true σ1 x1 φ1 ?_ rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
          ⟨hM, rfl, hrep1, hgeo1, hext1, hφ1, hext1_pk⟩ ?_
        · show _ = t.regs.rsp.toBitVec + 8#64
          rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · rw [hb]
          refine ret_mem_b (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
            (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec)
            (A := KCells V y.S y.B x1) (B := KnotWords y.S y.lim φ1 y.e)
            (C := ({ regs := HHD.regs, res := resB } : KSig HHD Bool).xcells y.a)
            (by rw [← hb]; rw [cSlack_eq] at hlo1; lia) (by lia)
            (SepProp.Satisfies.mono ?_ hm)
          xent
  ·
    rename_i h5 h4 _
    rw [hax, htag1] at h5 h4
    have hw := walk_end hv1 (tag_not_app8 h5) L1
    have hM := spine_false_a (e := y.e) (k := K y.fe n y.e) (fe := y.fe) (d := y.a.d) (b := y.a.b)
      (hfn1.trans hw.1) hv1 (tag_not_const8 h4)
    xend
    refine ConLecheX86.F2.Prove.F7.rmC.out_ret V false y.σ y.x y.φ ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨hM, rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ ?_
    · show _ = t.regs.rsp.toBitVec + 8#64
      rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · rw [← hB] at hm
      rw [hb]
      refine ret_mem_b (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
        (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec)
        (A := KCells V y.S y.B y.x) (B := KnotWords y.S y.lim y.φ y.e)
        (C := ({ regs := HHD.regs, res := resB } : KSig HHD Bool).xcells y.a)
        (by rw [← hb]; rw [cSlack_eq] at hlo1; lia) (by lia)
        (SepProp.Satisfies.mono ?_ hm)
      rw [KCells_eq]
      xent
  ·
    rename_i h5 h4a h4b _
    rw [hax, htag1] at h5 h4a
    rw [h9, htag2] at h4b
    obtain ⟨nA, usA, rfl⟩ := tag_const8 h4a
    have hw1 := walk_end hv1 (by intro _ _ h; cases h) L1
    have hfA := hfn1.trans hw1.1
    have hLA := hargs1.trans hw1.2
    have hM : defeqSpineHF2 y.e (K y.fe n y.e) y.fe y.a.d y.a.a y.a.b y.σ = .ok (false, y.σ) := by
      by_cases happ : ∃ f y', v2 = .app f y'
      · obtain ⟨f2, y2, rfl⟩ := happ
        obtain ⟨hd, vb, LB, hfb, hvb, hLB, hl⟩ := walk_app_total hrep.1.wf hv2 L2
        exact spine_false_len hfA hv1 (hfn2.trans hfb) hvb hLA (hargs2.trans hLB) (by lia)
      · have hw2 := walk_end hv2 (fun f y' he => happ ⟨f, y', he⟩) L2
        exact spine_false_b hfA hv1 (hfn2.trans hw2.1) hv2 (tag_not_const8 h4b)
    xend
    refine ConLecheX86.F2.Prove.F7.rmC.out_ret V false y.σ y.x y.φ ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨hM, rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ ?_
    · show _ = t.regs.rsp.toBitVec + 8#64
      rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · rw [← hB] at hm
      rw [hb]
      refine ret_mem_b (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
        (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec)
        (A := KCells V y.S y.B y.x) (B := KnotWords y.S y.lim y.φ y.e)
        (C := ({ regs := HHD.regs, res := resB } : KSig HHD Bool).xcells y.a)
        (by rw [← hb]; rw [cSlack_eq] at hlo1; lia) (by lia)
        (SepProp.Satisfies.mono ?_ hm)
      rw [KCells_eq]
      xent
  ·
    rename_i h5 h4a h4b hnm _
    rw [hax, htag1] at h5 h4a
    rw [h9, htag2] at h4b
    obtain ⟨nA, usA, rfl⟩ := tag_const8 h4a
    obtain ⟨nB, usB, rfl⟩ := tag_const8 h4b
    have hw1 := walk_end hv1 (by intro _ _ h; cases h) L1
    have hw2 := walk_end hv2 (by intro _ _ h; cases h) L2
    obtain ⟨hnA, husA, -⟩ := const_kids2 hrep.1.wf hv1
    obtain ⟨hnB, husB, -⟩ := const_kids2 hrep.1.wf hv2
    have hFA := u64At_pack hfld1 (by lia) (by lia)
    have hFB := u64At_pack hfld2 (by lia) (by lia)
    have hFA1 : y.x.img.us.getD (h1 + 2) 0#32 = BitVec.ofNat 32 nA := hFA.1
    have hFB1 : y.x.img.us.getD (h2 + 2) 0#32 = BitVec.ofNat 32 nB := hFB.1
    rw [hax, h9, hFA1, hFB1] at hnm
    have hne : ¬ (nA = nB ∧ L1.length = L2.length) := by
      rintro ⟨rfl, -⟩
      rw [beq_self_eq_true] at hnm; exact Bool.noConfusion hnm
    have hM := spine_false_c (e := y.e) (k := K y.fe n y.e) (fe := y.fe) (d := y.a.d)
      (hfn1.trans hw1.1) hv1 (hfn2.trans hw2.1) hv2 (hargs1.trans hw1.2) (hargs2.trans hw2.2) hne
    xend
    refine ConLecheX86.F2.Prove.F7.rmC.out_ret V false y.σ y.x y.φ ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨hM, rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ ?_
    · show _ = t.regs.rsp.toBitVec + 8#64
      rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · rw [← hB] at hm
      rw [hb]
      refine ret_mem_b (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
        (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec)
        (A := KCells V y.S y.B y.x) (B := KnotWords y.S y.lim y.φ y.e)
        (C := ({ regs := HHD.regs, res := resB } : KSig HHD Bool).xcells y.a)
        (by rw [← hb]; rw [cSlack_eq] at hlo1; lia) (by lia)
        (SepProp.Satisfies.mono ?_ hm)
      rw [KCells_eq]
      xent
  ·
    rename_i h5a h5b _
    rw [hax, htag1] at h5a
    rw [h9, htag2] at h5b
    obtain ⟨f1, y1, rfl⟩ := tag_app8 h5a
    obtain ⟨hd, va, LA, hfa, hva, hLA, hl⟩ := walk_app_total hrep.1.wf hv1 L1
    have hw2 := walk_end hv2 (tag_not_app8 h5b) L2
    have hM := spine_false_len (e := y.e) (k := K y.fe n y.e) (fe := y.fe) (d := y.a.d)
      (hfn1.trans hfa) hva (hfn2.trans hw2.1) hv2 (hargs1.trans hLA) (hargs2.trans hw2.2) (by lia)
    xend
    refine ConLecheX86.F2.Prove.F7.rmC.out_ret V false y.σ y.x y.φ ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨hM, rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ ?_
    · show _ = t.regs.rsp.toBitVec + 8#64
      rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · rw [← hB] at hm
      rw [hb]
      refine ret_mem_b (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
        (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec)
        (A := KCells V y.S y.B y.x) (B := KnotWords y.S y.lim y.φ y.e)
        (C := ({ regs := HHD.regs, res := resB } : KSig HHD Bool).xcells y.a)
        (by rw [← hb]; rw [cSlack_eq] at hlo1; lia) (by lia)
        (SepProp.Satisfies.mono ?_ hm)
      rw [KCells_eq]
      xent

set_option maxHeartbeats 1600000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (n : Nat) (hK : KnotMeets V K n)
    (hrefl : ∀ fe f e d a σ, (K fe (f + 1) e).defeq d a a σ = .ok (true, σ))
    (y : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σc : RState) (xc : KImg V) (φc A B hA : Nat) (LA LB : List Handle) :
    (cuts V K n y R ra t).Region ((spineC V K n).Outcome 0 y R ra t) (.loop σc xc φc A B hA LA LB) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hS14, hB15, hal, hlo1, harea, hlo, hφn, hφt, h13, hrep, hacc, hla, hlb⟩,
    hbx, hbp, h12, hfA, hLA, hLB, hlen, hne, hlA, hlB, hmod, hrepc, hgeoc, hextc, hφc, hextc_pk, haccc⟩ := hpre
  have hb := t_of_s hsp
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have hrd : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := hB ▸ haccc.1.2.1
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14, hS14]; exact haccc.1.1
  have ht40 : 40 ≤ t.regs.rsp.toBitVec.toNat := by rw [cSlack_eq] at hlo1; lia
  obtain ⟨hsr, hsw⟩ : StackAt 40 t.regs.rsp.toBitVec := harea.guard (by rw [cSlack_eq] at hlo1; lia)
  rw [hb] at hsr hsw
  have hneB : LB ≠ [] := by
    rintro rfl; exact hne (List.eq_nil_of_length_eq_zero hlen)
  obtain ⟨f, yA, LA', hvA0, hLA', rfl⟩ := args_snoc hLA hne
  obtain ⟨g, yB, LB', hvB0, hLB', rfl⟩ := args_snoc hLB hneB
  obtain ⟨hfA', hyA, hlf, hlyA⟩ := app_kids hrep.1.wf hvA0
  obtain ⟨hgB, hyB, hlg, hlyB⟩ := app_kids hrep.1.wf hvB0
  have hvAc := hextc.viewE? hvA0
  have hvBc := hextc.viewE? hvB0
  obtain ⟨-, hFA, -, hendA, hA32⟩ := live_facts2 hrepc.1 hvAc
  obtain ⟨-, hFB, -, hendB, hB32⟩ := live_facts2 hrepc.1 hvBc
  have hu3A : (Node.e (.app f yA)).units = 3 := rfl
  have hu3B : (Node.e (.app g yB)).units = 3 := rfl
  have hiA : s.regs.rbx.toBitVec.toNat + 2 < xc.img.us.length := by rw [hbx]; lia
  have hiB : s.regs.rbp.toBitVec.toNat + 2 < xc.img.us.length := by rw [hbp]; lia
  have hyA32 := live32 hrep.1.wf hlyA
  have hyB32 := live32 hrep.1.wf hlyB
  have hfAf : Red.appFnS y.σ.store f = some hA := (walk_app hvA0 hfA' []).1.symm.trans hfA
  have hrA : (LA' ++ [yA]).reverse = yA :: LA'.reverse := by simp
  have hrB : (LB' ++ [yB]).reverse = yB :: LB'.reverse := by simp
  have hlen' : LA'.length = LB'.length := by simpa using hlen
  refine wpS_ent (P' := FrameS ra t s.regs.rsp.toBitVec ∗ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec xc.img.us ∗
      KRest V y.S y.B xc ∗ KnotWords y.S y.lim φc y.e ∗
      memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)) ?_ ?_
  · rw [LMem, frame_rel hb, ← hsp, KCells_eq, hB]
    xent
  have e40 : s.regs.rsp.toBitVec + 40#64 - 40#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e40] at hsr hsw
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by rw [hsp]; exact sub40_toNat ht40
  have htop := harea.2.1
  have hφ64 : φc < 2 ^ 64 := by have h := hφt; unfold fuelTop at h; lia
  simp only [FrameS, knotWords_unf]
  rw [hS]
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := xc.img.us) (by xent) hrd (fun hU => ?_)
  obtain ⟨ra2, aa2⟩ := hU.unit s.regs.rbx.toBitVec 8 2 rfl (by lia)
  obtain ⟨rb2, ab2⟩ := hU.unit s.regs.rbp.toBitVec 8 2 rfl (by lia)
  xrun hk
  ·
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.exhausted h14 h15 hdf hkept (end_any hm (by xent))
  ·
    rename_i heq hbor
    have hφ1 := fuelS_pos hbor hφ64
    rw [hbx, hbp] at heq
    have hyy : yA = yB := units_eq hFA.2 hFB.2 hyA32 hyB32 heq
    obtain ⟨m, hm1⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
    have hr : (K y.fe n y.e).defeq y.a.d yA yB σc = .ok (true, σc) := by
      rw [← hyy, hm1]; exact hrefl y.fe m y.e y.a.d yA σc
    have hM : defeqSpineHF2 y.e (K y.fe n y.e) y.fe y.a.d y.a.a y.a.b y.σ =
        defEqListH y.fe y.e (K y.fe n y.e) y.a.d LA'.reverse LB'.reverse σc := by
      rw [hmod, hrA, hrB]; exact dl_true hr
    xcut (.next σc xc (φc - 1) A B hA f g LA' LB')
    · refine ⟨⟨hsp, hdf, hkept, h14, h15, hS14, hB15, hal, hlo1, harea, hlo, hφn, hφt, h13, hrep, hacc, hla,
        hlb⟩, hbx, hbp, h12, ⟨yA, hvA0⟩, ⟨yB, hvB0⟩, hfAf, hLA', hLB', hlen', hlf, hlg,
        ⟨hM, hrepc, hgeoc, hextc, by lia, hextc_pk, haccc⟩⟩
    · rw [fuelS_sub1 hφ1 hφ64, ← hS, ← hB] at hm
      rw [LMem, frame_rel hb, ← hsp, KCells_eq]
      simp only [FrameS, knotWords_unf]
      xsep hm
    · show 2 * LA'.length + 2 < 2 * (LA' ++ [yA]).length + 1
      simp only [List.length_append, List.length_singleton]; lia
  ·
    rename_i hne'
    spcallK hK.defeq with (⟨y.S, y.B, y.fe, xc, σc, φc, y.e, y.lo, y.lim, ⟨yA, yB, y.a.d⟩⟩ : KArgs V HHD)
      (frame := F1)
    case hmem =>
      simp only [kat_unf, KCells_eq, knotWords_unf]
      rw [← hB, ← hS]
      xent
    case h14 => show s.regs.r14.toBitVec = y.S; rw [h14]; exact hS14
    case h15 => show s.regs.r15.toBitVec = y.B; rw [h15]; exact hB15
    case hregs =>
      refine ⟨?_, ?_, h13, hlyA.ext hextc, hlyB.ext hextc⟩
      · show (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = yA
        rw [hbx]; exact unit_val hFA.2 hyA32
      · show (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat = yB
        rw [hbp]; exact unit_val hFB.2 hyB32
    case hrep => exact hrepc
    case hn => show φc ≤ n; lia
    case htop => show φc ≤ fuelTop; lia
    case hlo => exact hlo
    case hneed =>
      show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
      rw [cSlack_eq] at hlo1; lia
    case hacc => exact haccc
    case hxacc => trivial
    case harea =>
      have := harea.below (n := 48) (by rw [cSlack_eq] at hlo1; lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hq hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      have hq' : (K y.fe n y.e).defeq y.a.d yA yB σc = .ok (v1, σ1) := hq
      have hr1 : s1.regs.rax.toBitVec.toNat = v1.toNat := hres1
      have hacc1 := haccc.of_geom hgeo1
      have hpk1 := ConLecheX86.F2.Prove.F7.KPadsKept.trans hextc hext1 hextc_pk hext1_pk
      simp only [kat_unf, KCells_eq]
      xrun hk
      ·
        rename_i h0
        obtain rfl := b_true hr1 h0
        have hM : defeqSpineHF2 y.e (K y.fe n y.e) y.fe y.a.d y.a.a y.a.b y.σ =
            defEqListH y.fe y.e (K y.fe n y.e) y.a.d LA'.reverse LB'.reverse σ1 := by
          rw [hmod, hrA, hrB]; exact dl_true hq'
        xcut (.next σ1 x1 φ1 A B hA f g LA' LB')
        · refine ⟨⟨hsp, rfl, hkept, h14, h15, hS14, hB15, hal, hlo1, harea, hlo, hφn, hφt, h13, hrep, hacc, hla,
            hlb⟩, hbx, hbp, h12, ⟨yA, hvA0⟩, ⟨yB, hvB0⟩, hfAf, hLA', hLB', hlen', hlf, hlg,
            ⟨hM, hrep1, hgeoc.trans hgeo1, hextc.trans hext1, Nat.le_trans hφ1 hφc, hpk1, hacc1⟩⟩
        · try rw [← hB] at hm
          rw [LMem, frame_rel hb, ← hsp, KCells_eq]
          simp only [FrameS]
          xsep hm
        · show 2 * LA'.length + 2 < 2 * (LA' ++ [yA]).length + 1
          simp only [List.length_append, List.length_singleton]; lia
      ·
        rename_i h0 _
        obtain rfl := b_false hr1 h0
        have hM : defeqSpineHF2 y.e (K y.fe n y.e) y.fe y.a.d y.a.a y.a.b y.σ = .ok (false, σ1) := by
          rw [hmod, hrA, hrB]; exact dl_false hq'
        xend
        refine ConLecheX86.F2.Prove.F7.rmC.out_ret V false σ1 x1 φ1 ?_ rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
          ⟨hM, rfl, hrep1, hgeoc.trans hgeo1, hextc.trans hext1, Nat.le_trans hφ1 hφc, hpk1⟩ ?_
        · show _ = t.regs.rsp.toBitVec + 8#64
          rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · try rw [← hB] at hm
          rw [hb]
          refine ret_mem_b (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
            (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec)
            (A := KCells V y.S y.B x1) (B := KnotWords y.S y.lim φ1 y.e)
            (C := ({ regs := HHD.regs, res := resB } : KSig HHD Bool).xcells y.a)
            (by rw [← hb]; rw [cSlack_eq] at hlo1; lia) (by lia)
            (SepProp.Satisfies.mono ?_ hm)
          rw [KCells_eq]
          xent

set_option maxHeartbeats 1600000 in
theorem r_next {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (y : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σc : RState) (xc : KImg V) (φc A B hA f g : Nat) (LA LB : List Handle) :
    (cuts V K n y R ra t).Region ((spineC V K n).Outcome 0 y R ra t) (.next σc xc φc A B hA f g LA LB) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hS14, hB15, hal, hlo1, harea, hlo, hφn, hφt, h13, hrep, hacc, hla, hlb⟩,
    hbx, hbp, h12, ⟨yA, hvA0⟩, ⟨yB, hvB0⟩, hfA, hLA, hLB, hlen, hlf, hlg, hmod, hrepc, hgeoc, hextc, hφc, hextc_pk,
    haccc⟩ := hpre
  have hb := t_of_s hsp
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have hrd : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := hB ▸ haccc.1.2.1
  have ht40 : 40 ≤ t.regs.rsp.toBitVec.toNat := by rw [cSlack_eq] at hlo1; lia
  obtain ⟨hsr, hsw⟩ : StackAt 40 t.regs.rsp.toBitVec := harea.guard (by rw [cSlack_eq] at hlo1; lia)
  rw [hb] at hsr hsw
  have hvAc := hextc.viewE? hvA0
  have hvBc := hextc.viewE? hvB0
  obtain ⟨-, hFA, -, hendA, hA32⟩ := live_facts2 hrepc.1 hvAc
  obtain ⟨-, hFB, -, hendB, hB32⟩ := live_facts2 hrepc.1 hvBc
  have hu3A : (Node.e (.app f yA)).units = 3 := rfl
  have hu3B : (Node.e (.app g yB)).units = 3 := rfl
  have hiA : s.regs.rbx.toBitVec.toNat + 2 < xc.img.us.length := by rw [hbx]; lia
  have hiB : s.regs.rbp.toBitVec.toNat + 2 < xc.img.us.length := by rw [hbp]; lia
  have hf32 := live32 hrep.1.wf hlf
  have hg32 := live32 hrep.1.wf hlg
  have hF1 : xc.img.us.getD (A + 1) 0#32 = BitVec.ofNat 32 f := hFA.1
  have hG1 : xc.img.us.getD (B + 1) 0#32 = BitVec.ofNat 32 g := hFB.1
  refine wpS_ent (P' := FrameS ra t s.regs.rsp.toBitVec ∗ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec xc.img.us ∗
      KRest V y.S y.B xc ∗ KnotWords y.S y.lim φc y.e ∗
      memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)) ?_ ?_
  · rw [LMem, frame_rel hb, ← hsp, KCells_eq, hB]
    xent
  have e40 : s.regs.rsp.toBitVec + 40#64 - 40#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e40] at hsr hsw
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by rw [hsp]; exact sub40_toNat ht40
  have htop := harea.2.1
  simp only [FrameS]
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := xc.img.us) (by xent) hrd (fun hU => ?_)
  obtain ⟨ra1, aa1⟩ := hU.unit s.regs.rbx.toBitVec 4 1 rfl (by lia)
  obtain ⟨rb1, ab1⟩ := hU.unit s.regs.rbp.toBitVec 4 1 rfl (by lia)
  xrun hk
  ·
    rename_i hne
    have hfh : f ≠ hA := by
      rintro rfl
      have : BitVec.setWidth 64 (xc.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32) = s.regs.r12.toBitVec := by
        apply BitVec.eq_of_toNat_eq; rw [h12, hbx]; exact unit_val hF1 hf32
      rw [this, beq_self_eq_true] at hne; exact Bool.noConfusion hne
    have hLAne : LA ≠ [] := by
      rintro rfl
      exact hfh ((spine_len f [] [] hA hfA hLA).2 rfl).symm
    xcut (.loop σc xc φc f g hA LA LB)
    · refine ⟨⟨hsp, hdf, hkept, h14, h15, hS14, hB15, hal, hlo1, harea, hlo, hφn, hφt, h13, hrep, hacc, hla,
        hlb⟩, ?_, ?_, h12, hfA, hLA, hLB, hlen, hLAne, hlf, hlg, ⟨hmod, hrepc, hgeoc, hextc, hφc, hextc_pk, haccc⟩⟩
      · show (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat = f
        rw [hbx]; exact unit_val hF1 hf32
      · show (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rbp.toBitVec.toNat + 1) 0#32)).toNat = g
        rw [hbp]; exact unit_val hG1 hg32
    · rw [← hB] at hm
      rw [LMem, frame_rel hb, ← hsp, KCells_eq]
      simp only [FrameS]
      xsep hm
    · show 2 * LA.length + 1 < 2 * LA.length + 2
      lia
  ·
    rename_i heq
    have hfh : f = hA := by
      have := congrArg BitVec.toNat heq
      rw [h12, hbx, unit_val hF1 hf32] at this; exact this
    rw [← hfh] at hfA
    have hl0 := (spine_len f [] LA f hfA hLA).1
    simp only [List.length_nil, Nat.add_zero] at hl0
    have hLA0 : LA = [] := List.eq_nil_of_length_eq_zero (by lia)
    subst hLA0
    have hLB0 : LB = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen]; rfl)
    subst hLB0
    have hM : defeqSpineHF2 y.e (K y.fe n y.e) y.fe y.a.d y.a.a y.a.b y.σ = .ok (true, σc) := hmod.trans dl_nil
    xend
    refine ConLecheX86.F2.Prove.F7.rmC.out_ret V true σc xc φc ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨hM, rfl, hrepc, hgeoc, hextc, hφc, hextc_pk⟩ ?_
    · show _ = t.regs.rsp.toBitVec + 8#64
      rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · rw [← hB] at hm
      rw [hb]
      refine ret_mem_b (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
        (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec)
        (A := KCells V y.S y.B xc) (B := KnotWords y.S y.lim φc y.e)
        (C := ({ regs := HHD.regs, res := resB } : KSig HHD Bool).xcells y.a)
        (by rw [← hb]; rw [cSlack_eq] at hlo1; lia) (by lia)
        (SepProp.Satisfies.mono ?_ hm)
      rw [KCells_eq]
      xent

/-! ## The function -/

theorem defeq_spine_meets_code {k : Nat} (hk : XInfixAt code k) {n : Nat} (hK : KnotMeets V K n)
    (hrefl : ∀ fe f e d a σ, (K fe (f + 1) e).defeq d a a σ = .ok (true, σ))
    (hlel : (lelC V).Meets 0 (Kraken.Labels.label! "lvl_equiv_list")) :
    (spineC V K n).Meets 0 (Kraken.Labels.label! "defeq_spine") := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hmem' : t.dmem ⊨ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((KCells V y.S y.B y.x ∗ (((y.S + 56#64) ↦₆₄ y.lim) ∗ ((y.S + 64#64) ↦₆₄ BitVec.ofNat 64 y.φ) ∗
        ((y.S + 1240#64) ↦₆₄ BitVec.ofNat 64 y.e.toNat)) ∗
          memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)) := by
    refine SepProp.Satisfies.mono ?_ hmem
    show (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
      ((KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ SepProp.emp ∗
        memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R) ⊢ _
    rw [knotWords_unf, memRegion_zero]
    xent
  exact (cuts V K n y R ra t).runs_label (fun
      | .entry => r_entry V K hk n y R ra t
      | .hw h1 h2 L1 L2 => r_hw V K hk n hlel y R ra t h1 h2 L1 L2
      | .loop σc xc φc A B hA LA LB => r_loop V K hk n hK hrefl y R ra t σc xc φc A B hA LA LB
      | .next σc xc φc A B hA f g LA LB => r_next V K hk n y R ra t σc xc φc A B hA f g LA LB) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem'

end ConLecheX86.F2.Prove.F7.Spine
