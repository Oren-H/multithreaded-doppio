import ConLecheX86.Prove.F11.ExtKeep.NestWalk
import ConLecheX86.Prove.F11.DgenSpec

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace ConLecheX86.Prove.F11.ExtKeep.NestAnch

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.ExtKeep
open ConLecheX86.Prove.F11.ExtKeep.TierLaw (KeepsExtTop)
open ConLecheX86.Prove.F11.ExtKeep.DKA
open scoped ConLecheX86.Prove.F11.ExtKeep.DKA
open scoped ConLecheX86.Prove.F11.ExtKeep.Shared
open scoped ConLecheX86.Prove.F11.ExtKeep.Replace
open scoped ConLecheX86.Prove.F11.ExtKeep.NestWalk

/-! ## The anchors -/

/-- A level list of the store: a level-list node, or the level list of a constant node. -/
def AnchLs (st : Store) (us : Handle) : Prop :=
  (st.viewLs? us).isSome = true ∨ ∃ hd n : Handle, st.viewE? hd = some (.const n us)

/-- A table entry's shallow anchors. -/
def NfAnch (st : Store) (e : NestCtorNf) : Prop :=
  Leaf.LiveNm st e.ctor ∧ AnchLs st e.lvls ∧ LiveE st e.ty ∧ ∀ h ∈ e.ds, LiveE st h

/-- Every entry of the nest state's table is anchored. -/
def TblAnch (st : Store) (ns : NestState) : Prop := ∀ e ∈ ns.ctorNfs.toList, NfAnch st e

/-- A store predicate that a store extension keeps. -/
def XSt (P : Store → Prop) : Prop := ∀ st st' : Store, st.Ext st' → P st → P st'

theorem XSt.triv : XSt (fun _ => True) := fun _ _ _ h => h

theorem XSt.and {P Q : Store → Prop} (hP : XSt P) (hQ : XSt Q) : XSt (fun st => P st ∧ Q st) :=
  fun st st' hx h => ⟨hP st st' hx h.1, hQ st st' hx h.2⟩

theorem XSt.forall_mem {β : Type} {l : List β} {p : β → Store → Prop} (hp : ∀ b, XSt (p b)) :
    XSt (fun st => ∀ b ∈ l, p b st) :=
  fun st st' hx h b hb => hp b st st' hx (h b hb)

theorem XSt.liveE (h : Handle) : XSt (fun st => LiveE st h) := fun _ _ hx hl => LiveE.ext hx hl

theorem XSt.viewE (h : Handle) (v : NodeE) : XSt (fun st => st.viewE? h = some v) :=
  fun _ _ hx hv => hx.viewE? hv

theorem XSt.liveNm (n : Handle) : XSt (fun st => Leaf.LiveNm st n) := by
  intro st st' hx hl
  obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp (show (st.decodeN n).isSome = true from hl)
  show (st'.decodeN n).isSome = true
  rw [ConLecheX86.Link.decodeN_ext hx hx']; rfl

theorem XSt.anchLs (us : Handle) : XSt (fun st => AnchLs st us) := by
  intro st st' hx h
  rcases h with h | ⟨hd, n, hv⟩
  · left
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp h
    rw [hx.viewLs? hx']; rfl
  · exact Or.inr ⟨hd, n, hx.viewE? hv⟩

theorem XSt.nfAnch (e : NestCtorNf) : XSt (fun st => NfAnch st e) := by
  intro st st' hx ⟨h1, h2, h3, h4⟩
  exact ⟨XSt.liveNm _ st st' hx h1, XSt.anchLs _ st st' hx h2, LiveE.ext hx h3,
    fun h hh => LiveE.ext hx (h4 h hh)⟩

theorem XSt.tblAnch (ns : NestState) : XSt (fun st => TblAnch st ns) :=
  fun st st' hx h e he => XSt.nfAnch e st st' hx (h e he)

theorem XSt.ovlDec (fe : EnvV) : XSt (fun st => OvlDec st fe) := fun _ _ hx h => h.of_ext hx

theorem XSt.envDec (fe : EnvV) : XSt (fun st => EnvDec st fe) := fun _ _ hx h => h.of_step hx

theorem NfAnch.intro {st : Store} {e : NestCtorNf} (h1 : Leaf.LiveNm st e.ctor) (h2 : AnchLs st e.lvls)
    (h3 : LiveE st e.ty) (h4 : ∀ h ∈ e.ds, LiveE st h) : NfAnch st e := ⟨h1, h2, h3, h4⟩

/-- **A push of an anchored entry keeps the table anchored**, whatever else of the state changes. -/
theorem TblAnch.push {st : Store} {ns : NestState} {nf : NestCtorNf} (h : TblAnch st ns) (hn : NfAnch st nf)
    (ns' : NestState) (he : ns'.ctorNfs = ns.ctorNfs.push nf) : TblAnch st ns' := by
  intro e hm
  rw [he, Array.toList_push, List.mem_append] at hm
  rcases hm with hm | hm
  · exact h e hm
  · rw [List.mem_singleton] at hm; subst hm; exact hn

/-- A state with the same table. -/
theorem TblAnch.same {st : Store} {ns : NestState} (h : TblAnch st ns) (ns' : NestState)
    (he : ns'.ctorNfs = ns.ctorNfs) : TblAnch st ns' := by
  intro e hm; rw [he] at hm; exact h e hm

theorem TblAnch.empty (st : Store) : TblAnch st {} := by
  intro e hm; exact nomatch hm

/-- The two forms the search applies (`apply`, then `rfl` on the table equation, then the hypotheses). -/
theorem TblAnch.push' {st : Store} {ns ns' : NestState} {nf : NestCtorNf}
    (he : ns'.ctorNfs = ns.ctorNfs.push nf) (h : TblAnch st ns) (hn : NfAnch st nf) : TblAnch st ns' :=
  h.push hn ns' he

theorem TblAnch.same' {st : Store} {ns ns' : NestState} (he : ns'.ctorNfs = ns.ctorNfs) (h : TblAnch st ns) :
    TblAnch st ns' := h.same ns' he

/-! ## The reading at a well-formed exit -/

theorem decodeLs_of_constView {st : Store} {hd n us : Handle} (hv : st.viewE? hd = some (.const n us))
    (hs : (st.decodeE hd).isSome = true) : (st.decodeLs us).isSome = true := by
  have e : st.decodeE hd = opt2 ConLeche.Expr.const (below hd n (st.decodeN n)) (below hd us (st.decodeLs us)) := by
    rw [Store.decodeE.eq_def, hv]
  rw [e] at hs
  cases h1 : below hd n (st.decodeN n) <;> cases h2 : below hd us (st.decodeLs us) <;>
    simp only [h1, h2, opt2, Option.isSome_none, Option.isSome_some, Bool.false_eq_true] at hs
  rename_i a b
  have hb : (below hd us (st.decodeLs us)).isSome = true := by rw [h2]; rfl
  rw [(ConLecheX86.Link.below_of_isSome hb).2] at hb
  exact hb

theorem AnchLs.decodeLs {st : Store} (hwf : st.WF) {us : Handle} (h : AnchLs st us) :
    (st.decodeLs us).isSome = true := by
  rcases h with h | ⟨hd, n, hv⟩
  · obtain ⟨hs, hhs⟩ := Option.isSome_iff_exists.mp h
    exact ConLecheX86.Link.decodeLs_isSome_of_view hwf hhs
  · exact decodeLs_of_constView hv (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)

/-- The entry forms of the anchor the nest contracts' registers carry. -/
theorem AnchLs.of_lsLen {st : Store} {us : Handle} (h : (st.lsLen? us).isSome = true) : AnchLs st us := by
  left; unfold Store.lsLen? at h; rwa [Option.isSome_map] at h

theorem AnchLs.of_decodeLs {st : Store} {us : Handle} (h : (st.decodeLs us).isSome = true) : AnchLs st us := by
  left
  unfold Store.decodeLs at h
  cases hv : st.viewLs? us with
  | none => rw [hv] at h; exact absurd h (by simp)
  | some _ => rfl

/-- A live entry is anchored (the entry's table, read from the registers' `NfLive`). -/
theorem NfAnch.of_nfLive {st : Store} {e : NestCtorNf} (h : Dgen.NfLive st e) : NfAnch st e :=
  ⟨h.1, AnchLs.of_decodeLs h.2.1, h.2.2.1, h.2.2.2⟩

theorem TblAnch.of_nfLive {st : Store} {ns : NestState} (h : ∀ e ∈ ns.ctorNfs.toList, Dgen.NfLive st e) :
    TblAnch st ns := fun e he => NfAnch.of_nfLive (h e he)

/-- **An anchored entry is live at a well-formed store** (the reading at the contract's exit). -/
theorem NfAnch.nfLive {st : Store} (hwf : st.WF) {e : NestCtorNf} (h : NfAnch st e) : Dgen.NfLive st e :=
  ⟨h.1, h.2.1.decodeLs hwf, h.2.2.1, h.2.2.2⟩

theorem TblAnch.nfLive {st : Store} (hwf : st.WF) {ns : NestState} (h : TblAnch st ns) :
    ∀ e ∈ ns.ctorNfs.toList, Dgen.NfLive st e :=
  fun e he => (h e he).nfLive hwf

/-! ## Runs that establish a store predicate -/

/-- Every accepting run of `m`, from a store with `StOK` and `P`, ends at a store where `Q` holds of its
answer. -/
def HT {ε α : Type} (P : Store → Prop) (m : StateT RState (Except ε) α) (Q : α → Store → Prop) : Prop :=
  ∀ σ v σ', m σ = .ok (v, σ') → StOK σ.store → P σ.store → Q v σ'.store

theorem HT.pure {ε α : Type} {P : Store → Prop} {Q : α → Store → Prop} {a : α}
    (h : ∀ st, StOK st → P st → Q a st) : HT P (Pure.pure a : StateT RState (Except ε) α) Q := by
  intro σ v σ' hr hok hp
  obtain ⟨rfl, rfl⟩ := dkA_pure_ok hr
  exact h _ hok hp

theorem HT.fail {α : Type} {P : Store → Prop} {Q : α → Store → Prop} (x : CheckError) :
    HT P (@Ind.fail RState α x) Q := by
  intro σ v σ' h
  have h' : (Except.error x.exit : Except Exit (α × RState)) = .ok (v, σ') := h
  cases h'

/-- A step whose answer is not needed: the predicate rides across it. -/
theorem HT.bindX {ε α β : Type} {P : Store → Prop} {m : StateT RState (Except ε) α}
    {f : α → StateT RState (Except ε) β} {Q : β → Store → Prop}
    (hd : DKX m) (hP : XSt P) (hf : ∀ a, HT P (f a) Q) : HT P (m >>= f) Q := by
  intro σ v σ' h hok hp
  obtain ⟨a, σ1, h1, h2⟩ := dkA_bind_ok h
  have hx := hd σ a σ1 h1 hok
  exact hf a σ1 v σ' h2 hx.1 (hP _ _ hx.2 hp)

/-- A step with a known post: the predicate rides across it and the post joins it. -/
theorem HT.bindK {ε α β : Type} {P P0 : Store → Prop} {m : StateT RState (Except ε) α} {R : α → Store → Prop}
    {f : α → StateT RState (Except ε) β} {Q : β → Store → Prop}
    (hm : HT P0 m R) (hd : DKX m) (hpre : ∀ st, StOK st → P st → P0 st) (hP : XSt P)
    (hf : ∀ a, HT (fun st => P st ∧ R a st) (f a) Q) : HT P (m >>= f) Q := by
  intro σ v σ' h hok hp
  obtain ⟨a, σ1, h1, h2⟩ := dkA_bind_ok h
  have hx := hd σ a σ1 h1 hok
  exact hf a σ1 v σ' h2 hx.1 ⟨hP _ _ hx.2 hp, hm σ a σ1 h1 hok (hpre _ hok hp)⟩

theorem HT.conseq {ε α : Type} {P P0 : Store → Prop} {m : StateT RState (Except ε) α}
    {Q Q0 : α → Store → Prop} (hm : HT P0 m Q0) (hpre : ∀ st, StOK st → P st → P0 st)
    (hpost : ∀ a st, Q0 a st → Q a st) : HT P m Q :=
  fun σ v σ' h hok hp => hpost _ _ (hm σ v σ' h hok (hpre _ hok hp))

theorem HT.ite {ε α : Type} {P : Store → Prop} {Q : α → Store → Prop} {c : Prop} [Decidable c]
    {a b : StateT RState (Except ε) α} (ha : HT P a Q) (hb : HT P b Q) : HT P (if c then a else b) Q := by
  split
  · exact ha
  · exact hb

theorem HT.dite {ε α : Type} {P : Store → Prop} {Q : α → Store → Prop} {c : Prop} [Decidable c]
    {a : c → StateT RState (Except ε) α} {b : ¬c → StateT RState (Except ε) α}
    (ha : ∀ h, HT P (a h) Q) (hb : ∀ h, HT P (b h) Q) : HT P (if h : c then a h else b h) Q := by
  split
  · exact ha _
  · exact hb _

theorem HT.bind_ite {ε α β : Type} {P : Store → Prop} {Q : β → Store → Prop} {c : Prop} [Decidable c]
    {a b : StateT RState (Except ε) α} {f : α → StateT RState (Except ε) β}
    (ha : HT P (a >>= f) Q) (hb : HT P (b >>= f) Q) : HT P ((if c then a else b) >>= f) Q := by
  split
  · exact ha
  · exact hb

theorem HT.bind_dite {ε α β : Type} {P : Store → Prop} {Q : β → Store → Prop} {c : Prop} [Decidable c]
    {a : c → StateT RState (Except ε) α} {b : ¬c → StateT RState (Except ε) α}
    {f : α → StateT RState (Except ε) β}
    (ha : ∀ h, HT P (a h >>= f) Q) (hb : ∀ h, HT P (b h >>= f) Q) :
    HT P ((if h : c then a h else b h) >>= f) Q := by
  split
  · exact ha _
  · exact hb _

theorem HT.bind_assoc {ε α β γ : Type} {P : Store → Prop} {Q : γ → Store → Prop}
    {m : StateT RState (Except ε) α} {g : α → StateT RState (Except ε) β} {f : β → StateT RState (Except ε) γ}
    (h : HT P (m >>= fun x => g x >>= f) Q) : HT P ((m >>= g) >>= f) Q := by
  rw [LawfulMonad.bind_assoc]; exact h

/-- A `mapM` whose every step establishes a store-stable fact of its answer. -/
theorem HT.mapM {α β : Type} {f : α → AM RState β} {p : β → Store → Prop} (hp : ∀ b, XSt (p b))
    (hf : ∀ a, HT (fun _ => True) (f a) p) (hd : ∀ a, DKX (f a)) :
    ∀ l : List α, HT (fun _ => True) (l.mapM f) (fun bs st => ∀ b ∈ bs, p b st) := by
  intro l
  induction l with
  | nil =>
    rw [List.mapM_nil]
    exact HT.pure fun _ _ _ b hb => nomatch hb
  | cons a l ih =>
    rw [List.mapM_cons]
    refine HT.bindK (hf a) (hd a) (fun _ _ _ => trivial) XSt.triv fun b => ?_
    refine HT.bindK ih (dkx_mapM hd l) (fun _ _ _ => trivial) (XSt.and XSt.triv (hp b)) fun bs => ?_
    refine HT.pure fun st _ h c hc => ?_
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1.2
    · exact h.2 c hc

variable (T : TierI)

theorem ht_view (h : Handle) :
    HT (fun _ => True) (@Ind.view RState T.I h) (fun v st => st.viewE? h = some v) := by
  intro σ v σ' hr hok _
  unfold Ind.view at hr
  obtain ⟨st, σ1, h1, h2⟩ := dkA_bind_ok hr
  obtain ⟨e1, e2⟩ := dkA_getStore_ok T h1
  subst e1; subst σ1
  cases hv : σ.store.viewE? h with
  | none =>
    rw [hv] at h2
    exact (HT.fail (P := fun _ => True) (Q := fun _ _ => False) _ σ v σ' h2 hok trivial).elim
  | some w =>
    rw [hv] at h2
    obtain ⟨rfl, rfl⟩ := dkA_pure_ok h2
    exact hv

theorem ht_failDanglingE {α : Type} {P : Store → Prop} {Q : α → Store → Prop} :
    HT P (@failDanglingE RState α) Q := HT.fail _

/-! ## The search -/

open Lean Meta Elab Tactic in
/-- The main goal's head (after its binders) is the constant `c`. -/
scoped elab "ht_is " c:ident : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let n ← realizeGlobalConstNoOverload c
    unless t.getForallBody.isAppOf n do throwError "ht_is: not a {n} goal"

open Lean Meta Elab Tactic in
/-- An `∀ a, HT …` / `∀ a, DKX …` / `∀ a, XSt …` goal: introduce one binder. -/
scoped elab "ht_intro" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    unless t.isForall do throwError "ht_intro: not a ∀"
    let b := t.getForallBody
    unless b.isAppOf ``HT || b.isAppOf ``DKX || b.isAppOf ``XSt do throwError "ht_intro: not a run goal"
    let (_, g') ← g.intro1
    replaceMainGoal [g']

open Lean Meta Elab Tactic in
/-- An implication between store predicates (a pre or a post side goal of the search). -/
scoped elab "ht_isSide" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    unless t.isForall do throwError "ht_isSide: not a ∀"
    let b := t.getForallBody
    if b.isAppOf ``HT || b.isAppOf ``DKX || b.isAppOf ``XSt then throwError "ht_isSide: a run goal"

open Lean Meta Elab Tactic in
/-- Split every conjunction among the hypotheses, syntactically (a definition that unfolds to one stays). -/
scoped elab "ht_ands" : tactic => do
  let g ← getMainGoal
  let g ← g.casesAnd
  replaceMainGoal [g]

open Lean Meta Elab Tactic in
/-- The goal is syntactically a conjunction: split it. -/
scoped elab "ht_andI" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    unless t.isAppOf ``And do throwError "ht_andI: not a conjunction"
    let gs ← g.apply (mkConst ``And.intro)
    replaceMainGoal gs

open Lean Meta Elab Tactic in
/-- A hypothesis `∀ …, HT _ _ _` (an induction hypothesis, a section fact), applied by reducible matching. -/
scoped elab "ht_hyp" : tactic => do
  let g ← getMainGoal
  g.withContext do
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.getForallBody.isAppOf ``HT then
        try
          let gs ← withReducible (g.apply (.fvar d.fvarId))
          replaceMainGoal gs
          return
        catch _ => pure ()
    throwError "ht_hyp: no hypothesis applies"

/-- The atoms a stable predicate is made of. -/
scoped syntax "ht_stable_atom" : tactic
macro_rules | `(tactic| ht_stable_atom) => `(tactic| fail "ht_stable_atom: none")
macro_rules | `(tactic| ht_stable_atom) => `(tactic| exact XSt.triv)
macro_rules | `(tactic| ht_stable_atom) => `(tactic| exact XSt.liveE _)
macro_rules | `(tactic| ht_stable_atom) => `(tactic| exact XSt.viewE _ _)
macro_rules | `(tactic| ht_stable_atom) => `(tactic| exact XSt.liveNm _)
macro_rules | `(tactic| ht_stable_atom) => `(tactic| exact XSt.anchLs _)
macro_rules | `(tactic| ht_stable_atom) => `(tactic| exact XSt.nfAnch _)
macro_rules | `(tactic| ht_stable_atom) => `(tactic| exact XSt.tblAnch _)
macro_rules | `(tactic| ht_stable_atom) => `(tactic| exact XSt.ovlDec _)
macro_rules | `(tactic| ht_stable_atom) => `(tactic| exact XSt.envDec _)

scoped syntax "ht_stable" : tactic
macro_rules
  | `(tactic| ht_stable) => `(tactic| repeat' (first
      | ht_stable_atom
      | (refine XSt.and ?_ ?_)
      | (refine XSt.forall_mem fun _ => ?_)))

/-- The atoms of a side goal. -/
scoped syntax "ht_atom" : tactic
macro_rules | `(tactic| ht_atom) => `(tactic| fail "ht_atom: none")
macro_rules | `(tactic| ht_atom) => `(tactic| trivial)
macro_rules | `(tactic| ht_atom) => `(tactic| exact fun _ h => nomatch h)
macro_rules | `(tactic| ht_atom) => `(tactic| exact Or.inr ⟨_, _, ‹_›⟩)
macro_rules | `(tactic| ht_atom) => `(tactic| (apply TblAnch.same'; rfl; assumption))
macro_rules | `(tactic| ht_atom) => `(tactic| (apply TblAnch.push'; rfl; assumption; assumption))
macro_rules | `(tactic| ht_atom) => `(tactic| (ht_is NfAnch; apply NfAnch.intro))
macro_rules | `(tactic| ht_atom) => `(tactic| exact TblAnch.empty _)
macro_rules | `(tactic| ht_atom) => `(tactic| assumption)

/-- **A side goal** (`∀ st, StOK st → P st → P0 st`, `∀ a st, Q0 a st → Q a st`): introduce, split the
conjunctions, close every atom. -/
scoped syntax "ht_close" : tactic
macro_rules
  | `(tactic| ht_close) => `(tactic| (intros; ht_ands; (try dsimp only at *); (repeat' (first | ht_andI | ht_atom)); done))

scoped syntax "ht_known" : tactic
macro_rules | `(tactic| ht_known) => `(tactic| fail "ht_known: none")
macro_rules | `(tactic| ht_known) => `(tactic| ht_hyp)
macro_rules | `(tactic| ht_known) => `(tactic| apply ht_view)

scoped syntax "htY" : tactic
macro_rules
  | `(tactic| htY) => `(tactic| repeat' (first
      | (ht_is DKX; dkY; done)
      | (ht_is XSt; ht_stable; done)
      | (ht_isSide; ht_close)
      | ht_intro
      | with_reducible assumption
      | with_reducible exact HT.fail _
      | with_reducible exact ht_failDanglingE
      | with_reducible (refine HT.pure ?_)
      | (with_reducible apply HT.conseq; with_reducible ht_known)
      | (with_reducible apply HT.bindK; with_reducible ht_known)
      | with_reducible (refine HT.bind_ite ?_ ?_)
      | with_reducible (refine HT.bind_dite (fun _ => ?_) (fun _ => ?_))
      | with_reducible (refine HT.bind_assoc ?_)
      | with_reducible (refine HT.bindX ?_ ?_ (fun _ => ?_))
      | with_reducible (refine HT.ite ?_ ?_)
      | with_reducible (refine HT.dite (fun _ => ?_) (fun _ => ?_))
      | (dsimp only)
      | split))

/-! ## `nestCtorNf`: the entry is anchored -/

section Read

variable (hRF : ∀ (ctx : NestCtx) (prog : List NestHole) (n : Nat) (e : Handle) (σ : RState) (r : Handle)
    (σ' : RState), (@replaceFVars RState T.I (.holeImg ctx prog n) e) σ = .ok (r, σ') → StOK σ.store →
    LiveE σ'.store r)

/-! ## The walk's mutual block: the table stays anchored -/

section Block

variable (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx)

variable (hGC : ∀ (fe : EnvV) (nPc : Nat) (cs : List Handle) (out : List (CValH × Nat)) (σ : RState)
    (r : List (CValH × Nat)) (σ' : RState), (@nestGroupCtors RState T.I fe nPc cs out) σ = .ok (r, σ') →
    StOK σ.store → OvlDec σ.store fe → EnvDec σ.store fe → (∀ c ∈ out, Leaf.LiveNm σ.store c.1.name) →
    ∀ c ∈ r, Leaf.LiveNm σ'.store c.1.name)

/-! ## The block at every fuel -/

/-! ## The seeds and the root frame -/

end Block

end Read

end ConLecheX86.Prove.F11.ExtKeep.NestAnch
