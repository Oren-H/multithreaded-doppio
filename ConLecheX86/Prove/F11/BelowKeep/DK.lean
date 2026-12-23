import ConLecheX86.Prove.F11.BelowKeep.Tier
import ConLecheX86.Prove.F11.BelowKeep.Levels
import ConLecheX86.Prove.F11.BelowKeep.Infer
import ConLecheX86.Prove.F11.DgenDeclKeepA

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.BelowKeep
open ConLecheX86.Prove.F11.BelowKeep.TierLaw (KeepsExtTop)

namespace ConLecheX86.Prove.F11.BelowKeep.DKA

/-! ## The walks of the shared layer, from the store the walk started at -/

theorem inst1Go_extD (v : Handle) : ∀ (h : Handle) (d : Nat) (s : WS) (r : Handle) (s' : WS)
    (D : Store), inst1Go v h d s = some (r, s') → ExtTop D s.st → ExtTop D s'.st :=
  fun h d s r s' _ hr hD => hD.trans (inst1Go_ext v h d s r s' hr)

theorem absRange_extD (p : MemoPolicy) (d k : Nat) : ∀ (h : Handle),
    (∀ (c : Nat) (s : WS) (r : Handle) (s' : WS) (D : Store),
      absRangeGo p d k h c s = some (r, s') → ExtTop D s.st → ExtTop D s'.st) ∧
    (∀ (c : Nat) (s : WS) (r : Handle) (s' : WS) (D : Store),
      absRangeEnter p d k h c s = some (r, s') → ExtTop D s.st → ExtTop D s'.st) :=
  fun h =>
    ⟨fun c s r s' _ hr hD => hD.trans (ConLecheX86.Prove.F11.BelowKeep.Infer.absRangeGo_decl p d k h c s r s' hr),
     fun _c _s _r _s' _ hr hD =>
       hD.trans (ConLecheX86.Prove.F11.BelowKeep.Infer.absRangeEnter_of
         (ConLecheX86.Prove.F11.BelowKeep.Infer.absRangeGo_decl p d k h) hr)⟩

/-! ## Runs of the tier's monad that keep `decl` -/

/-- **A run keeps the declaration words**: every accepting run leaves `store.decl` as it found it. -/
def DKX {ε α : Type} (m : StateT RState (Except ε) α) : Prop :=
  ∀ σ v σ', m σ = .ok (v, σ') → ExtTop σ.store σ'.store

theorem DKX.pure {ε α : Type} (a : α) : DKX (Pure.pure a : StateT RState (Except ε) α) := by
  intro σ v σ' h
  have h' : (Except.ok (a, σ) : Except ε (α × RState)) = .ok (v, σ') := h
  cases h'; rfl

theorem DKX.bind {ε α β : Type} {m : StateT RState (Except ε) α} {f : α → StateT RState (Except ε) β}
    (h1 : DKX m) (h2 : ∀ a, DKX (f a)) : DKX (m >>= f) := by
  intro σ v σ' h
  have e : (m >>= f) σ = (m σ) >>= (fun p => f p.1 p.2) := rfl
  rw [e] at h
  cases hm : m σ with
  | error x => rw [hm] at h; exact nomatch h
  | ok p =>
    rw [hm] at h
    obtain ⟨a, σ1⟩ := p
    exact (h2 a σ1 v σ' h).transR (h1 σ a σ1 hm)

theorem DKX.fail {α : Type} (x : CheckError) : DKX (@Ind.fail RState α x) := by
  intro σ v σ' h
  have h' : (Except.error x.exit : Except Exit (α × RState)) = .ok (v, σ') := h
  cases h'

theorem DKX.ite {ε α : Type} {c : Prop} [Decidable c] {a b : StateT RState (Except ε) α} (ha : DKX a)
    (hb : DKX b) : DKX (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem DKX.dite {ε α : Type} {c : Prop} [Decidable c] {a : c → StateT RState (Except ε) α}
    {b : ¬c → StateT RState (Except ε) α} (ha : ∀ h, DKX (a h)) (hb : ∀ h, DKX (b h)) :
    DKX (if h : c then a h else b h) := by
  split
  · exact ha _
  · exact hb _

/-- A join point of a `do` block (a `have` of a run-valued function): its runs keep `decl`, and the rest
is proved for any function whose runs do. -/
theorem DKX.let_fn {ε β γ α : Type} {v : β → StateT RState (Except ε) γ}
    {k : (β → StateT RState (Except ε) γ) → StateT RState (Except ε) α}
    (hv : ∀ b, DKX (v b)) (hk : ∀ j : β → StateT RState (Except ε) γ, (∀ b, DKX (j b)) → DKX (k j)) :
    DKX (k v) := hk v hv

/-- Any other `have` (a value): the rest is proved for every value. -/
theorem DKX.let_gen {ε β α : Type} {v : β} {k : β → StateT RState (Except ε) α} (hk : ∀ x, DKX (k x)) :
    DKX (k v) := hk v

open Lean Meta Elab Tactic in
/-- A `have` at the head of a `DKX` goal, kept abstract (no inlining of join points). -/
scoped elab "dkY_let" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    unless t.isAppOfArity ``DKX 3 do throwError "dkY_let: not a DKX goal"
    let m := t.appArg!
    let .letE n ty v b _ := m | throwError "dkY_let: not a let"
    let k := Expr.lam n ty b .default
    let isJp ← match (← whnfR ty) with
      | .forallE _ _ cod _ =>
        if cod.hasLooseBVars then pure false else pure ((← whnfR cod).isAppOf ``StateT)
      | _ => pure false
    let pf ← if isJp then mkAppOptM ``DKX.let_fn #[none, none, none, none, some v, some k]
      else mkAppOptM ``DKX.let_gen #[none, none, none, some v, some k]
    let gs ← g.apply pf
    let mut out := #[]
    for g' in gs do
      let (_, g'') ← g'.intros
      let ty' ← instantiateMVars (← g''.getType)
      out := out.push (← g''.replaceTargetDefEq (← Core.betaReduce ty'))
    replaceMainGoal out.toList

open Lean Meta Elab Tactic in
/-- A hypothesis `∀ …, DKX _` (an induction hypothesis, a join point's), applied by reducible matching. -/
scoped elab "dkY_hyp" : tactic => do
  let g ← getMainGoal
  g.withContext do
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.isForall && ty.getForallBody.isAppOf ``DKX then
        try
          let gs ← withReducible (g.apply (.fvar d.fvarId))
          replaceMainGoal gs
          return
        catch _ => pure ()
    throwError "dkY_hyp: no hypothesis applies"

variable (T : TierI)

theorem dkA_getStore_ok {σ σ1 : RState} {st : Store} (h : (@getStore RState T.I) σ = .ok (st, σ1)) :
    st = σ.store ∧ σ1 = σ := by
  have h' : (Except.ok (T.I.store σ, σ) : Except Exit (Store × RState)) = .ok (st, σ1) := h
  cases h'
  exact ⟨T.store_eq σ, rfl⟩

theorem dkA_setStore_ok {σ σ1 : RState} {st : Store} {u : Unit}
    (h : (@setStore RState T.I st) σ = .ok (u, σ1)) : σ1 = { σ with store := st } := by
  have h' : (Except.ok ((), T.I.setStore σ st) : Except Exit (Unit × RState)) = .ok (u, σ1) := h
  cases h'
  exact T.setStore_eq σ st

theorem dkA_bind_ok {ε α β : Type} {m : StateT RState (Except ε) α} {f : α → StateT RState (Except ε) β}
    {σ σ' : RState} {b : β} (h : (m >>= f) σ = .ok (b, σ')) :
    ∃ a σ1, m σ = .ok (a, σ1) ∧ f a σ1 = .ok (b, σ') := by
  have e : (m >>= f) σ = (m σ) >>= (fun p => f p.1 p.2) := rfl
  rw [e] at h
  cases hm : m σ with
  | error x => rw [hm] at h; exact nomatch h
  | ok p => rw [hm] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem dkA_pure_ok {ε α : Type} {a v : α} {σ σ' : RState}
    (h : (Pure.pure a : StateT RState (Except ε) α) σ = .ok (v, σ')) : v = a ∧ σ' = σ := by
  have h' : (Except.ok (a, σ) : Except ε (α × RState)) = .ok (v, σ') := h
  cases h'; exact ⟨rfl, rfl⟩

theorem dkx_getStore : DKX (@getStore RState T.I) := by
  intro σ v σ' h
  rw [(dkA_getStore_ok T h).2]

/-- A store write of a walk that keeps `decl`, run at the store just read (`runStoreW`). -/
theorem dkx_storeW {α : Type} (f : Store → Option (α × Store))
    (hf : ∀ st a st', f st = some (a, st') → ExtTop st st') : DKX (@runStoreW RState T.I α f) := by
  intro σ v σ' h
  unfold runStoreW at h
  obtain ⟨st, σ1, h1, h2⟩ := dkA_bind_ok h
  obtain ⟨e1, e2⟩ := dkA_getStore_ok T h1
  subst e1; subst σ1
  try dsimp only at h2
  cases hfs : f σ.store with
  | none => rw [hfs] at h2; exact nomatch h2
  | some q =>
    rw [hfs] at h2
    obtain ⟨a, st'⟩ := q
    try dsimp only at h2
    obtain ⟨u, σ2, h3, h4⟩ := dkA_bind_ok h2
    have e2 := dkA_setStore_ok T h3
    obtain ⟨-, e3⟩ := dkA_pure_ok h4
    rw [e3, e2]
    exact hf _ _ _ hfs

theorem dkx_intern (v : Node) : DKX (@Ind.intern RState T.I v) := by
  intro σ r σ' h
  unfold Ind.intern at h
  obtain ⟨st, σ1, h1, h2⟩ := dkA_bind_ok h
  obtain ⟨e1, e2⟩ := dkA_getStore_ok T h1
  subst e1; subst σ1
  try dsimp only at h2
  cases hfs : σ.store.intern v with
  | none => rw [hfs] at h2; exact nomatch h2
  | some q =>
    rw [hfs] at h2
    obtain ⟨a, st'⟩ := q
    try dsimp only at h2
    obtain ⟨u, σ2, h3, h4⟩ := dkA_bind_ok h2
    have e2 := dkA_setStore_ok T h3
    obtain ⟨-, e3⟩ := dkA_pure_ok h4
    rw [e3, e2]
    exact intern_extTop hfs

theorem dkx_mapM {α β : Type} {f : α → AM RState β} (hf : ∀ a, DKX (f a)) : ∀ l : List α, DKX (l.mapM f) := by
  intro l
  induction l with
  | nil => exact DKX.pure _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact DKX.bind (hf a) fun b => DKX.bind ih fun bs => DKX.pure _

/-! ### The search -/

scoped syntax "dkY_known" : tactic
macro_rules | `(tactic| dkY_known) => `(tactic| fail "dkY_known: no lemma")
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_getStore)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_intern)
macro_rules | `(tactic| dkY_known) => `(tactic| (apply dkx_mapM; intro _))

scoped syntax "dkY" : tactic
macro_rules
  | `(tactic| dkY) => `(tactic| repeat' (first
      | with_reducible exact DKX.pure _
      | with_reducible exact DKX.fail _
      | with_reducible dkY_known
      | with_reducible assumption
      | dkY_hyp
      | with_reducible (refine DKX.bind ?_ (fun _ => ?_))
      | dkY_let
      | with_reducible (refine DKX.ite ?_ ?_)
      | with_reducible (refine DKX.dite (fun _ => ?_) (fun _ => ?_))
      | (dsimp -zeta only)
      | split))

/-! ### The reads and makers -/

theorem dkx_failDanglingE {α : Type} : DKX (@failDanglingE RState α) := DKX.fail _
theorem dkx_failDanglingLs {α : Type} : DKX (@failDanglingLs RState α) := DKX.fail _
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_failDanglingE)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_failDanglingLs)

theorem dkx_internE (v : NodeE) : DKX (@internE RState T.I v) := dkx_intern T _
theorem dkx_internNNode (v : NodeN) : DKX (@internNNode RState T.I v) := dkx_intern T _
theorem dkx_internS (x : String) : DKX (@Ind.internS RState T.I x) := dkx_intern T _
theorem dkx_internBVarE (i : Nat) : DKX (@internBVarE RState T.I i) := dkx_intern T _
theorem dkx_internFVarE (idx : Nat) (ty : Handle) : DKX (@internFVarE RState T.I idx ty) := dkx_intern T _
theorem dkx_internSortE (u : Handle) : DKX (@internSortE RState T.I u) := dkx_intern T _
theorem dkx_internConstE (n us : Handle) : DKX (@internConstE RState T.I n us) := dkx_intern T _
theorem dkx_internAppE (f a : Handle) : DKX (@internAppE RState T.I f a) := dkx_intern T _
theorem dkx_internLamE (ty b : Handle) : DKX (@internLamE RState T.I ty b) := dkx_intern T _
theorem dkx_internForallEE (ty b : Handle) : DKX (@internForallEE RState T.I ty b) := dkx_intern T _
theorem dkx_internLNode (v : NodeL) : DKX (@internLNode RState T.I v) := dkx_intern T _
theorem dkx_internLsNode (us : List Handle) : DKX (@internLsNode RState T.I us) := dkx_intern T _
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internE)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internBVarE)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internFVarE)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internSortE)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internConstE)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internAppE)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internLamE)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internForallEE)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internLNode)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internLsNode)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internNNode)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internS)

theorem dkx_view (h : Handle) : DKX (@Ind.view RState T.I h) := by unfold Ind.view; dkY
theorem dkx_viewBind (h : Handle) : DKX (@Ind.viewBind RState T.I h) := by unfold Ind.viewBind; dkY
theorem dkx_viewSort (h : Handle) : DKX (@Ind.viewSort RState T.I h) := by unfold Ind.viewSort; dkY
theorem dkx_viewLs (h : Handle) : DKX (@Ind.viewLs RState T.I h) := by unfold Ind.viewLs; dkY
theorem dkx_tagOf (h : Handle) : DKX (@Ind.tagOf RState T.I h) := by unfold Ind.tagOf; dkY
theorem dkx_readLevelM (h : Handle) : DKX (@Ind.readLevelM RState T.I h) := by unfold Ind.readLevelM; dkY
theorem dkx_find (fe : EnvV) (n : Handle) : DKX (@EnvV.find? RState T.I fe n) := by unfold EnvV.find?; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_view)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_viewBind)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_viewSort)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_viewLs)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_tagOf)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_readLevelM)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_find)

/-! ## `ib_large_elim_allowed`: `blockLargeElimAllowed` -/

theorem dkx_blockLargeElimAllowed (p : BlockShape) (nested : Bool) :
    DKX (@blockLargeElimAllowed RState T.I p nested) := by
  unfold blockLargeElimAllowed; dkY

/-- **`ib_large_elim_allowed`'s model declares nothing.** -/
theorem large_elim_decl {p : BlockShape} {nested : Bool} {σ σ' : RState} {v : Bool}
    (h : @blockLargeElimAllowed RState T.I p nested σ = .ok (v, σ')) : ExtTop σ.store σ'.store :=
  dkx_blockLargeElimAllowed T p nested σ v σ' h

/-! ## `ib_target_pins`: `targetRecPins` -/

theorem dkx_internName (n : ConLeche.Name) : DKX (@internName RState T.I n) := by
  induction n with
  | anonymous => unfold Ind.internName; dkY
  | str pre s ih => unfold Ind.internName; dkY
  | num pre k ih => unfold Ind.internName; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internName)

theorem dkx_pinBool : DKX (@pinBool RState T.I) := by unfold pinBool; dkY
theorem dkx_pinBoolTrue : DKX (@pinBoolTrue RState T.I) := by unfold pinBoolTrue; dkY
theorem dkx_pinBoolFalse : DKX (@pinBoolFalse RState T.I) := by unfold pinBoolFalse; dkY
theorem dkx_litGuardNamesSh : DKX (@litGuardNamesSh RState T.I) := by unfold litGuardNamesSh; dkY
theorem dkx_natOpNamesSh : DKX (@natOpNamesSh RState T.I) := by unfold natOpNamesSh; dkY
theorem dkx_natDivModNamesSh : DKX (@natDivModNamesSh RState T.I) := by unfold natDivModNamesSh; dkY
theorem dkx_byteOpNamesSh : DKX (@byteOpNamesSh RState T.I) := by unfold byteOpNamesSh; dkY
theorem dkx_ofListGateNamesSh : DKX (@ofListGateNamesSh RState T.I) := by unfold ofListGateNamesSh; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_pinBool)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_pinBoolTrue)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_pinBoolFalse)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_litGuardNamesSh)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_natOpNamesSh)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_natDivModNamesSh)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_byteOpNamesSh)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_ofListGateNamesSh)

theorem dkx_reservedRecBoolSh (n : Handle) : DKX (@reservedRecBoolSh RState T.I n) := by
  unfold reservedRecBoolSh; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_reservedRecBoolSh)

theorem dkx_reservedRecName (n : Handle) : DKX (@reservedRecName RState T.I n) := by
  unfold reservedRecName; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_reservedRecName)

theorem dkx_blockRecNamesUnreserved (l : List RecShape) : DKX (@blockRecNamesUnreserved RState T.I l) := by
  induction l with
  | nil => unfold blockRecNamesUnreserved; dkY
  | cons rc rest ih => unfold blockRecNamesUnreserved; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_blockRecNamesUnreserved)

theorem dkx_blockRecNameSetOk (ms : List MemberShape) (recs : List RecShape) :
    DKX (@blockRecNameSetOk RState T.I ms recs) := by
  unfold blockRecNameSetOk; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_blockRecNameSetOk)

theorem dkx_targetRecPins (p : BlockShape) (block : List CInfoH) : DKX (@targetRecPins RState T.I p block) := by
  unfold targetRecPins; dkY

/-- **`ib_target_pins`'s model declares nothing.** -/
theorem pins_decl {p : BlockShape} {block : List CInfoH} {σ σ' : RState} {v : Unit}
    (h : @targetRecPins RState T.I p block σ = .ok (v, σ')) : ExtTop σ.store σ'.store :=
  dkx_targetRecPins T p block σ v σ' h

theorem dkx_checkConstantVal (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (cv : CValH)
    (a b c : Bool) : DKX (@Ind.checkConstantVal RState T.I mode fe cv a b c) := by
  intro σ v σ' h
  exact hT.2 fe cv a b c σ v σ' h
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_checkConstantVal)

theorem dkx_classStreamRecs (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (l : List RecShape) :
    DKX (@classStreamRecs RState T.I mode fe l) := by
  induction l with
  | nil => unfold classStreamRecs; dkY
  | cons rc rcs ih => unfold classStreamRecs; dkY

theorem stream_recs_decl (hT : KeepsExtTop T) {mode : ConLeche.CheckMode} {fe : EnvV} {recs : List RecShape}
    {σ σ' : RState} {v : List CValH}
    (h : @classStreamRecs RState T.I mode fe recs σ = .ok (v, σ')) : ExtTop σ.store σ'.store :=
  dkx_classStreamRecs T hT mode fe recs σ v σ' h

/-! ## `ib_class_former_ty`: `classFormerTy` -/

theorem dkx_whnf (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (fuel d : Nat) (e : Handle) :
    DKX (@Ind.whnf RState T.I mode fe fuel d e) := by
  intro σ v σ' h
  have h' : (T.K fe fuelTop false).whnf d e σ = .ok (v, σ') := by
    rw [← T.whnf_eq]; exact h
  exact (hT.1 fe fuelTop false).2.2.1 d e σ v σ' h'
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_whnf)

theorem dkx_instantiate1Fast (fuel : Nat) (e v : Handle) (d : Nat) :
    DKX (@instantiate1Fast RState T.I fuel e v d) :=
  dkx_storeW T _ fun _ _ _ hr => inst1W_ext hr
theorem dkx_abstractRangeFast (fuel : Nat) (e : Handle) (d k c : Nat) :
    DKX (@abstractRangeFast RState T.I fuel e d k c) :=
  dkx_storeW T _ fun _ _ _ hr => ConLecheX86.Prove.F11.BelowKeep.Infer.absRangeW_decl hr
theorem dkx_instLPFast (fuel : Nat) (ks : List Handle) (us e : Handle) :
    DKX (@instLPFast RState T.I fuel ks us e) := by
  unfold instLPFast
  exact DKX.bind (dkx_viewLs T us) fun usL => dkx_storeW T _ fun _ _ _ hr => Levels.instLPW_ext hr
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_instantiate1Fast)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_abstractRangeFast)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_instLPFast)

theorem dkx_piResult (fuel : Nat) (h : Handle) : DKX (@piResult RState T.I fuel h) := by
  induction fuel generalizing h with
  | zero => unfold piResult; dkY
  | succ n ih => unfold piResult; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_piResult)

theorem dkx_formerResSortSh (ty : Handle) : DKX (@formerResSortSh RState T.I ty) := by
  unfold formerResSortSh; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_formerResSortSh)

theorem dkx_formerDefHeaded (cv : CValH) : DKX (@formerDefHeaded RState T.I cv) := by
  unfold formerDefHeaded; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_formerDefHeaded)

theorem dkx_whnfTelescope (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) :
    ∀ (n i : Nat) (e : Handle) (out : List Handle), DKX (@whnfTelescope RState T.I mode fe i n e out) := by
  intro n
  induction n with
  | zero => intro i e out; unfold whnfTelescope; dkY
  | succ n ih => intro i e out; unfold whnfTelescope; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_whnfTelescope)

theorem dkx_closeTelescopeGo (i : Nat) : ∀ (bs : List Handle) (k : Nat) (body : Handle),
    DKX (@closeTelescopeGo RState T.I i k bs body) := by
  intro bs
  induction bs with
  | nil => intro k body; unfold closeTelescopeGo; dkY
  | cons d bs ih => intro k body; unfold closeTelescopeGo; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_closeTelescopeGo)

theorem dkx_closeTelescope (bs : List Handle) (i : Nat) (body : Handle) :
    DKX (@closeTelescope RState T.I bs i body) := by
  unfold closeTelescope; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_closeTelescope)

theorem dkx_reducedFormer (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (cv : CValH) (n : Nat) :
    DKX (@reducedFormer RState T.I mode fe cv n) := by
  unfold reducedFormer; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_reducedFormer)

theorem dkx_familyTelescope (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (cv : CValH)
    (caps : IndCapsH) : DKX (@familyTelescope RState T.I mode fe cv caps) := by
  unfold familyTelescope; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_familyTelescope)

theorem dkx_classFormerTy (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (formers : List CValH)
    (m : TargetMajor) : DKX (@classFormerTy RState T.I mode fe formers m) := by
  unfold classFormerTy; dkY

/-- **`ib_class_former_ty`'s model declares nothing**, given the knot keeps `decl` (its `whnf`). -/
theorem former_ty_decl (hT : KeepsExtTop T) {mode : ConLeche.CheckMode} {fe : EnvV} {formers : List CValH}
    {m : TargetMajor} {σ σ' : RState} {v : Handle}
    (h : @classFormerTy RState T.I mode fe formers m σ = .ok (v, σ')) : ExtTop σ.store σ'.store :=
  dkx_classFormerTy T hT mode fe formers m σ v σ' h

end ConLecheX86.Prove.F11.BelowKeep.DKA
