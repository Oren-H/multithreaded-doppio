module

public import ConLecheX86.M4a.Top
public import ConLecheX86.M4a.Env
public import ConLecheX86.M4a.HeadEnv
public import ConLeche.Kernel.CheckerBase
public import ConLeche.Verify.Shift
public import ConLeche.Kernel.CheckDecl
public import ConLeche.Verify.EnvExt.Reads
public import ConLecheX86.M2.ResOK
public import ConLecheX86.M3k.Iface

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

def leqDecode {CS : Type} (store : CS → Store) (u v : Handle) : WM CS (Option Bool) := fun s =>
  match (store s).decodeL u, (store s).decodeL v with
  | some a, some b => .ok (some (Level.leq a b), s)
  | _, _ => .error .exhausted

theorem leqDecode_ok {CS : Type} {store : CS → Store} {u v : Handle} {s s' : CS} {lu lv : Level}
    {r : Option Bool} (hu : (store s).decodeL u = some lu) (hv : (store s).decodeL v = some lv)
    (h : leqDecode store u v s = .ok (r, s')) : s' = s ∧ r = some (Level.leq lu lv) := by
  simp only [leqDecode, hu, hv, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.2.symm, h.1.symm⟩

/-- The node of the handle is a lambda. -/
def isLamH (st : Store) (h : Handle) : Bool :=
  match st.viewE? h with
  | some (.lam _ _) => true
  | _ => false

/-- **The core, as the declaration level sees it.** -/
structure CoreI where
  /-- The core's state: M1's store and the memo tables. -/
  CS : Type
  store : CS → Store
  /-- The state with its store replaced (an install writes the name word; an arm interns a term). -/
  withStore : CS → Store → CS
  /-- `inferType` at the view, depth, term (con-leche's `opI`: full inference, eager `false`). -/
  infer : EnvV → Nat → Handle → WM CS Handle
  /-- `inferType` at the view, depth, term, with a wanted type: a handle and a flag. Flag `false`: the handle is the term's
  type. Flag `true`: the handle is the wanted type, and the term's type is definitionally equal to it. Default: `infer`,
  flag `false`. -/
  inferW : EnvV → Nat → Handle → Handle → WM CS (Handle × Bool) := fun V d h _ s =>
    match infer V d h s with
    | .ok (r, s') => .ok ((r, false), s')
    | .error e => .error e
  /-- `ensureSort`: the LEVEL handle of the sort the term's whnf is (con-leche's `opS`). -/
  ensureSort : EnvV → Nat → Handle → WM CS Handle
  /-- `isDefEq` (con-leche's `opB`). -/
  defeq : EnvV → Nat → Handle → Handle → WM CS Bool
  /-- `whnf` (con-leche's `opW`). -/
  whnf : EnvV → Nat → Handle → WM CS Handle
  /-- `Level.isEquiv` on two level handles (`isEquivLH`: handle compare, memo, search); every answer is `some _`. -/
  isEquivL : Handle → Handle → WM CS (Option Bool)
  /-- `Level.leq` on two level handles; every
  answer is `some _`. Default: `leqDecode` (decode, `Level.leq`, the state unchanged). -/
  leqL : Handle → Handle → WM CS (Option Bool) := leqDecode store
  /-- The state after an overlay change: the machine's `S_OVL_GEN + 1`, the T15 generation's
  bump at every overlay push and at every pop that pops. No default: each core says what its state does, so that
  no state silently keeps a stale generation. -/
  bumpGen : CS → CS

namespace CoreI

variable (C : CoreI)

/-- Run a store function that may give up (M1's `intern`: `none` = full) inside the core's state. -/
def liftStore {α : Type} (f : Store → Option (α × Store)) : WM C.CS α := fun s =>
  match f (C.store s) with
  | some (a, st') => .ok (a, C.withStore s st')
  | none => .error .exhausted

/-- **The type of a declaration's value, its declared type known**: a lambda goes through `inferW`, every other term through
`infer` (flag `false`). -/
def inferVal (V : EnvV) (d : Nat) (h p : Handle) : WM C.CS (Handle × Bool) := fun s =>
  if isLamH (C.store s) h then C.inferW V d h p s
  else
    match C.infer V d h s with
    | .ok (r, s') => .ok ((r, false), s')
    | .error e => .error e

end CoreI

/-- The store `st'` differs from `st` at most in the meta words an install writes: the name words
(`decl`) and the two literal bits. Every decode is the same. -/
def Store.MetaOnly (st st' : Store) : Prop :=
  st' = { st with decl := st'.decl, natRes := st'.natRes, strRes := st'.strRes }

structure CoreSpec (C : CoreI) (KOK : Env → Env → EnvV → C.CS → Prop) : Prop where
  infer : ∀ {P env : Env} {s s' : C.CS} {V : EnvV} {d : Nat} {h r : Handle} {e : Expr},
    EnvWF env → KOK P env V s → (C.store s).decodeE h = some e → Expr.WScoped d e →
    C.infer V d h s = .ok (r, s') →
      KOK P env V s' ∧ (C.store s).Ext (C.store s') ∧
      ∃ v, (C.store s').decodeE r = some v ∧ Expr.WScoped d v ∧
        (pureOps .verified).inferType env d e = .ok v
  /-- the inference with a wanted type: the pure type `T` of the term exists; flag `false`: the answer is `T`; flag `true`: the
  answer is the wanted type and `T` is definitionally equal to it. -/
  inferW : ∀ {P env : Env} {s s' : C.CS} {V : EnvV} {d : Nat} {h p r : Handle} {b : Bool} {e ep : Expr},
    EnvWF env → KOK P env V s → (C.store s).decodeE h = some e → (C.store s).decodeE p = some ep →
    Expr.WScoped d e → Expr.WScoped d ep → C.inferW V d h p s = .ok ((r, b), s') →
      KOK P env V s' ∧ (C.store s).Ext (C.store s') ∧
      ∃ T, Expr.WScoped d T ∧ (pureOps .verified).inferType env d e = .ok T ∧
        (b = false → (C.store s').decodeE r = some T) ∧
        (b = true → r = p ∧ (pureOps .verified).isDefEq env d T ep = .ok true)
  ensureSort : ∀ {P env : Env} {s s' : C.CS} {V : EnvV} {d : Nat} {h r : Handle} {e : Expr},
    EnvWF env → KOK P env V s → (C.store s).decodeE h = some e → Expr.WScoped d e →
    C.ensureSort V d h s = .ok (r, s') →
      KOK P env V s' ∧ (C.store s).Ext (C.store s') ∧
      ∃ u, (C.store s').decodeL r = some u ∧ (pureOps .verified).ensureSort env d e = .ok u
  defeq : ∀ {P env : Env} {s s' : C.CS} {V : EnvV} {d : Nat} {a b : Handle} {ea eb : Expr}
      {x : Bool},
    EnvWF env → KOK P env V s → (C.store s).decodeE a = some ea → (C.store s).decodeE b = some eb →
    Expr.WScoped d ea → Expr.WScoped d eb →
    C.defeq V d a b s = .ok (x, s') →
      KOK P env V s' ∧ (C.store s).Ext (C.store s') ∧
        (pureOps .verified).isDefEq env d ea eb = .ok x
  whnf : ∀ {P env : Env} {s s' : C.CS} {V : EnvV} {d : Nat} {h r : Handle} {e : Expr},
    EnvWF env → KOK P env V s → (C.store s).decodeE h = some e → Expr.WScoped d e →
    C.whnf V d h s = .ok (r, s') →
      KOK P env V s' ∧ (C.store s).Ext (C.store s') ∧
      ∃ v, (C.store s').decodeE r = some v ∧ Expr.WScoped d v ∧
        (pureOps .verified).whnf env d e = .ok v
  isEquivL : ∀ {P env : Env} {s s' : C.CS} {V : EnvV} {u v : Handle} {lu lv : Level}
      {r : Option Bool},
    KOK P env V s → (C.store s).decodeL u = some lu → (C.store s).decodeL v = some lv →
    C.isEquivL u v s = .ok (r, s') →
      KOK P env V s' ∧ (C.store s).Ext (C.store s') ∧ r = some (Level.isEquiv lu lv)
  /-- `Level.leq` on two level handles, in `isEquivL`'s form. -/
  leqL : ∀ {P env : Env} {s s' : C.CS} {V : EnvV} {u v : Handle} {lu lv : Level}
      {r : Option Bool},
    KOK P env V s → (C.store s).decodeL u = some lu → (C.store s).decodeL v = some lv →
    C.leqL u v s = .ok (r, s') →
      KOK P env V s' ∧ (C.store s).Ext (C.store s') ∧ r = some (Level.leq lu lv)
  phase : ∀ {P env env' : Env} {V V' : EnvV} {s : C.CS}, KOK P env V s → Link.Kept.EnvExtT P env → Link.Kept.EnvExtT P env' →
    V'.base = V.base → EnvOKV (C.store s) V' env' → PhaseEnv env' → KOK P env' V' (C.bumpGen s)
  /-- the store accessor reads what `withStore` wrote -/
  store_with : ∀ (s : C.CS) (st : Store), C.store (C.withStore s st) = st
  store_bump : ∀ (s : C.CS), C.store (C.bumpGen s) = C.store s
  bump : ∀ {P env V s}, KOK P env V s → KOK P env V (C.bumpGen s)
  /-- a second `withStore` replaces the first -/
  with_with : ∀ (s : C.CS) (a b : Store), C.withStore (C.withStore s a) b = C.withStore s b
  /-- `KOK`'s fields the declaration level reads -/
  wf : ∀ {P env V s}, KOK P env V s → (C.store s).WF
  /-- no variable of the core is open between two questions -/
  ctx : ∀ {P env V s}, KOK P env V s → (C.store s).ctx = []
  base : ∀ {P env V s}, KOK P env V s → EnvOK (C.store s) V.base P
  view : ∀ {P env V s}, KOK P env V s → EnvOKV (C.store s) V env
  res : ∀ {P env V s}, KOK P env V s → (C.store s).ResOK P
  /-- what the core asks of the environment it computes at (`PhaseEnv`) -/
  recs : ∀ {P env V s}, KOK P env V s → PhaseEnv env
  /-- an intern between core calls keeps `KOK` -/
  grow : ∀ {P env V s} {st' : Store}, KOK P env V s → Link.Kept.Grows (C.store s) st' → st'.WF →
    KOK P env V (C.withStore s st')
  install : ∀ {P P' : Env} {V V' : EnvV} {s : C.CS} {st' : Store},
    KOK P P V s → V.ovl = [] → Link.Kept.EnvExtT P P' → (C.store s).MetaOnly st' →
    st'.ResOK P → EnvOK st' V'.base P' → EnvOKV st' V' P' → HeadEnv P' → Link.Kept.StoredFactsT P' → KOK P' P' V' (C.withStore s st')

/-- A run of `inferVal`: `inferW` at a lambda, or `infer` with the flag `false`. -/
theorem CoreI.inferVal_run {C : CoreI} {V : EnvV} {d : Nat} {h p : Handle} {q : Handle × Bool} {s s' : C.CS}
    (hr : C.inferVal V d h p s = .ok (q, s')) :
    (isLamH (C.store s) h = true ∧ C.inferW V d h p s = .ok (q, s')) ∨
      (isLamH (C.store s) h = false ∧ C.infer V d h s = .ok (q.1, s') ∧ q.2 = false) := by
  unfold CoreI.inferVal at hr
  cases hl : isLamH (C.store s) h with
  | true => rw [hl] at hr; exact Or.inl ⟨rfl, hr⟩
  | false =>
    rw [hl] at hr
    refine Or.inr ⟨rfl, ?_⟩
    cases hi : C.infer V d h s with
    | error e => rw [hi] at hr; cases hr
    | ok r => rw [hi] at hr; cases hr; exact ⟨rfl, rfl⟩

/-- **The law of `inferVal`**, from the laws of `infer` and `inferW`. -/
theorem CoreSpec.inferVal {C : CoreI} {KOK : Env → Env → EnvV → C.CS → Prop} (hC : CoreSpec C KOK)
    {P env : Env} {s s' : C.CS} {V : EnvV} {d : Nat} {h p r : Handle} {b : Bool} {e ep : Expr} (hE : EnvWF env)
    (hk : KOK P env V s) (hd : (C.store s).decodeE h = some e) (hdp : (C.store s).decodeE p = some ep)
    (hw : Expr.WScoped d e) (hwp : Expr.WScoped d ep) (hr : C.inferVal V d h p s = .ok ((r, b), s')) :
    KOK P env V s' ∧ (C.store s).Ext (C.store s') ∧
      ∃ T, Expr.WScoped d T ∧ (pureOps .verified).inferType env d e = .ok T ∧
        (b = false → (C.store s').decodeE r = some T) ∧
        (b = true → r = p ∧ (pureOps .verified).isDefEq env d T ep = .ok true) := by
  unfold CoreI.inferVal at hr
  by_cases hl : isLamH (C.store s) h = true
  · rw [if_pos hl] at hr
    exact hC.inferW hE hk hd hdp hw hwp hr
  · rw [if_neg hl] at hr
    cases hi : C.infer V d h s with
    | error e => rw [hi] at hr; cases hr
    | ok q =>
      obtain ⟨r1, s1⟩ := q
      rw [hi] at hr
      cases hr
      obtain ⟨hk', hx, v, hv, hvs, hp⟩ := hC.infer hE hk hd hw hi
      exact ⟨hk', hx, v, hvs, hp, fun _ => hv, fun h => Bool.noConfusion h⟩

end ConLecheX86.Model
