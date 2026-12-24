-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M3k.Model
public import ConLecheX86.M3k.MaskTrace
public import ConLecheX86.M3k.ContextRen
public import ConLecheX86.M4a.HeadEnv
public import ConLecheX86.Hand.Link.UnitPair
public import ConLecheX86.M3k.AskSlot
public import ConLecheX86.M3k.RkSlot
public import ConLecheX86.M3k.HeadForm
public import ConLeche.Kernel.TypeChecker
public import ConLeche.Verify.Shift
public import Std.WP

public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model Std.WP
open scoped Lean.Order

/-! ## The pure entry point of a slot -/

/-! ## The memo clauses -/

@[expose] def UEntryOK (P : Env) (op : Nat → Expr → CheckM Expr) (st : Store)
    (k v : Handle) : Prop :=
  ∃ a b, st.decodeE k = some a ∧ st.decodeE v = some b ∧ ResT P a ∧
    ∀ d, Expr.wscopedB d a = true → op d a = .ok b

@[expose] def UTableOK (P : Env) (op : Nat → Expr → CheckM Expr) (st : Store)
    (t : MemoV Handle Handle) : Prop :=
  ∀ k v, t.get? k = some v → ∀ G, UEntryOK P op (st.withCtx G) k v

/-- **What an entry `r` under the pair `(a, b)` says of the two terms**: of two different nodes, the comparison's answer; under one node twice, what the unit-like test
answers for that type (no comparison asks or writes such a pair). -/
@[expose] def PairSays (op : Nat → Expr → Expr → CheckM Bool) (un : Expr → Bool → Prop) (a b : Handle) (ea eb : Expr) (r : Bool) : Prop :=
  (a ≠ b → ∀ d, Expr.wscopedB d ea = true → Expr.wscopedB d eb = true → op d ea eb = .ok r) ∧ (a = b → un ea r)

@[expose] def BEntryOK (P : Env) (op : Nat → Expr → Expr → CheckM Bool) (un : Expr → Bool → Prop) (st : Store) (a b : Handle) (r : Bool) : Prop :=
  ∃ ea eb, st.decodeE a = some ea ∧ st.decodeE b = some eb ∧ ResT P ea ∧ ResT P eb ∧ PairSays op un a b ea eb r

/-- Every entry of the defeq memo is backed, whatever variables are open. -/
@[expose] def BTableOK (P : Env) (op : Nat → Expr → Expr → CheckM Bool) (un : Expr → Bool → Prop) (st : Store)
    (t : MemoV (Handle × Handle) Bool) : Prop :=
  ∀ a b r, t.get? (a, b) = some r → ∀ G, BEntryOK P op un (st.withCtx G) a b r

/-- **An accepted type is backed**, at one context: the key's type `v` and the wanted type `W` are answered equal, at every depth where they are well scoped. All three terms
resolve in `P`; `v` need not stand in the store. -/
@[expose] def WantEntryOK (P env : Env) (eager : Bool) (st : Store) (k W : Handle) : Prop :=
  ∃ a w v, st.decodeE k = some a ∧ st.decodeE W = some w ∧ ResT P a ∧ ResT P w ∧ ResT P v ∧
    (∀ d, Expr.wscopedB d a = true → inferTypeCore .verified eager env d a = .ok v) ∧
    ∀ d, Expr.wscopedB d v = true → Expr.wscopedB d w = true → isDefEqCore .verified eager env d v w = .ok true

/-- **A kept head form is backed**, at one context: the key is an application without a variable, the kept term has none either, and the stored range 0, and it is a head form of the key in every
environment over the prefix. -/
@[expose] def HeadEntryOK (P : Env) (eager : Bool) (st : Store) (k W : Handle) : Prop :=
  ∃ f x w, st.decodeE k = some (.app f x) ∧ st.decodeE W = some w ∧ ResT P (.app f x) ∧
    ((Expr.app f x).hasFvar = false ∧ (Expr.app f x).looseBVarsBounded 0 = true) ∧ (w.hasFvar = false ∧ w.looseBVarsBounded 0 = true ∧ Head.NoSat w) ∧
      Head.HeadKept P eager (.app f x) w

/-- **What stands beside a key**, by the key's kind: at a lambda the type it was accepted at, at an application its head form. -/
@[expose] def BesideOK (P env : Env) (eager : Bool) (st : Store) (k W : Handle) : Prop :=
  ((∃ t b, st.decodeE k = some (.lam t b)) ∧ WantEntryOK P env eager st k W) ∨ HeadEntryOK P eager st k W

/-- One tower's memo set is backed at its flag (con-leche `ModeMemosOK`). -/
structure MemoSetOK (P : Env) (eager : Bool) (env : Env) (st : Store) (ms : MemoSet) : Prop where
  slot : ∀ sl, UTableOK P (sl.op eager env) st (ms.get sl)
  defeq : BTableOK P (isDefEqCore .verified eager env) (UnitAns (ResT P) env eager st) st ms.defeq
  /-- a term with a kept head normal form of the plain tower is answered within con-leche's budget by count (`Counted`): another term may be answered through it -/
  rounds : eager = false → ∀ k v, (ms.get .whnf).get? k = some v → ∀ G E, (st.withCtx G).decodeE k = some E → Counted (ResT P) env false st E
  /-- a type that a lambda was accepted at as an argument, or an application's head form, whatever variables are open -/
  want : ∀ k W, ms.want.get? k = some W → ∀ G, BesideOK P env eager (st.withCtx G) k W
  /-- every way of the pairs' table by itself: one that another way stands before may go to the second home -/
  ways : ∀ i a b r, ms.ways.get? (i, (a, b)) = some r → ∀ G, BEntryOK P (isDefEqCore .verified eager env) (UnitAns (ResT P) env eager st) (st.withCtx G) a b r
  /-- the lasting pairs in the second home of the pairs' table -/
  defeq2 : BTableOK P (isDefEqCore .verified eager env) (UnitAns (ResT P) env eager st) st ms.defeq2

/-- A kept answer with the variables that are open now. -/
theorem MemoSetOK.slotAt {P : Env} {eager : Bool} {env : Env} {st : Store} {ms : MemoSet} (h : MemoSetOK P eager env st ms) (sl : Slot) (k v : Handle)
    (hl : (ms.get sl).get? k = some v) : UEntryOK P (sl.op eager env) st k v := h.slot sl k v hl st.ctx

/-- A kept comparison with the variables that are open now. -/
theorem MemoSetOK.defeqAt {P : Env} {eager : Bool} {env : Env} {st : Store} {ms : MemoSet} (h : MemoSetOK P eager env st ms) (a b : Handle) (r : Bool)
    (hl : ms.defeq.get? (a, b) = some r) : BEntryOK P (isDefEqCore .verified eager env) (UnitAns (ResT P) env eager st) st a b r := h.defeq a b r hl st.ctx

/-- **The names given**: an entry is empty or the node of a variable whose number counts the earlier entries of its type. So the entries below any depth are
different nodes, and so is the next one. -/
structure OpenedOK (st : Store) (l : List Handle) : Prop where
  len : l.length ≤ 65536
  entry : ∀ p v, l[p]? = some v → v ≠ 0 → ∃ T, st.viewE? v = some (.fvar (nameBase + nameCount st l p T) T)

/-- **What is open** is among the names given; from the depth 65,536 on no name is given: such a place is empty, and a variable there has its depth as number. -/
structure CtxOK (st : Store) (l : List Handle) : Prop where
  entry : ∀ p v, st.ctx[p]? = some v → v ≠ 0 → p < 65536 ∧ l[p]? = some v
  len : st.ctx.length ≤ 2 ^ 29

/-- **THE KNOT'S INVARIANT** (con-leche `CSOK` through M1's decode; flag-free). -/
structure KOK (P env : Env) (fe : EnvV) (s : RState) : Prop where
  wf : s.store.WF
  /-- the table denotes the prefix environment `P` (the R bits' and name words' environment) -/
  base : EnvOK s.store fe.base P
  /-- the view (table + overlay) denotes the environment `env` the knot computes at -/
  view : EnvOKV s.store fe env
  res : s.store.ResOK P
  plain : MemoSetOK P false env s.store s.plain
  eagerM : MemoSetOK P true env s.store s.eagerM
  /-- the value 1 is the mark 'asked once, nothing kept' -/
  constTy : ∀ k i, s.constTy.get? k = some i → i = 1 ∨ ∃ n us ci,
    s.store.decodeE k = some (.const n us) ∧ ResT P (.const n us) ∧ env.find? n = some ci ∧
    s.store.decodeE i = some (ci.toConstantVal.type.instantiateLevelParams
      ci.toConstantVal.levelParams us)
  constVal : ∀ k i, s.constVal.get? k = some i → ∃ n us cv v hint,
    s.store.decodeE k = some (.const n us) ∧ ResT P (.const n us) ∧
    env.find? n = some (.defnInfo cv v hint) ∧
    s.store.decodeE i = some (v.instantiateLevelParams cv.levelParams us) ∧
    us.length = cv.levelParams.length
  ruleBody : ∀ c j ls i, s.ruleBody.get? (c, j, ls) = some i →
    ∃ nc nj us cv mI rP isK rules rl,
    s.store.decodeN c = some nc ∧ s.store.decodeN j = some nj ∧ s.store.decodeLs ls = some us ∧
    (P.find? nc).isSome ∧ env.find? nc = some (.recInfo cv mI rP isK rules) ∧
    rules.find? (fun r' => r'.ctor == nj) = some rl ∧
    s.store.decodeE i = some ((rl.rhs.lamBody (rP + rl.nfields)).instantiateLevelParams
      cv.levelParams us)
  lsimp : ∀ u v, s.lsimp.get? u = some v → ∃ lu,
    s.store.decodeL u = some lu ∧ s.store.decodeL v = some (Level.simplify lu)
  lnz : ∀ u b, s.lnz.get? u = some b → ∃ lu, s.store.decodeL u = some lu ∧ b = Level.isNonZero lu
  eqv : ∀ u v b, s.eqv.get? (u, v) = some b → ∃ lu lv,
    s.store.decodeL u = some lu ∧ s.store.decodeL v = some lv ∧ Level.isEquiv lu lv = b
  inst : ∀ k vs d r, s.inst.get? (k, vs, d) = some r → ∀ G, ∃ e es,
    (s.store.withCtx G).decodeE k = some e ∧ (s.store.withCtx G).decodeList vs = some es ∧
    (s.store.withCtx G).decodeE r = some (Expr.instantiateList e es d)
  /-- the names given: each is a variable's node, its number counts the earlier ones of its type -/
  opened : OpenedOK s.store s.opened
  /-- what is open now stands among them -/
  names : CtxOK s.store s.opened
  /-- an opening asks that nothing above its depth is open -/
  strict : s.strict = true
  /-- what con-leche's own checks say of the prefix's names and projection tables -/
  tabP : HeadEnv P
  /-- what is kept of it at the environment the knot computes at -/
  tabC : ViewEnv P env
  /-- the kept field's masks: every word is right for the prefix's environment, whatever variables are open -/
  maskOK : ∀ x ∈ s.hm.mask, ∀ G, MaskWordOK P (s.store.withCtx G) x
  /-- the states of a head reduction met before: every record is right for the prefix's environment -/
  askOK : ∀ i a, s.hm.ask.get? i = some a → AskSlotOK P s.store a
  /-- the kept answers about recursors: every one is right for the prefix's environment -/
  rkOK : ∀ i a, s.hm.rk.get? i = some a → RkSlotOK P s.store a
  /-- the computing environment extends the prefix: what resolves in the prefix is reduced in it to what resolves there -/
  ext : Kept.EnvExtT P env

/-- **A kept value stands at a constant with its definition's number of levels**: the value is kept only after the
test of that number. -/
theorem KOK.constVal_len {P env : Env} {fe : EnvV} {s : RState} (h : KOK P env fe s) {k i : Handle} {n : Name}
    {us : List Level} {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint} (hk : s.constVal.get? k = some i)
    (hd : s.store.decodeE k = some (.const n us)) (hf : env.find? n = some (.defnInfo cv v hint)) :
    us.length = cv.levelParams.length := by
  obtain ⟨n', us', cv', v', hint', hd', -, hf', -, hl⟩ := h.constVal k i hk
  rw [hd] at hd'
  simp only [Option.some.injEq, Expr.const.injEq] at hd'
  obtain ⟨rfl, rfl⟩ := hd'
  rw [hf] at hf'
  simp only [Option.some.injEq, ConstantInfo.defnInfo.injEq] at hf'
  obtain ⟨rfl, -, -⟩ := hf'
  exact hl

@[expose] def UEntryOKV (env : Env) (op : Nat → Expr → CheckM Expr) (st : Store)
    (k v : Handle) : Prop :=
  ∃ a b, st.decodeE k = some a ∧ st.decodeE v = some b ∧
    ∀ d, Expr.wscopedB d a = true → op d a = .ok b

@[inline] def sidSlot : Nat → Option (Slot × Bool)
  | 0 => some (.whnf, false)
  | 1 => some (.inferIO, false)
  | 2 => some (.whnfCore, true)
  | 3 => some (.whnf, true)
  | 4 => some (.infer, true)
  | 5 => some (.inferIO, true)
  | 6 => some (.infer, false)
  | 7 => some (.whnfCore, false)
  | _ => none

/-- `sidSlot` inverts `Slot.sid` on the kept slots. -/
theorem sidSlot_sid {sl : Slot} {eager : Bool} (hk : sl.kept eager = true) :
    sidSlot (sl.sid eager) = some (sl, eager) := by
  cases sl <;> cases eager <;> first | rfl | exact absurd hk (by decide)

/-- **One T15 way is backed**, if it is stamped with the current generation `g`. A way of an older
generation claims nothing: that is how an overlay step empties the table without writing to it.

No keptness is asked of the slot. `Slot.kept` is about which memo the MACHINE keeps, and R1 changes
it (infer and inferIO become kept in both towers) on another row; a clause `Slot.kept eager sl` here
would make this invariant unsatisfiable for a way at sid 4 or 5 -- the two new eager X slots -- until
that row lands, which blocks a true result rather than preventing a false one. What backs a way is
the answer, not the table it would also be allowed to sit in. -/
@[expose] def LWayOK (env : Env) (st : Store) (g : Nat) : Option LWay → Prop
  | none => True
  | some l => l.gen = g →
      ∃ sl eager, sidSlot l.sid = some (sl, eager) ∧
        ∀ G, UEntryOKV env (sl.op eager env) (st.withCtx G) l.key l.v

/-- **A pair is backed at the CURRENT environment**: `BTableOK`'s clause without its two `ResT` conjuncts. -/
@[expose] def BEntryOKV (op : Nat → Expr → Expr → CheckM Bool) (un : Expr → Bool → Prop) (st : Store) (a b : Handle)
    (r : Bool) : Prop :=
  ∃ ea eb, st.decodeE a = some ea ∧ st.decodeE b = some eb ∧ PairSays op un a b ea eb r

/-- **One way of the pair table is right for the phase** at the generation `g` (`bd`: the view is a boundary view):
it is not newer than `g`; it is a lasting one or one of the number it was put at; at a boundary it is not current; and if it is current, it is backed at `env`. It is used at
`g = pnum + 1`, so a lasting entry (`gen = 0`) is never current: what backs it is `KOK`. -/
@[expose] def PWayOK (env : Env) (st : Store) (g : Nat) (bd : Prop) : Option Way → Prop
  | none => True
  | some l => l.gen ≤ g ∧ (l.gen = 0 ∨ l.gen = l.num + 1) ∧ (bd → l.gen ≠ g) ∧
      (l.gen = g → ∀ G, BEntryOKV (isDefEqCore .verified l.eager env) (UnitAns (fun _ => True) env l.eager st) (st.withCtx G) l.key.1 l.key.2 l.r)

/-- **THE BLOCK PHASE'S INVARIANT**, beside `KOK`: every T15 way
whose generation is the state's current one is backed exactly as `UEntryOK` backs a kept memo
entry, at the environment the MODEL steps with (`env`, the overlay included), not at the prefix.

Carried by the memo operations (`probeU` / `putUM` / `memoU` take it with `KOK`) and by every
overlay step: `ovl_push` and `ovl_pop_to` bump the generation, after which no stored way is at the
current one and the invariant holds vacuously, so they re-establish it for free. -/
structure LOK (P env : Env) (fe : EnvV) (s : RState) : Prop where
  /-- the environment the ways are backed against is the view's, the one `KOK` ties to `env` -/
  view : EnvOKV s.store fe env
  /-- way 0 of every set -/
  way0 : ∀ i w, s.loc.get? i = some w → LWayOK env s.store s.lgen w.1
  /-- way 1 of every set -/
  way1 : ∀ i w, s.loc.get? i = some w → LWayOK env s.store s.lgen w.2
  /-- **no stored way is newer than the current generation**: a put stamps its way
  with `s.lgen` and only a bump raises it. Without this field a way stamped above the current generation
  would claim nothing now and become current after a bump, so the bump law (`ISpec.bump`, `CoreSpec.bump`)
  could not be written at `KOKL`; with it, `LOK.bump` is `LOK.of_stale`. -/
  stamps : ∀ i w, s.loc.get? i = some w →
    (∀ l, w.1 = some l → l.gen ≤ s.lgen) ∧ (∀ l, w.2 = some l → l.gen ≤ s.lgen)
  /-- **at a boundary view no stored way is current**: a T15 put happens only under
  an overlay (`putU`'s guard `!fe.ovl.isEmpty`; the machine's `cmpq $0, 536(%r14)`), and the only way back to an
  empty overlay is a popping `ovl_pop_to`, which bumps. This is what lets `install`, which takes no bump, carry
  `LOK` to the new prefix (`LOK.of_boundary`). -/
  boundary : fe.ovl = [] → ∀ i w, s.loc.get? i = some w →
    (∀ l, w.1 = some l → l.gen ≠ s.lgen) ∧ (∀ l, w.2 = some l → l.gen ≠ s.lgen)
  /-- the ways of the pair table -/
  pairs : ∀ i w, s.pair.get? i = some w →
    PWayOK env s.store (s.pnum + 1) (fe.ovl = []) w.1 ∧ PWayOK env s.store (s.pnum + 1) (fe.ovl = []) w.2
  /-- the second home was not written at a number that is still to come -/
  at2 : s.pair2At ≤ s.pnum
  /-- the phase entries of the second home, at the present number: none at a boundary, and each is backed at `env` -/
  pairs2 : s.pair2At = s.pnum → ∀ (a b : Handle) (eager : Bool) (r : Bool), s.pair2[(((a, b), pairTag eager true) : PairKey)]? = some r →
    fe.ovl ≠ [] ∧ ∀ G, BEntryOKV (isDefEqCore .verified eager env) (UnitAns (fun _ => True) env eager s.store) (s.store.withCtx G) a b r

/-- **`LOK` holds whenever every stored way is older than the current generation**: the entry state, where
T15 is empty, and every state an overlay bump leaves -- the design's "vacuous after the bump", which
is what lets `ovl_push` and `ovl_pop_to` re-establish the invariant for free. "Older" (`<`), not only
"not current", since `stamps` and `boundary` ask it too. -/
theorem LOK.of_stale {P env : Env} {fe : EnvV} {s : RState}
    (hv : EnvOKV s.store fe env)
    (hs : ∀ i w, s.loc.get? i = some w →
      (∀ l, w.1 = some l → l.gen < s.lgen) ∧ (∀ l, w.2 = some l → l.gen < s.lgen))
    (hp : ∀ i w, s.pair.get? i = some w →
      (∀ l, w.1 = some l → l.gen < s.pnum + 1 ∧ (l.gen = 0 ∨ l.gen = l.num + 1)) ∧ (∀ l, w.2 = some l → l.gen < s.pnum + 1 ∧ (l.gen = 0 ∨ l.gen = l.num + 1)))
    (h2 : s.pair2At ≤ s.pnum) (h3 : s.pair2At = s.pnum → ∀ (a b : Handle) (eager : Bool), s.pair2[(((a, b), pairTag eager true) : PairKey)]? = none) :
    LOK P env fe s := by
  have hway : ∀ o : Option Way, (∀ l, o = some l → l.gen < s.pnum + 1 ∧ (l.gen = 0 ∨ l.gen = l.num + 1)) →
      PWayOK env s.store (s.pnum + 1) (fe.ovl = []) o := by
    intro o ho
    cases o with
    | none => exact trivial
    | some l =>
      obtain ⟨hl, hn⟩ := ho l rfl
      exact ⟨Nat.le_of_lt hl, hn, fun _ => Nat.ne_of_lt hl, fun hg => absurd hg (Nat.ne_of_lt hl)⟩
  refine ⟨hv, ?_, ?_, ?_, ?_, fun i w hget => ⟨hway _ (hp i w hget).1, hway _ (hp i w hget).2⟩, h2, fun he a b eager r hr => by rw [h3 he] at hr; cases hr⟩
  · intro i w hget
    obtain ⟨u0, u1⟩ := w
    cases u0 with
    | none => exact trivial
    | some l => exact fun hg => absurd hg (Nat.ne_of_lt ((hs i _ hget).1 l rfl))
  · intro i w hget
    obtain ⟨u0, u1⟩ := w
    cases u1 with
    | none => exact trivial
    | some l => exact fun hg => absurd hg (Nat.ne_of_lt ((hs i _ hget).2 l rfl))
  · intro i w hget
    exact ⟨fun l hl => Nat.le_of_lt ((hs i w hget).1 l hl),
      fun l hl => Nat.le_of_lt ((hs i w hget).2 l hl)⟩
  · intro _ i w hget
    exact ⟨fun l hl => Nat.ne_of_lt ((hs i w hget).1 l hl),
      fun l hl => Nat.ne_of_lt ((hs i w hget).2 l hl)⟩

theorem PWayOK.le {env : Env} {st : Store} {g : Nat} {bd : Prop} {l : Way} (h : PWayOK env st g bd (some l)) :
    l.gen ≤ g := h.1

/-- At a boundary view every way of the pair table is older than the current generation. -/
theorem LOK.pairs_stale {P env : Env} {fe : EnvV} {s : RState} (h : LOK P env fe s) (hov : fe.ovl = []) :
    ∀ i w, s.pair.get? i = some w →
      (∀ l, w.1 = some l → l.gen < s.pnum + 1 ∧ (l.gen = 0 ∨ l.gen = l.num + 1)) ∧ (∀ l, w.2 = some l → l.gen < s.pnum + 1 ∧ (l.gen = 0 ∨ l.gen = l.num + 1)) := by
  intro i w hget
  obtain ⟨h0, h1⟩ := h.pairs i w hget
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · rw [hl] at h0; exact ⟨Nat.lt_of_le_of_ne h0.1 (h0.2.2.1 hov), h0.2.1⟩
  · rw [hl] at h1; exact ⟨Nat.lt_of_le_of_ne h1.1 (h1.2.2.1 hov), h1.2.1⟩

/-- At a boundary view no phase entry stands in the second home. -/
theorem LOK.pairs2_none {P env : Env} {fe : EnvV} {s : RState} (h : LOK P env fe s) (hov : fe.ovl = []) :
    s.pair2At = s.pnum → ∀ (a b : Handle) (eager : Bool), s.pair2[(((a, b), pairTag eager true) : PairKey)]? = none := by
  intro he a b eager
  cases hr : s.pair2[(((a, b), pairTag eager true) : PairKey)]? with
  | none => rfl
  | some r => exact absurd hov (h.pairs2 he a b eager r hr).1

/-- The generation's step is a step of the pairs' number. -/
theorem pnum_bump (s : RState) : ({ s with lgen := s.lgen + 1 } : RState).pnum = s.pnum + 1 := Nat.add_right_comm _ _ _

/-- **The bump re-establishes `LOK` at any view**: by `stamps` every stored way is
at most the old generation, so older than the bumped one, and `LOK.of_stale` applies -- at the same view
(`ISpec.bump`, `CoreSpec.bump`) or at the view a phase moves to (`CoreSpec.phase`, bump folded in). -/
theorem LOK.bump {P env P' env' : Env} {fe fe' : EnvV} {s : RState} (h : LOK P env fe s)
    (hv : EnvOKV s.store fe' env') : LOK P' env' fe' { s with lgen := s.lgen + 1 } :=
  LOK.of_stale hv (fun i w hget =>
    ⟨fun l hl => Nat.lt_succ_of_le ((h.stamps i w hget).1 l hl),
     fun l hl => Nat.lt_succ_of_le ((h.stamps i w hget).2 l hl)⟩) (fun i w hget => by
    rw [pnum_bump]
    have h0 := h.pairs i w hget
    exact ⟨fun l hl => by have h1 := h0.1; rw [hl] at h1; exact ⟨Nat.lt_succ_of_le h1.1, h1.2.1⟩,
      fun l hl => by have h1 := h0.2; rw [hl] at h1; exact ⟨Nat.lt_succ_of_le h1.1, h1.2.1⟩⟩)
    (by rw [pnum_bump]; exact Nat.le_succ_of_le h.at2)
    (fun he => absurd he (by rw [pnum_bump]; exact Nat.ne_of_lt (Nat.lt_succ_of_le h.at2)))

/-- **At a boundary view `LOK` moves to any view without a bump**:
`stamps` and `boundary` together say every stored way is older than the current generation. -/
theorem LOK.of_boundary {P env P' env' : Env} {fe fe' : EnvV} {s : RState} (h : LOK P env fe s)
    (hov : fe.ovl = []) (hv : EnvOKV s.store fe' env') : LOK P' env' fe' s :=
  LOK.of_stale hv (fun i w hget =>
    ⟨fun l hl => Nat.lt_of_le_of_ne ((h.stamps i w hget).1 l hl) ((h.boundary hov i w hget).1 l hl),
     fun l hl => Nat.lt_of_le_of_ne ((h.stamps i w hget).2 l hl) ((h.boundary hov i w hget).2 l hl)⟩) (h.pairs_stale hov) h.at2 (h.pairs2_none hov)

/-- **`KOK` with `LOK` beside it**: the state invariant of the memo triples once T15 exists. A T15 hit in
`memoU` answers from `LOK`, and a body reaches the knot's slots more than once, so the triples carry it.
`KOK` itself is unchanged; `KOKL` only bundles the two, so that a proof reads `hs.wf` or calls
`hs.freshFor` on the pair as it did on `KOK`. -/
structure KOKL (P env : Env) (fe : EnvV) (s : RState) : Prop extends KOK P env fe s where
  lok : LOK P env fe s

/-- The state with the openings' question on (`RState.strict`). -/
@[expose] def _root_.ConLecheX86.Model.RState.up (s : RState) : RState := { s with strict := true }

/-- **The invariant between two questions to the core**: no binder is open, and the core's own invariant holds where the openings ask that nothing above their
depth is open. `b` is the state's own flag: `false` where the state stands for the machine's, which does not ask. A variable that the declaration level makes
itself has its own number. -/
structure KOKB (b : Bool) (P env : Env) (fe : EnvV) (s : RState) : Prop where
  flag : s.strict = b
  closed : s.store.ctx = []
  up : KOKL P env fe s.up

/-- **A run that asks nothing of the flag**: from a state with nothing open its answer is the same with the question on. -/
@[expose] def SameUp {α : Type} (b : Bool) (c : RM α) : Prop :=
  ∀ (s s' : RState) (a : α), s.strict = b → s.store.ctx = [] → c s = .ok (a, s') → s'.strict = b ∧ c s.up = .ok (a, s'.up)

/-- The memo set of a tower is backed at that tower's flag. -/
theorem KOK.memos {P env : Env} {fe : EnvV} {s : RState} (h : KOK P env fe s) (eager : Bool) :
    MemoSetOK P eager env s.store (s.memos eager) := by
  cases eager
  · exact h.plain
  · exact h.eagerM

/-! ## The answer relations (con-ron `SimE`, `SimV`) -/

/-- **The handle-valued answer**: `r` decodes to a `v` well scoped at `d` that con-leche's
pure entry point answers at `e`. -/
@[expose] def SimE (op : Nat → Expr → CheckM Expr) (d : Nat) (e : Expr) (st : Store)
    (r : Handle) : Prop :=
  ∃ v, st.decodeE r = some v ∧ Expr.WScoped d v ∧ op d e = .ok v

/-- **The `Bool`-valued answer** of the defeq slots. -/
@[expose] def SimV (op : Nat → Expr → Expr → CheckM Bool) (d : Nat) (a b : Expr) (x : Bool) :
    Prop :=
  op d a b = .ok x

/-! ## The triples -/

/-- **A handle-valued body (or slot) refines `op`**: the L-RED triple of one function. -/
@[expose] def BodySpec (P env : Env) (fe : EnvV) (body : Nat → Handle → RM Handle)
    (op : Nat → Expr → CheckM Expr) : Prop :=
  ∀ (s₀ : RState) (d : Nat) (i : Handle) (e : Expr),
    KOKL P env fe s₀ → s₀.store.decodeE i = some e → Expr.WScoped d e →
    ⦃fun s => s = s₀⦄ body d i
    ⦃fun r s' => KOKL P env fe s' ∧ s₀.store.Ext s'.store ∧ SimE op d e s'.store r; ⊤⦄

/-- **What a put of an answer for `a` into the slot `sl` asks beside the answer**: at the head normal forms of the plain tower, that `a` is counted, by terms that
resolve if `a` does. -/
@[expose] def SlotCount (P env : Env) (eager : Bool) (st : Store) (sl : Slot) (a : Expr) : Prop :=
  sl = .whnf → eager = false → Counted (fun E => ConLecheX86.Model.ResT P a → ConLecheX86.Model.ResT P E) env false st a

/-- **A body whose answer is put into the slot `sl`**: `BodySpec`, and what the put asks beside the answer. -/
@[expose] def BodySpecS (P env : Env) (fe : EnvV) (eager : Bool) (sl : Slot) (body : Nat → Handle → RM Handle) : Prop :=
  ∀ (s₀ : RState) (d : Nat) (i : Handle) (e : Expr),
    KOKL P env fe s₀ → s₀.store.decodeE i = some e → Expr.WScoped d e →
    ⦃fun s => s = s₀⦄ body d i
    ⦃fun r s' => KOKL P env fe s' ∧ s₀.store.Ext s'.store ∧ SimE (sl.op eager env) d e s'.store r ∧ SlotCount P env eager s'.store sl e; ⊤⦄

/-- **A `Bool`-valued body (or slot) of two subjects refines `op`.** -/
@[expose] def BodySpecV (P env : Env) (fe : EnvV) (body : Nat → Handle → Handle → RM Bool)
    (op : Nat → Expr → Expr → CheckM Bool) : Prop :=
  ∀ (s₀ : RState) (d : Nat) (i j : Handle) (a b : Expr),
    KOKL P env fe s₀ → s₀.store.decodeE i = some a → s₀.store.decodeE j = some b →
    Expr.WScoped d a → Expr.WScoped d b →
    ⦃fun s => s = s₀⦄ body d i j
    ⦃fun x s' => KOKL P env fe s' ∧ s₀.store.Ext s'.store ∧ SimV op d a b x; ⊤⦄

/-- **The answer of an inference with a wanted type** `p` (decoding to `ep`): the pure type `T` of `e` exists; flag `false`: the
handle decodes to `T`; flag `true`: the handle is `p`, and `T` is definitionally equal to `ep`. -/
@[expose] def SimW (opI : Nat → Expr → CheckM Expr) (opV : Nat → Expr → Expr → CheckM Bool) (d : Nat) (e ep : Expr)
    (p : Handle) (st : Store) (r : Handle × Bool) : Prop :=
  ∃ T, Expr.WScoped d T ∧ opI d e = .ok T ∧ (r.2 = false → st.decodeE r.1 = some T) ∧
    (r.2 = true → r.1 = p ∧ opV d T ep = .ok true)

/-- **An inference body with a wanted type refines `opI`**, up to `opV` where the flag is set. -/
@[expose] def BodySpecW (P env : Env) (fe : EnvV) (body : Nat → Handle → Handle → RM (Handle × Bool))
    (opI : Nat → Expr → CheckM Expr) (opV : Nat → Expr → Expr → CheckM Bool) : Prop :=
  ∀ (s₀ : RState) (d : Nat) (i p : Handle) (e ep : Expr),
    KOKL P env fe s₀ → s₀.store.decodeE i = some e → s₀.store.decodeE p = some ep →
    Expr.WScoped d e → Expr.WScoped d ep →
    ⦃fun s => s = s₀⦄ body d i p
    ⦃fun r s' => KOKL P env fe s' ∧ s₀.store.Ext s'.store ∧ SimW opI opV d e ep p s'.store r; ⊤⦄

structure KnotSpec (P env : Env) (fe : EnvV) (eager : Bool) (k : KnotH) : Prop where
  whnfCore : ∀ c, BodySpec P env fe (k.whnfCore c) (fun d e => whnfCore .verified eager env d e c)
  whnf : BodySpec P env fe k.whnf (whnf .verified eager env)
  infer : BodySpec P env fe k.infer (inferTypeCore .verified eager env)
  inferIO : BodySpec P env fe k.inferIO (inferTypeIO .verified eager env)
  defeq : BodySpecV P env fe k.defeq (isDefEqCore .verified eager env)
  /-- the eager slot against the eager tower (con-leche `defeqE := isDefEqCore mode true env`) -/
  defeqE : BodySpecV P env fe k.defeqE (isDefEqCore .verified true env)

structure BodiesOK (P env : Env) (fe : EnvV) (B : Bodies) : Prop where
  whnfCore : ∀ eager k, KnotSpec P env fe eager k → ∀ c,
    BodySpec P env fe (B.whnfCore eager k c) (fun d e => whnfCore .verified eager env d e c)
  /-- the answer is kept, and with it that its term is counted -/
  whnf : ∀ eager k, KnotSpec P env fe eager k → BodySpecS P env fe eager .whnf (B.whnf eager k)
  infer : ∀ eager k, KnotSpec P env fe eager k →
    BodySpec P env fe (B.infer eager k) (inferTypeCore .verified eager env)
  inferIO : ∀ eager k, KnotSpec P env fe eager k →
    BodySpec P env fe (B.inferIO eager k) (inferTypeIO .verified eager env)
  defeq : ∀ eager k, KnotSpec P env fe eager k →
    BodySpecV P env fe (B.defeq eager k) (isDefEqCore .verified eager env)
  inferW : ∀ eager k, KnotSpec P env fe eager k →
    BodySpecW P env fe (B.inferW eager k) (inferTypeCore .verified eager env) (isDefEqCore .verified eager env)

/-! ## A triple from a fixed state is a statement about its successful runs -/

theorem triple_iff_run {β : Type} {s₀ : RState} {c : RM β} {Q : β → RState → Prop} :
    (⦃fun s => s = s₀⦄ c ⦃fun v s' => Q v s'; ⊤⦄) ↔
      ∀ v' s', c s₀ = .ok (v', s') → Q v' s' := by
  constructor
  · intro ⟨h⟩ v' s' hr
    have := h s₀ rfl
    rw [StateT.wp_apply_eq, StateT.run, hr, Except.wp_apply_eq, Lean.Order.pushExcept_ok] at this
    exact this
  · intro h
    refine ⟨fun s hs => ?_⟩
    obtain rfl : s = s₀ := hs
    rw [StateT.wp_apply_eq, StateT.run, Except.wp_apply_eq]
    cases hc : c s with
    | ok r => obtain ⟨v, s'⟩ := r; exact h v s' hc
    | error e =>
      rw [Lean.Order.pushExcept_error, Lean.Order.top_apply, Lean.Order.top_prop_eq]; trivial

/-- Every slot but the head normal forms' asks nothing beside the answer. -/
theorem SlotCount.of_ne {P env : Env} {eager : Bool} {st : Store} {sl : Slot} {a : Expr} (h : sl ≠ .whnf) : SlotCount P env eager st sl a := fun h' => absurd h' h

theorem BodySpec.slot {P env : Env} {fe : EnvV} {eager : Bool} {sl : Slot} {body : Nat → Handle → RM Handle} (h : BodySpec P env fe body (sl.op eager env))
    (hs : sl ≠ .whnf) : BodySpecS P env fe eager sl body := fun s₀ d i e h1 h2 h3 =>
  triple_iff_run.mpr fun v s' hr => let ⟨a, b, c⟩ := triple_iff_run.mp (h s₀ d i e h1 h2 h3) v s' hr; ⟨a, b, c, .of_ne hs⟩

theorem BodySpecS.body {P env : Env} {fe : EnvV} {eager : Bool} {sl : Slot} {body : Nat → Handle → RM Handle} (h : BodySpecS P env fe eager sl body) :
    BodySpec P env fe body (sl.op eager env) := fun s₀ d i e h1 h2 h3 =>
  triple_iff_run.mpr fun v s' hr => let ⟨a, b, c, _⟩ := triple_iff_run.mp (h s₀ d i e h1 h2 h3) v s' hr; ⟨a, b, c⟩

/-- **An answer of the loop within `ownRounds` rounds** is con-leche's, and its term is counted. -/
theorem whnf_of_own {P env : Env} (henv : EnvWF env) {eager : Bool} {st : Store} {d n : Nat} {E w : Expr} (hs : Expr.WScoped d E) (hn : n ≤ RoundBudget.ownRounds)
    (hw : RoundBudget.loopAt .verified eager env n d E = .ok w) : whnf .verified eager env d E = .ok w ∧ SlotCount P env eager st .whnf E := by
  refine ⟨?_, fun _ he => ?_⟩
  · have hf : RoundBudget.ownRounds ≤ whnfLoopFuel := by rw [RoundBudget.ownRounds_eq]; unfold whnfLoopFuel; decide
    rw [whnf_unfold]; exact RoundBudget.loop_mono (Nat.le_trans hn hf) hw
  · subst he; exact Counted.of_run henv hs hw hn

/-- The default of `Bodies.inferW` meets its triple where `infer` does. -/
theorem BodySpecW.of_infer {P env : Env} {fe : EnvV} {body : Nat → Handle → RM Handle} {opI : Nat → Expr → CheckM Expr}
    {opV : Nat → Expr → Expr → CheckM Bool} (h : BodySpec P env fe body opI) :
    BodySpecW P env fe (fun d i _ => do let r ← body d i; pure (r, false)) opI opV := by
  intro s₀ d i p e ep hs hi _ hw _
  rw [triple_iff_run]
  intro v s' hr
  replace hr : (do let r ← body d i; pure (r, false) : RM (Handle × Bool)) s₀ = .ok (v, s') := hr
  cases hb : body d i s₀ with
  | error x =>
    have : (do let r ← body d i; pure (r, false) : RM (Handle × Bool)) s₀ = .error x := by
      show (body d i s₀ >>= _) = _
      rw [hb]; rfl
    rw [this] at hr; cases hr
  | ok q =>
    obtain ⟨r, s1⟩ := q
    have : (do let r ← body d i; pure (r, false) : RM (Handle × Bool)) s₀ = .ok ((r, false), s1) := by
      show (body d i s₀ >>= _) = _
      rw [hb]; rfl
    rw [this] at hr
    cases hr
    obtain ⟨hk, hx, T, hT, hwT, hop⟩ := triple_iff_run.mp (h s₀ d i e hs hi hw) _ _ hb
    exact ⟨hk, hx, T, hwT, hop, fun _ => hT, fun h => Bool.noConfusion h⟩

end ConLecheX86.Link
