-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M3k.Model
public import ConLecheX86.M4a.HeadEnv
public import ConLeche.Kernel.TypeChecker
public import ConLeche.Verify.Shift
public import Std.WP

public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model Std.WP
open scoped Lean.Order

/-! ## The pure entry point of a slot -/

/-- con-leche's pure entry point of a unary memo slot, at `.verified` and the tower's flag. -/
@[expose] def _root_.ConLecheX86.Model.Slot.op (eager : Bool) (env : Env) : Slot → Nat → Expr → CheckM Expr
  | .whnfCore => fun d e => whnfCore .verified eager env d e
  | .whnfCoreCheap => fun d e => whnfCore .verified eager env d e true
  | .whnf => whnf .verified eager env
  | .infer => inferTypeCore .verified eager env
  | .inferIO => inferTypeIO .verified eager env

/-! ## The memo clauses -/

@[expose] def UEntryOK (P : Env) (op : Nat → Expr → CheckM Expr) (st : Store)
    (k v : Handle) : Prop :=
  ∃ a b, st.decodeE k = some a ∧ st.decodeE v = some b ∧ ResT P a ∧
    ∀ d, Expr.wscopedB d a = true → op d a = .ok b

/-- Every entry of a unary memo (a VIEW of the machine's tables, `MemoV`) is backed. -/
@[expose] def UTableOK (P : Env) (op : Nat → Expr → CheckM Expr) (st : Store)
    (t : MemoV Handle Handle) : Prop :=
  ∀ k v, t.get? k = some v → UEntryOK P op st k v

@[expose] def BTableOK (P : Env) (op : Nat → Expr → Expr → CheckM Bool) (st : Store)
    (t : MemoV (Handle × Handle) Bool) : Prop :=
  ∀ a b r, t.get? (a, b) = some r → ∃ ea eb, st.decodeE a = some ea ∧ st.decodeE b = some eb ∧
    ResT P ea ∧ ResT P eb ∧
    ∀ d, Expr.wscopedB d ea = true → Expr.wscopedB d eb = true → op d ea eb = .ok r

/-- One tower's memo set is backed at its flag (con-leche `ModeMemosOK`). -/
structure MemoSetOK (P : Env) (eager : Bool) (env : Env) (st : Store) (ms : MemoSet) : Prop where
  slot : ∀ sl, UTableOK P (sl.op eager env) st (ms.get sl)
  defeq : BTableOK P (isDefEqCore .verified eager env) st ms.defeq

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
  constTy : ∀ k i, s.constTy.get? k = some i → ∃ n us ci,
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
  inst : ∀ k vs d r, s.inst.get? (k, vs, d) = some r → ∃ e es,
    s.store.decodeE k = some e ∧ s.store.decodeList vs = some es ∧
    s.store.decodeE r = some (Expr.instantiateList e es d)
  /-- what con-leche's own checks say of the prefix's names and projection tables -/
  tabP : HeadEnv P
  /-- what is kept of it at the environment the knot computes at -/
  tabC : ViewEnv P env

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
        UEntryOKV env (sl.op eager env) st l.key l.v

/-- **A pair is backed at the CURRENT environment**: `BTableOK`'s clause without its two `ResT` conjuncts. -/
@[expose] def BEntryOKV (op : Nat → Expr → Expr → CheckM Bool) (st : Store) (a b : Handle)
    (r : Bool) : Prop :=
  ∃ ea eb, st.decodeE a = some ea ∧ st.decodeE b = some eb ∧
    ∀ d, Expr.wscopedB d ea = true → Expr.wscopedB d eb = true → op d ea eb = .ok r

/-- **One way of the pair table is right for the phase** at the generation `g` (`bd`: the view is a boundary view):
it is not newer than `g`; at a boundary it is not current; and if it is current, it is backed at `env`. It is used at
`g = lgen + 1`, so a lasting entry (`gen = 0`) is never current: what backs it is `KOK`. -/
@[expose] def PWayOK (env : Env) (st : Store) (g : Nat) (bd : Prop) : Option Way → Prop
  | none => True
  | some l => l.gen ≤ g ∧ (bd → l.gen ≠ g) ∧
      (l.gen = g → BEntryOKV (isDefEqCore .verified l.eager env) st l.key.1 l.key.2 l.r)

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
    PWayOK env s.store (s.lgen + 1) (fe.ovl = []) w.1 ∧ PWayOK env s.store (s.lgen + 1) (fe.ovl = []) w.2

/-- **`LOK` holds whenever every stored way is older than the current generation**: the entry state, where
T15 is empty, and every state an overlay bump leaves -- the design's "vacuous after the bump", which
is what lets `ovl_push` and `ovl_pop_to` re-establish the invariant for free. "Older" (`<`), not only
"not current", since `stamps` and `boundary` ask it too. -/
theorem LOK.of_stale {P env : Env} {fe : EnvV} {s : RState}
    (hv : EnvOKV s.store fe env)
    (hs : ∀ i w, s.loc.get? i = some w →
      (∀ l, w.1 = some l → l.gen < s.lgen) ∧ (∀ l, w.2 = some l → l.gen < s.lgen))
    (hp : ∀ i w, s.pair.get? i = some w →
      (∀ l, w.1 = some l → l.gen < s.lgen + 1) ∧ (∀ l, w.2 = some l → l.gen < s.lgen + 1)) :
    LOK P env fe s := by
  have hway : ∀ o : Option Way, (∀ l, o = some l → l.gen < s.lgen + 1) →
      PWayOK env s.store (s.lgen + 1) (fe.ovl = []) o := by
    intro o ho
    cases o with
    | none => exact trivial
    | some l =>
      have hl := ho l rfl
      exact ⟨Nat.le_of_lt hl, fun _ => Nat.ne_of_lt hl, fun hg => absurd hg (Nat.ne_of_lt hl)⟩
  refine ⟨hv, ?_, ?_, ?_, ?_, fun i w hget => ⟨hway _ (hp i w hget).1, hway _ (hp i w hget).2⟩⟩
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
      (∀ l, w.1 = some l → l.gen < s.lgen + 1) ∧ (∀ l, w.2 = some l → l.gen < s.lgen + 1) := by
  intro i w hget
  obtain ⟨h0, h1⟩ := h.pairs i w hget
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · rw [hl] at h0; exact Nat.lt_of_le_of_ne h0.1 (h0.2.1 hov)
  · rw [hl] at h1; exact Nat.lt_of_le_of_ne h1.1 (h1.2.1 hov)

/-- **The bump re-establishes `LOK` at any view**: by `stamps` every stored way is
at most the old generation, so older than the bumped one, and `LOK.of_stale` applies -- at the same view
(`ISpec.bump`, `CoreSpec.bump`) or at the view a phase moves to (`CoreSpec.phase`, bump folded in). -/
theorem LOK.bump {P env P' env' : Env} {fe fe' : EnvV} {s : RState} (h : LOK P env fe s)
    (hv : EnvOKV s.store fe' env') : LOK P' env' fe' { s with lgen := s.lgen + 1 } :=
  LOK.of_stale hv (fun i w hget =>
    ⟨fun l hl => Nat.lt_succ_of_le ((h.stamps i w hget).1 l hl),
     fun l hl => Nat.lt_succ_of_le ((h.stamps i w hget).2 l hl)⟩) (fun i w hget =>
    ⟨fun l hl => Nat.lt_succ_of_le (PWayOK.le (by rw [← hl]; exact (h.pairs i w hget).1)),
     fun l hl => Nat.lt_succ_of_le (PWayOK.le (by rw [← hl]; exact (h.pairs i w hget).2))⟩)

/-- **At a boundary view `LOK` moves to any view without a bump**:
`stamps` and `boundary` together say every stored way is older than the current generation. -/
theorem LOK.of_boundary {P env P' env' : Env} {fe fe' : EnvV} {s : RState} (h : LOK P env fe s)
    (hov : fe.ovl = []) (hv : EnvOKV s.store fe' env') : LOK P' env' fe' s :=
  LOK.of_stale hv (fun i w hget =>
    ⟨fun l hl => Nat.lt_of_le_of_ne ((h.stamps i w hget).1 l hl) ((h.boundary hov i w hget).1 l hl),
     fun l hl => Nat.lt_of_le_of_ne ((h.stamps i w hget).2 l hl) ((h.boundary hov i w hget).2 l hl)⟩) (h.pairs_stale hov)

/-- **`KOK` with `LOK` beside it**: the state invariant of the memo triples once T15 exists. A T15 hit in
`memoU` answers from `LOK`, and a body reaches the knot's slots more than once, so the triples carry it.
`KOK` itself is unchanged; `KOKL` only bundles the two, so that a proof reads `hs.wf` or calls
`hs.freshFor` on the pair as it did on `KOK`. -/
structure KOKL (P env : Env) (fe : EnvV) (s : RState) : Prop extends KOK P env fe s where
  lok : LOK P env fe s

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
  whnf : ∀ eager k, KnotSpec P env fe eager k →
    BodySpec P env fe (B.whnf eager k) (whnf .verified eager env)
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
