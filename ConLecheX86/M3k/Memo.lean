module

public import ConLecheX86.M3k.Spec
public import ConLeche.Verify.Deep
public import ConLeche.Verify.InferLeaves
public import ConLeche.Verify.Cached.KnotC

public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model Std.WP
open scoped Lean.Order

variable {P env : Env} {fe : EnvV}

/-! ## The pure side: depth invariance and scope of each slot -/

theorem Slot.depth_inv (henv : EnvWF env) (sl : Slot) {eager : Bool} {d₁ d₂ : Nat}
    {e : Expr} (h₁ : Expr.wscopedB d₁ e = true) (h₂ : Expr.wscopedB d₂ e = true) :
    sl.op eager env d₁ e = sl.op eager env d₂ e := by
  cases sl
  · exact whnfCore_depth_inv henv h₁ h₂
  · exact whnfCore_depth_inv henv h₁ h₂
  · exact whnf_depth_inv henv h₁ h₂
  · exact inferTypeCore_depth_inv henv h₁ h₂
  · exact inferTypeIO_depth_inv henv h₁ h₂

theorem Slot.ws (henv : EnvWF env) (sl : Slot) {eager : Bool} {d : Nat} {e v : Expr}
    (h : sl.op eager env d e = .ok v) (hw : Expr.WScoped d e) : Expr.WScoped d v := by
  cases sl
  · exact whnfCore_WScoped henv h hw
  · exact whnfCore_WScoped henv h hw
  · exact whnf_WScoped henv h hw
  · exact inferTypeCore_WScoped henv h hw
  · exact inferTypeIO_WScoped henv h hw

/-! ## The views of the memo sets -/

/-- A slot's view of a tower's memo set is the unary probe. -/
theorem RState.memos_get (s : RState) (eager : Bool) (sl : Slot) :
    (s.memos eager).get sl = ⟨s.getU eager sl⟩ := by
  cases sl <;> rfl

theorem RState.memos_get? (s : RState) (eager : Bool) (sl : Slot) (k : Handle) :
    ((s.memos eager).get sl).get? k = s.getU eager sl k := by
  rw [RState.memos_get]

/-- The defeq view of a tower's memo set is the defeq probe. -/
theorem RState.memos_defeq (s : RState) (eager : Bool) :
    (s.memos eager).defeq = ⟨s.getB eager⟩ := rfl

/-! ## The shapes of the writes -/

/-- **The X-record put changes only `xrec`.** -/
theorem RState.xPut_eq (s : RState) (k : Handle) (f : XRec → XRec) :
    s.xPut k f = { s with xrec := (s.xPut k f).xrec } := by
  unfold RState.xPut
  split
  · rfl
  · split <;> rfl

theorem RState.xPut_store (s : RState) (k : Handle) (f : XRec → XRec) :
    (s.xPut k f).store = s.store := by
  rw [RState.xPut_eq]

theorem RState.xPut_t1 (s : RState) (k : Handle) (f : XRec → XRec) : (s.xPut k f).t1 = s.t1 := by
  rw [RState.xPut_eq]

theorem RState.xPut_t2 (s : RState) (k : Handle) (f : XRec → XRec) : (s.xPut k f).t2 = s.t2 := by
  rw [RState.xPut_eq]

theorem RState.xPut_pair (s : RState) (k : Handle) (f : XRec → XRec) :
    (s.xPut k f).pair = s.pair := by
  rw [RState.xPut_eq]

/-- **A unary write changes only the four tower tables.** -/
theorem RState.putURaw_eq (s : RState) (e : Bool) (sl : Slot) (k v : Handle) :
    s.putURaw e sl k v =
      { s with
        t1 := (s.putURaw e sl k v).t1
        t2 := (s.putURaw e sl k v).t2
        xrec := (s.putURaw e sl k v).xrec
        pair := (s.putURaw e sl k v).pair } := by
  cases e <;> cases sl <;> simp only [RState.putURaw] <;> (try rw [RState.xPut_eq]) <;> rfl

/-- **A pair write changes only the four tower tables** (only `pair`). -/
theorem RState.putWay_eq (s : RState) (e : Bool) (g : Nat) (k : Handle × Handle) (r : Bool) :
    s.putWay e g k r =
      { s with
        t1 := (s.putWay e g k r).t1
        t2 := (s.putWay e g k r).t2
        xrec := (s.putWay e g k r).xrec
        pair := (s.putWay e g k r).pair } := rfl

/-- **A defeq write changes only the four tower tables** (only `pair`). -/
theorem RState.putBRaw_eq (s : RState) (e : Bool) (k : Handle × Handle) (r : Bool) :
    s.putBRaw e k r =
      { s with
        t1 := (s.putBRaw e k r).t1
        t2 := (s.putBRaw e k r).t2
        xrec := (s.putBRaw e k r).xrec
        pair := (s.putBRaw e k r).pair } := rfl

theorem RState.store_putURaw (s : RState) (e : Bool) (sl : Slot) (k v : Handle) :
    (s.putURaw e sl k v).store = s.store := by
  rw [RState.putURaw_eq]

theorem RState.store_putBRaw (s : RState) (e : Bool) (k : Handle × Handle) (r : Bool) :
    (s.putBRaw e k r).store = s.store := rfl

/-! ## The view laws -/

/-- A read of an X-record slot after an X-record put: the key's record is the put's (`f` of the old
record, or of the empty one), or the read is an old one. -/
theorem RState.xPut_bind {s : RState} {k k' : Handle} {f : XRec → XRec} {p : XRec → Option Handle}
    {v' : Handle} (h : ((s.xPut k f).xrec[k']?).bind p = some v') :
    (k = k' ∧ ∃ x, p (f x) = some v' ∧ (s.xrec[k']? = some x ∨ x = {})) ∨
      (s.xrec[k']?).bind p = some v' := by
  unfold RState.xPut at h
  split at h
  · rename_i x hx
    simp only [Std.HashMap.getElem?_insert] at h
    split at h
    · rename_i hk
      have hk' : k = k' := eq_of_beq hk
      subst hk'
      exact Or.inl ⟨rfl, x, by simpa using h, Or.inl hx⟩
    · exact Or.inr h
  · rename_i hx
    split at h
    · simp only [Std.HashMap.getElem?_insert] at h
      split at h
      · rename_i hk
        have hk' : k = k' := eq_of_beq hk
        subst hk'
        exact Or.inl ⟨rfl, {}, by simpa using h, Or.inr rfl⟩
      · exact Or.inr h
    · exact Or.inr h

/-- The slot an X-record put writes: the put's value or an old entry. -/
theorem RState.xPut_bind_same {s : RState} {k k' : Handle} {f : XRec → XRec}
    {p : XRec → Option Handle} {v v' : Handle} (h : ((s.xPut k f).xrec[k']?).bind p = some v')
    (hf : ∀ x, p (f x) = some v) :
    (k = k' ∧ v = v') ∨ (s.xrec[k']?).bind p = some v' := by
  rcases RState.xPut_bind h with ⟨hk, x, hx, -⟩ | h
  · rw [hf x] at hx
    exact Or.inl ⟨hk, Option.some.inj hx⟩
  · exact Or.inr h

/-- A slot an X-record put does not write: an old entry. -/
theorem RState.xPut_bind_other {s : RState} {k k' : Handle} {f : XRec → XRec}
    {p : XRec → Option Handle} {v' : Handle} (h : ((s.xPut k f).xrec[k']?).bind p = some v')
    (hf : ∀ x, p (f x) = p x) (h0 : p {} = none) : (s.xrec[k']?).bind p = some v' := by
  rcases RState.xPut_bind h with ⟨-, x, hx, hx' | rfl⟩ | h
  · rw [hf x] at hx
    rw [hx']
    exact hx
  · rw [hf, h0] at hx
    cases hx
  · exact h

/-- **The unary view law**: a read after a unary write is the written entry (same tower, slot and
key) or an old entry. -/
theorem RState.getU_putURaw {s : RState} {e e' : Bool} {sl sl' : Slot} {k k' v v' : Handle}
    (h : (s.putURaw e sl k v).getU e' sl' k' = some v') :
    (e = e' ∧ sl = sl' ∧ k = k' ∧ v = v') ∨ s.getU e' sl' k' = some v' := by
  cases e <;> cases sl <;> cases e' <;> cases sl' <;>
    simp only [RState.putURaw, RState.getU, RState.xPut_t1, RState.xPut_t2] at h <;>
    first
    | exact absurd h (by simp)
    | exact (Memo.get?_put h).imp (fun ⟨h1, h2⟩ => ⟨rfl, rfl, h1, h2⟩) id
    | exact (RState.xPut_bind_same h (fun _ => rfl)).imp (fun ⟨h1, h2⟩ => ⟨rfl, rfl, h1, h2⟩) id
    | exact Or.inr (RState.xPut_bind_other h (fun _ => rfl) rfl)
    | exact Or.inr h

/-- A unary write leaves the defeq view alone. -/
theorem RState.getB_putURaw (s : RState) (e : Bool) (sl : Slot) (k v : Handle) (e' : Bool)
    (k' : Handle × Handle) : (s.putURaw e sl k v).getB e' k' = s.getB e' k' := by
  cases e <;> cases sl <;> simp only [RState.putURaw, RState.getB, RState.xPut_pair] <;>
    (try rw [RState.xPut_eq]) <;> rfl

/-- A defeq write leaves the unary views alone. -/
theorem RState.getU_putWay (s : RState) (e : Bool) (g : Nat) (k : Handle × Handle) (r : Bool) (e' : Bool)
    (sl' : Slot) (k' : Handle) : (s.putWay e g k r).getU e' sl' k' = s.getU e' sl' k' := by
  cases e' <;> cases sl' <;> rfl

theorem RState.getU_putBRaw (s : RState) (e : Bool) (k : Handle × Handle) (r : Bool) (e' : Bool)
    (sl' : Slot) (k' : Handle) : (s.putBRaw e k r).getU e' sl' k' = s.getU e' sl' k' := by
  cases e' <;> cases sl' <;> rfl

theorem Way.atG?_some {o : Option Way} {e : Bool} {g : Nat} {k : Handle × Handle} {r : Bool}
    (h : Way.atG? o e g k = some r) :
    ∃ l, o = some l ∧ l.key = k ∧ l.eager = e ∧ l.gen = g ∧ l.r = r := by
  cases o with
  | none => cases h
  | some l =>
    change (if (l.key == k && l.eager == e && l.gen == g) = true then some l.r else none) = some r at h
    by_cases hc : (l.key == k && l.eager == e && l.gen == g) = true
    · rw [if_pos hc] at h
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      exact ⟨l, rfl, h1, h2, h3, rfl⟩
    · rw [if_neg hc] at h
      cases h

/-- **A lasting read after a write of generation `g`**: the written entry (if it is a lasting one) or an old one. -/
theorem RState.getB_putWay {s : RState} {e e' : Bool} {g : Nat} {k k' : Handle × Handle} {r r' : Bool}
    (h : (s.putWay e g k r).getB e' k' = some r') :
    (g = 0 ∧ e = e' ∧ k = k' ∧ r = r') ∨ s.getB e' k' = some r' := by
  by_cases hi : pairSet s.pairLog k = pairSet s.pairLog k'
  · have hrd : (s.putWay e g k r).getB e' k' = (Way.at? (some ⟨k, e, r, g⟩) e' k').or
        (Way.at? (match s.pair[pairSet s.pairLog k]? with | some (w, _) => w | none => none) e' k') := by
      unfold RState.putWay RState.getB
      simp only [← hi, Std.HashMap.getElem?_insert_self]
      rfl
    rw [hrd] at h
    cases h0 : Way.at? (some ⟨k, e, r, g⟩) e' k' with
    | some x =>
      rw [h0] at h
      cases h
      obtain ⟨l, hl, h1, h2, h3, h4⟩ := Way.atG?_some h0
      cases hl
      exact Or.inl ⟨h3, h2, h1, h4⟩
    | none =>
      rw [h0, Option.none_or] at h
      right
      unfold RState.getB
      rw [← hi]
      cases hp : s.pair[pairSet s.pairLog k]? with
      | none => rw [hp] at h; cases h
      | some p =>
        obtain ⟨w₀, w₁⟩ := p
        rw [hp] at h
        simp only at h
        simp only [h, Option.some_or]
  · right
    have hrd : (s.putWay e g k r).getB e' k' = s.getB e' k' := by
      unfold RState.putWay RState.getB
      simp only [Std.HashMap.getElem?_insert, beq_iff_eq, hi, ite_false]
    rw [← hrd]
    exact h

/-- A phase write adds no lasting entry (it can only push one out). -/
theorem RState.getB_putPRaw {s : RState} {e e' : Bool} {k k' : Handle × Handle} {r r' : Bool}
    (h : (s.putPRaw e k r).getB e' k' = some r') : s.getB e' k' = some r' :=
  (RState.getB_putWay h).resolve_left fun h => absurd h.1 (Nat.succ_ne_zero _)

/-- **The defeq view law** (the 2-way PAIR): a read after a defeq write is the written entry (same
tower and ordered key) or an old entry (the old way 0, now way 1; the old way 1 is dropped). -/
theorem RState.getB_putBRaw {s : RState} {e e' : Bool} {k k' : Handle × Handle} {r r' : Bool}
    (h : (s.putBRaw e k r).getB e' k' = some r') :
    (e = e' ∧ k = k' ∧ r = r') ∨ s.getB e' k' = some r' :=
  (RState.getB_putWay h).imp_left fun h => h.2

/-! ## The invariant at a tower write -/

/-- **`KOK` at a state that differs only in the four tower tables**: the other fields are unchanged,
so only the two memo sets need backing. -/
theorem KOK.tables {s s' : RState} (h : KOK P env fe s)
    (hs : s' = { s with t1 := s'.t1, t2 := s'.t2, xrec := s'.xrec, pair := s'.pair })
    (hp : MemoSetOK P false env s.store s'.plain) (he : MemoSetOK P true env s.store s'.eagerM) :
    KOK P env fe s' := by
  rw [hs] at hp he ⊢
  exact { h with plain := hp, eagerM := he }

/-- **A unary write of a backed entry keeps both memo sets backed.** -/
theorem MemoSetOK.putURaw {s : RState} (hms : ∀ e', MemoSetOK P e' env s.store (s.memos e'))
    {e : Bool} {sl : Slot} {k v : Handle} (hkv : UEntryOK P (sl.op e env) s.store k v) (e' : Bool) :
    MemoSetOK P e' env s.store ((s.putURaw e sl k v).memos e') := by
  refine ⟨fun sl' k' v' h' => ?_, fun a b r h' => ?_⟩
  · rw [RState.memos_get?] at h'
    rcases RState.getU_putURaw h' with ⟨rfl, rfl, rfl, rfl⟩ | h'
    · exact hkv
    · exact (hms e').slot sl' k' v' (by rw [RState.memos_get?]; exact h')
  · have h'' : (s.putURaw e sl k v).getB e' (a, b) = some r := h'
    rw [RState.getB_putURaw] at h''
    exact (hms e').defeq a b r h''

/-- **A defeq write of a backed entry keeps both memo sets backed.** -/
theorem MemoSetOK.putBRaw {s : RState} (hms : ∀ e', MemoSetOK P e' env s.store (s.memos e'))
    {e : Bool} {a b : Handle} {r : Bool}
    (hab : ∃ ea eb, s.store.decodeE a = some ea ∧ s.store.decodeE b = some eb ∧ ConLecheX86.Model.ResT P ea ∧
      ConLecheX86.Model.ResT P eb ∧ ∀ d, Expr.wscopedB d ea = true → Expr.wscopedB d eb = true →
        isDefEqCore .verified e env d ea eb = .ok r) (e' : Bool) :
    MemoSetOK P e' env s.store ((s.putBRaw e (a, b) r).memos e') := by
  refine ⟨fun sl' k' v' h' => ?_, fun a' b' r' h' => ?_⟩
  · rw [RState.memos_get?, RState.getU_putBRaw] at h'
    exact (hms e').slot sl' k' v' (by rw [RState.memos_get?]; exact h')
  · have h'' : (s.putBRaw e (a, b) r).getB e' (a', b') = some r' := h'
    rcases RState.getB_putBRaw h'' with ⟨rfl, hk, rfl⟩ | h''
    · cases hk; exact hab
    · exact (hms e').defeq a' b' r' h''

/-- A phase write keeps both memo sets backed: they read the lasting entries only. -/
theorem MemoSetOK.putPRaw {s : RState} (hms : ∀ e', MemoSetOK P e' env s.store (s.memos e'))
    (e : Bool) (k : Handle × Handle) (r : Bool) (e' : Bool) :
    MemoSetOK P e' env s.store ((s.putPRaw e k r).memos e') := by
  refine ⟨fun sl' k' v' h' => ?_, fun a' b' r' h' => ?_⟩
  · rw [RState.memos_get?] at h'
    have h'' : (s.putPRaw e k r).getU e' sl' k' = some v' := h'
    unfold RState.putPRaw at h''
    rw [RState.getU_putWay] at h''
    exact (hms e').slot sl' k' v' (by rw [RState.memos_get?]; exact h'')
  · have h'' : (s.putPRaw e k r).getB e' (a', b') = some r' := h'
    exact (hms e').defeq a' b' r' (RState.getB_putPRaw h'')

/-- The R bit gives `Res P` of the key's decode. -/
theorem KOK.res_of_bit {s : RState} (h : KOK P env fe s) {k : Handle} {a : Expr}
    (hb : s.store.resBit k = true) (hk : s.store.decodeE k = some a) : ConLecheX86.Model.ResT P a := by
  obtain ⟨e, he, hr⟩ := h.res k hb
  rw [hk] at he; cases he; exact hr

/-- The unary write without its guard keeps the invariant, given `Res P` of the key. -/
theorem KOK.putURaw {s : RState} (h : KOK P env fe s) {eager : Bool} {sl : Slot} {k v : Handle}
    (hkv : UEntryOK P (sl.op eager env) s.store k v) : KOK P env fe (s.putURaw eager sl k v) :=
  KOK.tables h (RState.putURaw_eq s eager sl k v)
    (MemoSetOK.putURaw h.memos hkv false) (MemoSetOK.putURaw h.memos hkv true)

/-- **The phase-memo write keeps the invariant**: it changes only `loc`, and no clause of
`KOK` reads `loc` (T15's ways are `LOK`'s, design rev 4 section 3), so every clause is the old one. -/
theorem KOK.putLRaw {s : RState} (h : KOK P env fe s) (sid : Nat) (k v : Handle) :
    KOK P env fe (s.putLRaw sid k v) :=
  { h with }

theorem RState.store_putLRaw (s : RState) (sid : Nat) (k v : Handle) :
    (s.putLRaw sid k v).store = s.store := rfl

/-- **The unary put keeps the invariant**: the caller gives the key's and the value's decodes and
the pure run at every depth the key is scoped at; the R bit (the policy) gives `Res P`. A put the bit
refuses with an overlay in use goes to T15, which `KOK` does not read (`KOK.putLRaw`); the
view `fe'` the put is given is any view. -/
theorem KOK.putU {s : RState} (h : KOK P env fe s) {fe' : EnvV} {eager : Bool} {sl : Slot} {k v : Handle}
    {a b : Expr} (hk : s.store.decodeE k = some a) (hv : s.store.decodeE v = some b)
    (hop : ∀ d, Expr.wscopedB d a = true → sl.op eager env d a = .ok b) :
    KOK P env fe (s.putU fe' eager sl k v) := by
  unfold RState.putU
  split
  · rename_i hb
    exact h.putURaw ⟨a, b, hk, hv, h.res_of_bit hb hk, hop⟩
  · split
    · exact h.putLRaw _ _ _
    · exact h

theorem RState.store_putU (s : RState) (fe : EnvV) (eager : Bool) (sl : Slot) (k v : Handle) :
    (s.putU fe eager sl k v).store = s.store := by
  unfold RState.putU; split
  · exact RState.store_putURaw ..
  · split
    · exact RState.store_putLRaw ..
    · rfl

/-- **The defeq put keeps the invariant** (both signs). -/
theorem KOK.putB {s : RState} (h : KOK P env fe s) {fe' : EnvV} {eager : Bool} {i j : Handle} {r : Bool}
    {a b : Expr} (hi : s.store.decodeE i = some a) (hj : s.store.decodeE j = some b)
    (hop : ∀ d, Expr.wscopedB d a = true → Expr.wscopedB d b = true →
      isDefEqCore .verified eager env d a b = .ok r) :
    KOK P env fe (s.putB fe' eager i j r) := by
  unfold RState.putB
  split
  · rename_i hb
    simp only [Bool.and_eq_true] at hb
    have hab : ∃ ea eb, s.store.decodeE i = some ea ∧ s.store.decodeE j = some eb ∧
        ConLecheX86.Model.ResT P ea ∧ ConLecheX86.Model.ResT P eb ∧ ∀ d, Expr.wscopedB d ea = true →
          Expr.wscopedB d eb = true → isDefEqCore .verified eager env d ea eb = .ok r :=
      ⟨a, b, hi, hj, h.res_of_bit hb.1 hi, h.res_of_bit hb.2 hj, hop⟩
    exact KOK.tables h (RState.putBRaw_eq s eager (i, j) r)
      (MemoSetOK.putBRaw h.memos hab false) (MemoSetOK.putBRaw h.memos hab true)
  · split
    · exact KOK.tables h (RState.putWay_eq s eager (s.lgen + 1) (i, j) r)
        (MemoSetOK.putPRaw h.memos eager (i, j) r false) (MemoSetOK.putPRaw h.memos eager (i, j) r true)
    · exact h

theorem RState.store_putB (s : RState) (fe : EnvV) (eager : Bool) (i j : Handle) (r : Bool) :
    (s.putB fe eager i j r).store = s.store := by
  unfold RState.putB; split
  · exact RState.store_putBRaw ..
  · split <;> rfl

theorem UEntryOKV.ext {op : Nat → Expr → CheckM Expr} {st st' : Store} (hx : Store.Ext st st')
    {k v : Handle} (h : UEntryOKV env op st k v) : UEntryOKV env op st' k v := by
  obtain ⟨a, b, ha, hb, hop⟩ := h
  exact ⟨a, b, decodeE_ext hx ha, decodeE_ext hx hb, hop⟩

theorem LWayOK.ext {st st' : Store} (hx : Store.Ext st st') {g : Nat} :
    ∀ {w : Option LWay}, LWayOK env st g w → LWayOK env st' g w
  | none, _ => trivial
  | some _, h => fun hg => by
    obtain ⟨sl, e, hs, hu⟩ := h hg
    exact ⟨sl, e, hs, hu.ext hx⟩

theorem BEntryOKV.ext {op : Nat → Expr → Expr → CheckM Bool} {st st' : Store} (hx : Store.Ext st st')
    {a b : Handle} {r : Bool} (h : BEntryOKV op st a b r) : BEntryOKV op st' a b r := by
  obtain ⟨ea, eb, ha, hb, hop⟩ := h
  exact ⟨ea, eb, decodeE_ext hx ha, decodeE_ext hx hb, hop⟩

theorem PWayOK.ext {st st' : Store} (hx : Store.Ext st st') {g : Nat} {bd : Prop} :
    ∀ {w : Option Way}, PWayOK env st g bd w → PWayOK env st' g bd w
  | none, _ => trivial
  | some _, h => ⟨h.1, h.2.1, fun hg => (h.2.2 hg).ext hx⟩

/-- `LOK` survives a step that leaves `loc`, `lgen` and `pair` alone and only grows the store. -/
theorem LOK.of_ext {s s' : RState} (h : LOK P env fe s) (hv : EnvOKV s'.store fe env)
    (hloc : s'.loc = s.loc) (hg : s'.lgen = s.lgen) (hx : Store.Ext s.store s'.store)
    (hpr : s'.pair = s.pair := by rfl) : LOK P env fe s' :=
  ⟨hv, fun i w hw => by rw [hg]; rw [hloc] at hw; exact (h.way0 i w hw).ext hx,
    fun i w hw => by rw [hg]; rw [hloc] at hw; exact (h.way1 i w hw).ext hx,
    fun i w hw => by rw [hg]; rw [hloc] at hw; exact h.stamps i w hw,
    fun ho i w hw => by rw [hg]; rw [hloc] at hw; exact h.boundary ho i w hw,
    fun i w hw => by
      rw [hg]; rw [hpr] at hw
      exact ⟨(h.pairs i w hw).1.ext hx, (h.pairs i w hw).2.ext hx⟩⟩

theorem KOKL.frame {s s' : RState} (h : KOKL P env fe s) (h' : KOK P env fe s')
    (hloc : s'.loc = s.loc) (hg : s'.lgen = s.lgen) (hx : Store.Ext s.store s'.store)
    (hpr : s'.pair = s.pair := by rfl) : KOKL P env fe s' :=
  { toKOK := h', lok := h.lok.of_ext h'.view hloc hg hx hpr }

theorem LWay.at?_some {o : Option LWay} {sid gen : Nat} {k r : Handle}
    (h : LWay.at? o sid gen k = some r) :
    ∃ l, o = some l ∧ l.key = k ∧ l.sid = sid ∧ l.gen = gen ∧ l.v = r := by
  cases o with
  | none => cases h
  | some l =>
    change (if (l.key == k && l.sid == sid && l.gen == gen) = true then some l.v else none) = some r at h
    by_cases hc : (l.key == k && l.sid == sid && l.gen == gen) = true
    · rw [if_pos hc] at h
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      exact ⟨l, rfl, h1, h2, h3, rfl⟩
    · rw [if_neg hc] at h
      cases h

/-- **A T15 hit is backed**: under `LOK`, the phase memo's answer at a kept slot's id is an entry of that
slot at the current environment. -/
theorem LOK.getL {s : RState} (h : LOK P env fe s) {sl : Slot} {eager : Bool}
    (hk : sl.kept eager = true) {k r : Handle} (hg : s.getL (sl.sid eager) k = some r) :
    UEntryOKV env (sl.op eager env) s.store k r := by
  have back : ∀ {o : Option LWay}, LWayOK env s.store s.lgen o →
      LWay.at? o (sl.sid eager) s.lgen k = some r → UEntryOKV env (sl.op eager env) s.store k r := by
    intro o ho hat
    obtain ⟨l, rfl, hkey, hsid, hgen, hv⟩ := LWay.at?_some hat
    obtain ⟨sl', e', hss, hu⟩ := ho hgen
    rw [hsid, sidSlot_sid hk] at hss
    cases hss
    rw [hkey, hv] at hu
    exact hu
  unfold RState.getL at hg
  split at hg
  · rename_i w₀ w₁ hw
    have hw' : s.loc.get? (locSet s.localLog k (sl.sid eager) s.lgen) = some (w₀, w₁) := by
      rw [Std.HashMap.get?_eq_getElem?]; exact hw
    cases h0 : LWay.at? w₀ (sl.sid eager) s.lgen k with
    | some x =>
      rw [h0] at hg
      cases hg
      exact back (h.way0 _ _ hw') h0
    | none =>
      rw [h0] at hg
      exact back (h.way1 _ _ hw') hg
  · cases hg

/-- **The phase-memo write keeps `LOK`** at a kept slot, given the entry at the current environment, under
an overlay (`hov`, `putU`'s guard: at a boundary view `boundary` forbids a current way). -/
theorem LOK.putLRaw {s : RState} (h : LOK P env fe s) {sl : Slot} {eager : Bool}
    (hk : sl.kept eager = true) (hov : fe.ovl.isEmpty = false) {k v : Handle}
    (hu : UEntryOKV env (sl.op eager env) s.store k v) :
    LOK P env fe (s.putLRaw (sl.sid eager) k v) := by
  have hnew : LWayOK env s.store s.lgen (some ⟨k, sl.sid eager, v, s.lgen⟩) :=
    fun _ => ⟨sl, eager, sidSlot_sid hk, hu⟩
  refine ⟨h.view, fun i w hw => ?_, fun i w hw => ?_, fun i w hw => ?_,
    fun ho => absurd hov (by rw [ho]; decide), h.pairs⟩
  · simp only [RState.putLRaw, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hw
    split at hw
    · cases hw; exact hnew
    · exact h.way0 i w (by rw [Std.HashMap.get?_eq_getElem?]; exact hw)
  · simp only [RState.putLRaw, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hw
    split at hw
    · cases hw
      dsimp only
      split
      · rename_i a b hab
        exact h.way0 _ (a, b) (by rw [Std.HashMap.get?_eq_getElem?]; exact hab)
      · trivial
    · exact h.way1 i w (by rw [Std.HashMap.get?_eq_getElem?]; exact hw)
  · simp only [RState.putLRaw, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hw
    split at hw
    · cases hw
      refine ⟨fun l hl => ?_, fun l hl => ?_⟩
      · cases hl; exact Nat.le_refl _
      · dsimp only at hl
        split at hl
        · rename_i a b hab
          exact (h.stamps _ (a, b) (by rw [Std.HashMap.get?_eq_getElem?]; exact hab)).1 l hl
        · cases hl
    · exact h.stamps i w (by rw [Std.HashMap.get?_eq_getElem?]; exact hw)

theorem RState.loc_putURaw (s : RState) (e : Bool) (sl : Slot) (k v : Handle) :
    (s.putURaw e sl k v).loc = s.loc := by
  rw [RState.putURaw_eq]

theorem RState.lgen_putURaw (s : RState) (e : Bool) (sl : Slot) (k v : Handle) :
    (s.putURaw e sl k v).lgen = s.lgen := by
  rw [RState.putURaw_eq]

theorem RState.pair_putURaw (s : RState) (e : Bool) (sl : Slot) (k v : Handle) :
    (s.putURaw e sl k v).pair = s.pair := by
  cases e <;> cases sl <;> first | rfl | exact RState.xPut_pair ..

/-- **A phase hit of the pair table is backed**: under `LOK`, the answer at the current generation is the pure
function's at the current environment. -/
theorem LOK.getP {s : RState} (h : LOK P env fe s) {eager : Bool} {a b : Handle} {r : Bool}
    (hg : s.getP eager (a, b) = some r) :
    BEntryOKV (isDefEqCore .verified eager env) s.store a b r := by
  have back : ∀ {o : Option Way}, PWayOK env s.store (s.lgen + 1) (fe.ovl = []) o →
      Way.atG? o eager (s.lgen + 1) (a, b) = some r →
      BEntryOKV (isDefEqCore .verified eager env) s.store a b r := by
    intro o ho hat
    obtain ⟨l, rfl, hkey, he, hgen, hr⟩ := Way.atG?_some hat
    have hu := ho.2.2 hgen
    rw [hkey, he, hr] at hu
    exact hu
  unfold RState.getP at hg
  split at hg
  · rename_i w₀ w₁ hw
    have hw' : s.pair.get? (pairSet s.pairLog (a, b)) = some (w₀, w₁) := by
      rw [Std.HashMap.get?_eq_getElem?]; exact hw
    cases h0 : Way.atG? w₀ eager (s.lgen + 1) (a, b) with
    | some x =>
      rw [h0] at hg
      cases hg
      exact back (h.pairs _ _ hw').1 h0
    | none =>
      rw [h0] at hg
      exact back (h.pairs _ _ hw').2 hg
  · cases hg

/-- **A write of the pair table keeps `LOK`**, given that the new way is right for the phase. -/
theorem LOK.putWay {s : RState} (h : LOK P env fe s) {eager : Bool} {g : Nat} {k : Handle × Handle} {r : Bool}
    (hnew : PWayOK env s.store (s.lgen + 1) (fe.ovl = []) (some ⟨k, eager, r, g⟩)) :
    LOK P env fe (s.putWay eager g k r) := by
  refine ⟨h.view, h.way0, h.way1, h.stamps, h.boundary, fun i w hw => ?_⟩
  simp only [RState.putWay, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hw
  split at hw
  · cases hw
    refine ⟨hnew, ?_⟩
    dsimp only
    split
    · rename_i a b hab
      exact (h.pairs _ (a, b) (by rw [Std.HashMap.get?_eq_getElem?]; exact hab)).1
    · trivial
  · exact h.pairs i w (by rw [Std.HashMap.get?_eq_getElem?]; exact hw)

/-- **The unary put keeps `KOKL`** at the invariant's own view `fe` (a T15 put at another view could make a
way current at a boundary view, which `boundary` forbids). -/
theorem KOKL.putU {s : RState} (h : KOKL P env fe s) {eager : Bool} {sl : Slot}
    {k v : Handle} {a b : Expr} (hk : s.store.decodeE k = some a) (hv : s.store.decodeE v = some b)
    (hop : ∀ d, Expr.wscopedB d a = true → sl.op eager env d a = .ok b) :
    KOKL P env fe (s.putU fe eager sl k v) := by
  unfold RState.putU
  split
  · rename_i hb
    exact h.frame (h.toKOK.putURaw ⟨a, b, hk, hv, h.toKOK.res_of_bit hb hk, hop⟩)
      (RState.loc_putURaw ..) (RState.lgen_putURaw ..)
      (by rw [RState.store_putURaw]; exact Store.Ext.refl _) (RState.pair_putURaw ..)
  · split
    · rename_i _ hc
      simp only [Bool.and_eq_true] at hc
      have hov : fe.ovl.isEmpty = false := by simpa using hc.1
      exact { toKOK := h.toKOK.putLRaw _ _ _, lok := h.lok.putLRaw hc.2 hov ⟨a, b, hk, hv, hop⟩ }
    · exact h

theorem KOKL.putB {s : RState} (h : KOKL P env fe s) {eager : Bool} {i j : Handle} {r : Bool}
    {a b : Expr} (hi : s.store.decodeE i = some a) (hj : s.store.decodeE j = some b)
    (hop : ∀ d, Expr.wscopedB d a = true → Expr.wscopedB d b = true →
      isDefEqCore .verified eager env d a b = .ok r) :
    KOKL P env fe (s.putB fe eager i j r) := by
  refine { toKOK := h.toKOK.putB hi hj hop, lok := ?_ }
  unfold RState.putB
  split
  ·
    exact h.lok.putWay ⟨Nat.zero_le _, fun _ => (Nat.succ_ne_zero _).symm, fun hg => absurd hg (Nat.succ_ne_zero _).symm⟩
  · split
    · rename_i _ hc
      refine h.lok.putWay ⟨Nat.le_refl _, fun ho => ?_, fun _ => ⟨a, b, hi, hj, hop⟩⟩
      rw [ho] at hc
      exact absurd hc (by decide)
    · exact h.lok

end ConLecheX86.Link
