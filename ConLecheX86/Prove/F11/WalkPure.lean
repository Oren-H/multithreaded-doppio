import ConLecheX86.M4b.Positivity

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLeche

set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11

/-! ## The memo-free values -/

/-- The depth of the term at `h` (M4b `depthGo`'s value): 1 at a leaf (a bound or free variable, a sort, a
constant, a literal; the `fvar`'s annotation is not entered), `max` of the children + 1 at a compound node. -/
def depthP (st : Store) (h : Handle) : Nat :=
  match st.viewE? h with
  | some (.app f a) => if hc : f < h ∧ a < h then max (depthP st f) (depthP st a) + 1 else 0
  | some (.lam t b) => if hc : t < h ∧ b < h then max (depthP st t) (depthP st b) + 1 else 0
  | some (.forallE t b) => if hc : t < h ∧ b < h then max (depthP st t) (depthP st b) + 1 else 0
  | some (.letE t v b) =>
    if hc : t < h ∧ v < h ∧ b < h then max (max (depthP st t) (depthP st v)) (depthP st b) + 1 else 0
  | some (.proj _ _ x) => if hc : x < h then depthP st x + 1 else 0
  | _ => 1
termination_by h
decreasing_by all_goals first | exact hc | exact hc.1 | exact hc.2.1 | exact hc.2.2 | exact hc.2

/-- Does a constant of `names` occur in the term at `h` (M4b `mentionsAnyGo`'s value): syntactic, the `fvar`'s
annotation entered, a `proj` node's structure name counted. -/
def mentP (st : Store) (names : List Handle) (h : Handle) : Bool :=
  match st.viewE? h with
  | some (.const n _) => names.contains n
  | some (.fvar _ ty) => if hc : ty < h then mentP st names ty else false
  | some (.app f a) => if hc : f < h ∧ a < h then mentP st names f || mentP st names a else false
  | some (.lam t b) => if hc : t < h ∧ b < h then mentP st names t || mentP st names b else false
  | some (.forallE t b) => if hc : t < h ∧ b < h then mentP st names t || mentP st names b else false
  | some (.letE t v b) =>
    if hc : t < h ∧ v < h ∧ b < h then mentP st names t || mentP st names v || mentP st names b else false
  | some (.proj s _ x) => if hc : x < h then names.contains s || mentP st names x else false
  | _ => false
termination_by h
decreasing_by all_goals first | exact hc | exact hc.1 | exact hc.2.1 | exact hc.2.2 | exact hc.2

/-- Does a member (a constant of `names`) or a hole (a free variable `lo ≤ i < hi`) occur in the term at `h`
(M4b `nestOccGo`'s value): the `fvar`'s annotation NOT entered, a `proj` node's structure name no occurrence. -/
def noccP (st : Store) (names : List Handle) (lo hi : Nat) (h : Handle) : Bool :=
  match st.viewE? h with
  | some (.fvar i _) => decide (lo ≤ i) && decide (i < hi)
  | some (.const n _) => names.contains n
  | some (.app f a) => if hc : f < h ∧ a < h then noccP st names lo hi f || noccP st names lo hi a else false
  | some (.lam t b) => if hc : t < h ∧ b < h then noccP st names lo hi t || noccP st names lo hi b else false
  | some (.forallE t b) =>
    if hc : t < h ∧ b < h then noccP st names lo hi t || noccP st names lo hi b else false
  | some (.letE t v b) =>
    if hc : t < h ∧ v < h ∧ b < h then
      noccP st names lo hi t || noccP st names lo hi v || noccP st names lo hi b
    else false
  | some (.proj _ _ x) => if hc : x < h then noccP st names lo hi x else false
  | _ => false
termination_by h
decreasing_by all_goals first | exact hc | exact hc.1 | exact hc.2.1 | exact hc.2.2 | exact hc.2

/-! ## The models' runs -/

variable {σ : Type} [IndCtx σ]

/-! ### Helpers: the store's children, the monad's runs, the memo invariants -/

namespace WalkPureAux

theorem words_e_ge (w : NodeE) : 3 ≤ (Node.e w).words := by
  cases w <;> simp only [Node.words] <;> (try split) <;> omega

theorem viewE_isSome_of_decodeE {st : Store} {c : Handle} (hd : (st.decodeE c).isSome = true) :
    (st.viewE? c).isSome = true := by
  cases hv : st.viewE? c with
  | some _ => rfl
  | none => rw [Store.decodeE.eq_def, hv] at hd; exact hd

theorem node_of_viewE {st : Store} {h : Handle} {w : NodeE} (hv : st.viewE? h = some w) :
    st.node? h = some (.e w) := by
  unfold viewE? at hv
  split at hv
  · rename_i v hn; cases hv; exact hn
  · cases hv

/-- An expression node's handle is at least 1 (`WF.span`). -/
theorem one_le {st : Store} (hwf : st.WF) {h : Handle} {w : NodeE} (hv : st.viewE? h = some w) :
    1 ≤ h := by
  have hn := node_of_viewE hv
  unfold node? at hn
  obtain ⟨ent, he, -⟩ := Option.map_eq_some_iff.mp hn
  exact (hwf.span h ent he).1

/-- An expression node `c` below an expression node `h` ends at or before `h` (`WF.apart`), and an
expression node has 3 words or more (`Node.words`). -/
theorem below3 {st : Store} (hwf : st.WF) {h c : Handle} {w : NodeE} (hv : st.viewE? h = some w)
    (hc : (st.viewE? c).isSome = true) (hlt : c < h) : c + 3 ≤ h := by
  obtain ⟨wc, hvc⟩ := Option.isSome_iff_exists.mp hc
  have hn := node_of_viewE hv
  have hnc := node_of_viewE hvc
  unfold node? at hn hnc
  obtain ⟨ent, he, hent⟩ := Option.map_eq_some_iff.mp hn
  obtain ⟨entc, hec, hentc⟩ := Option.map_eq_some_iff.mp hnc
  have := hwf.apart c entc h ent hec he hlt
  have h3 := words_e_ge wc
  rw [hentc] at this
  simp only [Handle] at *
  omega

/-- A good expression child of `h`: an expression node, 3 words or more below `h`. -/
def Good (st : Store) (h c : Handle) : Prop := (st.viewE? c).isSome = true ∧ c + 3 ≤ h

/-- The expression children of an expression node of a well-formed store are good. -/
theorem kids {st : Store} (hwf : st.WF) {h : Handle} {w : NodeE} (hv : st.viewE? h = some w) :
    match w with
    | .fvar _ ty => Good st h ty
    | .app f a => Good st h f ∧ Good st h a
    | .lam t b => Good st h t ∧ Good st h b
    | .forallE t b => Good st h t ∧ Good st h b
    | .letE t v b => Good st h t ∧ Good st h v ∧ Good st h b
    | .proj _ _ x => Good st h x
    | _ => True := by
  have hn := node_of_viewE hv
  have hk := hwf.kids_lt hn
  have hd := hwf.decodes_of_node hn
  simp only [Decodes] at hd
  rw [ConLecheX86.Link.decodeE_view_lt hv hk] at hd
  have g : ∀ c, c < h → (st.decodeE c).isSome = true → Good st h c := fun c hlt hdc =>
    ⟨viewE_isSome_of_decodeE hdc, below3 hwf hv (viewE_isSome_of_decodeE hdc) hlt⟩
  cases w <;> simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true] at hk <;>
    simp only [ConLecheX86.Link.opt2_isSome, ConLecheX86.Link.opt3_isSome, Option.isSome_map,
      Bool.and_eq_true] at hd <;>
    simp only []
  case fvar => exact g _ hk hd
  case app => exact ⟨g _ hk.1 hd.1, g _ hk.2 hd.2⟩
  case lam => exact ⟨g _ hk.1 hd.1, g _ hk.2 hd.2⟩
  case forallE => exact ⟨g _ hk.1 hd.1, g _ hk.2 hd.2⟩
  case letE => exact ⟨g _ hk.1 hd.1.1, g _ hk.2.1 hd.1.2, g _ hk.2.2 hd.2⟩
  case proj => exact g _ hk.2 hd.2

/-! Arithmetic on `Nat` (stated over `Nat`: `omega` does not see a `<` stated on `Handle`). -/

theorem lt3 {h c : Nat} (hc : c + 3 ≤ h) : c < h := by omega

theorem fuel_lt {h c fuel : Nat} (hc : c + 3 ≤ h) (hlt : h < 3 * (fuel + 1)) : c < 3 * fuel := by
  omega

theorem lt_fuel {e : Nat} (h32 : e < 2 ^ 32) : e < 3 * coreWalkFuel := by
  unfold coreWalkFuel; omega

theorem le1 {a f h : Nat} (ha : a ≤ f) (hf : f + 3 ≤ h) : a + 1 ≤ h := by omega

theorem le2 {a b f g h : Nat} (ha : a ≤ f) (hb : b ≤ g) (hf : f + 3 ≤ h) (hg : g + 3 ≤ h) :
    max a b + 1 ≤ h := by omega

theorem le3 {a b c f g k h : Nat} (ha : a ≤ f) (hb : b ≤ g) (hc : c ≤ k) (hf : f + 3 ≤ h)
    (hg : g + 3 ≤ h) (hk : k + 3 ≤ h) : max (max a b) c + 1 ≤ h := by omega

/-! The monad. -/

theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

theorem pure_ok {ε α : Type} (a : α) : (pure a : Except ε α) = Except.ok a := rfl

theorem view_run {s : σ} {h : Handle} {w : NodeE} (hv : (IndCtx.store s).viewE? h = some w) :
    (view (σ := σ) h).run s = .ok (w, s) := by
  simp only [view, getStore, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_ok, ok_bind]
  rw [hv]; rfl

/-! The memo invariant: every entry is the memo-free value. -/

def Memo {α : Type} (P : Handle → α) (m : Std.HashMap Handle α) : Prop :=
  ∀ k r, m[k]? = some r → r = P k

theorem Memo.ins {α : Type} {P : Handle → α} {m : Std.HashMap Handle α} (hm : Memo P m) (k : Handle) :
    Memo P (m.insert k (P k)) := by
  intro k' r h
  rw [Std.HashMap.getElem?_insert] at h
  split at h
  · rename_i hk; cases h; rw [eq_of_beq hk]
  · exact hm _ _ h

theorem memo_empty {α : Type} (P : Handle → α) : Memo P (∅ : Std.HashMap Handle α) := by
  intro k r h
  rw [Std.HashMap.getElem?_empty] at h
  cases h

/-! ### `depthGo` -/

theorem depthGo_run {s : σ} (hwf : (IndCtx.store s).WF) : ∀ (fuel : Nat) (h : Handle)
    (m : Std.HashMap Handle Nat), ((IndCtx.store s).viewE? h).isSome = true → h < 3 * fuel →
    Memo (depthP (IndCtx.store s)) m →
    ∃ m', Memo (depthP (IndCtx.store s)) m' ∧
      (depthGo (σ := σ) m fuel h).run s = .ok ((depthP (IndCtx.store s) h, m'), s)
  | 0, h, m, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, h, m, hvs, hlt, hm => by
    obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hvs
    have hk := kids hwf hv
    rw [depthGo.eq_2, StateT.run_bind, view_run hv, ok_bind]
    have fl := fun {c : Nat} (hc : c + 3 ≤ h) => fuel_lt hc hlt
    cases w with
    | app f a =>
      obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
      have hd : depthP (IndCtx.store s) h =
          max (depthP (IndCtx.store s) f) (depthP (IndCtx.store s) a) + 1 := by
        rw [depthP.eq_1, hv]; exact dite_eq_left ⟨lt3 hf3, lt3 ha3⟩
      dsimp only
      cases hmh : m[h]? with
      | some r => exact ⟨m, hm, by rw [hm _ _ hmh]; rfl⟩
      | none =>
        obtain ⟨m1, hm1, r1⟩ := depthGo_run hwf fuel f m hf (fl hf3) hm
        obtain ⟨m2, hm2, r2⟩ := depthGo_run hwf fuel a m1 ha (fl ha3) hm1
        refine ⟨_, hm2.ins h, ?_⟩
        simp only [StateT.run_bind, r1, r2, ok_bind, StateT.run_pure, pure_ok, hd]
    | lam f a =>
      obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
      have hd : depthP (IndCtx.store s) h =
          max (depthP (IndCtx.store s) f) (depthP (IndCtx.store s) a) + 1 := by
        rw [depthP.eq_1, hv]; exact dite_eq_left ⟨lt3 hf3, lt3 ha3⟩
      dsimp only
      cases hmh : m[h]? with
      | some r => exact ⟨m, hm, by rw [hm _ _ hmh]; rfl⟩
      | none =>
        obtain ⟨m1, hm1, r1⟩ := depthGo_run hwf fuel f m hf (fl hf3) hm
        obtain ⟨m2, hm2, r2⟩ := depthGo_run hwf fuel a m1 ha (fl ha3) hm1
        refine ⟨_, hm2.ins h, ?_⟩
        simp only [StateT.run_bind, r1, r2, ok_bind, StateT.run_pure, pure_ok, hd]
    | forallE f a =>
      obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
      have hd : depthP (IndCtx.store s) h =
          max (depthP (IndCtx.store s) f) (depthP (IndCtx.store s) a) + 1 := by
        rw [depthP.eq_1, hv]; exact dite_eq_left ⟨lt3 hf3, lt3 ha3⟩
      dsimp only
      cases hmh : m[h]? with
      | some r => exact ⟨m, hm, by rw [hm _ _ hmh]; rfl⟩
      | none =>
        obtain ⟨m1, hm1, r1⟩ := depthGo_run hwf fuel f m hf (fl hf3) hm
        obtain ⟨m2, hm2, r2⟩ := depthGo_run hwf fuel a m1 ha (fl ha3) hm1
        refine ⟨_, hm2.ins h, ?_⟩
        simp only [StateT.run_bind, r1, r2, ok_bind, StateT.run_pure, pure_ok, hd]
    | letE t v b =>
      obtain ⟨⟨ht, ht3⟩, ⟨hv', hv3⟩, ⟨hb, hb3⟩⟩ := hk
      have hd : depthP (IndCtx.store s) h = max (max (depthP (IndCtx.store s) t)
          (depthP (IndCtx.store s) v)) (depthP (IndCtx.store s) b) + 1 := by
        rw [depthP.eq_1, hv]; exact dite_eq_left ⟨lt3 ht3, lt3 hv3, lt3 hb3⟩
      dsimp only
      cases hmh : m[h]? with
      | some r => exact ⟨m, hm, by rw [hm _ _ hmh]; rfl⟩
      | none =>
        obtain ⟨m1, hm1, r1⟩ := depthGo_run hwf fuel t m ht (fl ht3) hm
        obtain ⟨m2, hm2, r2⟩ := depthGo_run hwf fuel v m1 hv' (fl hv3) hm1
        obtain ⟨m3, hm3, r3⟩ := depthGo_run hwf fuel b m2 hb (fl hb3) hm2
        refine ⟨_, hm3.ins h, ?_⟩
        simp only [StateT.run_bind, r1, r2, r3, ok_bind, StateT.run_pure, pure_ok, hd]
    | proj sn i x =>
      obtain ⟨hx, hx3⟩ := hk
      have hd : depthP (IndCtx.store s) h = depthP (IndCtx.store s) x + 1 := by
        rw [depthP.eq_1, hv]; exact dite_eq_left (lt3 hx3)
      dsimp only
      cases hmh : m[h]? with
      | some r => exact ⟨m, hm, by rw [hm _ _ hmh]; rfl⟩
      | none =>
        obtain ⟨m1, hm1, r1⟩ := depthGo_run hwf fuel x m hx (fl hx3) hm
        refine ⟨_, hm1.ins h, ?_⟩
        simp only [StateT.run_bind, r1, ok_bind, StateT.run_pure, pure_ok, hd]
    | bvar _ => exact ⟨m, hm, by rw [depthP.eq_1, hv]; rfl⟩
    | fvar _ _ => exact ⟨m, hm, by rw [depthP.eq_1, hv]; rfl⟩
    | sort _ => exact ⟨m, hm, by rw [depthP.eq_1, hv]; rfl⟩
    | const _ _ => exact ⟨m, hm, by rw [depthP.eq_1, hv]; rfl⟩
    | natLit _ => exact ⟨m, hm, by rw [depthP.eq_1, hv]; rfl⟩
    | strLit _ => exact ⟨m, hm, by rw [depthP.eq_1, hv]; rfl⟩

/-! ### `mentionsAnyGo` -/

theorem mentGo_run {s : σ} (hwf : (IndCtx.store s).WF) (names : List Handle) : ∀ (fuel : Nat)
    (h : Handle) (m : Std.HashMap Handle Bool), ((IndCtx.store s).viewE? h).isSome = true →
    h < 3 * fuel → Memo (mentP (IndCtx.store s) names) m →
    ∃ m', Memo (mentP (IndCtx.store s) names) m' ∧
      (mentionsAnyGo (σ := σ) names m fuel h).run s = .ok ((mentP (IndCtx.store s) names h, m'), s)
  | 0, h, m, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, h, m, hvs, hlt, hm => by
    obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hvs
    have hk := kids hwf hv
    rw [mentionsAnyGo.eq_2, StateT.run_bind, view_run hv, ok_bind]
    have fl := fun {c : Nat} (hc : c + 3 ≤ h) => fuel_lt hc hlt
    cases w with
    | fvar i ty =>
      obtain ⟨hty, hty3⟩ := hk
      have hd : mentP (IndCtx.store s) names h = mentP (IndCtx.store s) names ty := by
        rw [mentP.eq_1, hv]; exact dite_eq_left (lt3 hty3)
      dsimp only
      cases hmh : m[h]? with
      | some r => exact ⟨m, hm, by rw [hm _ _ hmh]; rfl⟩
      | none =>
        obtain ⟨m1, hm1, r1⟩ := mentGo_run hwf names fuel ty m hty (fl hty3) hm
        refine ⟨_, hm1.ins h, ?_⟩
        simp only [StateT.run_bind, r1, ok_bind, StateT.run_pure, pure_ok, hd]
    | app f a =>
      obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
      have hd : mentP (IndCtx.store s) names h =
          (mentP (IndCtx.store s) names f || mentP (IndCtx.store s) names a) := by
        rw [mentP.eq_1, hv]; exact dite_eq_left ⟨lt3 hf3, lt3 ha3⟩
      dsimp only
      cases hmh : m[h]? with
      | some r => exact ⟨m, hm, by rw [hm _ _ hmh]; rfl⟩
      | none =>
        obtain ⟨m1, hm1, r1⟩ := mentGo_run hwf names fuel f m hf (fl hf3) hm
        obtain ⟨m2, hm2, r2⟩ := mentGo_run hwf names fuel a m1 ha (fl ha3) hm1
        refine ⟨_, hm2.ins h, ?_⟩
        simp only [StateT.run_bind, r1, r2, ok_bind, StateT.run_pure, pure_ok, hd]
    | lam f a =>
      obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
      have hd : mentP (IndCtx.store s) names h =
          (mentP (IndCtx.store s) names f || mentP (IndCtx.store s) names a) := by
        rw [mentP.eq_1, hv]; exact dite_eq_left ⟨lt3 hf3, lt3 ha3⟩
      dsimp only
      cases hmh : m[h]? with
      | some r => exact ⟨m, hm, by rw [hm _ _ hmh]; rfl⟩
      | none =>
        obtain ⟨m1, hm1, r1⟩ := mentGo_run hwf names fuel f m hf (fl hf3) hm
        obtain ⟨m2, hm2, r2⟩ := mentGo_run hwf names fuel a m1 ha (fl ha3) hm1
        refine ⟨_, hm2.ins h, ?_⟩
        simp only [StateT.run_bind, r1, r2, ok_bind, StateT.run_pure, pure_ok, hd]
    | forallE f a =>
      obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
      have hd : mentP (IndCtx.store s) names h =
          (mentP (IndCtx.store s) names f || mentP (IndCtx.store s) names a) := by
        rw [mentP.eq_1, hv]; exact dite_eq_left ⟨lt3 hf3, lt3 ha3⟩
      dsimp only
      cases hmh : m[h]? with
      | some r => exact ⟨m, hm, by rw [hm _ _ hmh]; rfl⟩
      | none =>
        obtain ⟨m1, hm1, r1⟩ := mentGo_run hwf names fuel f m hf (fl hf3) hm
        obtain ⟨m2, hm2, r2⟩ := mentGo_run hwf names fuel a m1 ha (fl ha3) hm1
        refine ⟨_, hm2.ins h, ?_⟩
        simp only [StateT.run_bind, r1, r2, ok_bind, StateT.run_pure, pure_ok, hd]
    | letE t v b =>
      obtain ⟨⟨ht, ht3⟩, ⟨hv', hv3⟩, ⟨hb, hb3⟩⟩ := hk
      have hd : mentP (IndCtx.store s) names h = (mentP (IndCtx.store s) names t ||
          mentP (IndCtx.store s) names v || mentP (IndCtx.store s) names b) := by
        rw [mentP.eq_1, hv]; exact dite_eq_left ⟨lt3 ht3, lt3 hv3, lt3 hb3⟩
      dsimp only
      cases hmh : m[h]? with
      | some r => exact ⟨m, hm, by rw [hm _ _ hmh]; rfl⟩
      | none =>
        obtain ⟨m1, hm1, r1⟩ := mentGo_run hwf names fuel t m ht (fl ht3) hm
        obtain ⟨m2, hm2, r2⟩ := mentGo_run hwf names fuel v m1 hv' (fl hv3) hm1
        obtain ⟨m3, hm3, r3⟩ := mentGo_run hwf names fuel b m2 hb (fl hb3) hm2
        refine ⟨_, hm3.ins h, ?_⟩
        simp only [StateT.run_bind, r1, r2, r3, ok_bind, StateT.run_pure, pure_ok, hd]
    | proj sn i x =>
      obtain ⟨hx, hx3⟩ := hk
      have hd : mentP (IndCtx.store s) names h =
          (names.contains sn || mentP (IndCtx.store s) names x) := by
        rw [mentP.eq_1, hv]; exact dite_eq_left (lt3 hx3)
      dsimp only
      cases hmh : m[h]? with
      | some r => exact ⟨m, hm, by rw [hm _ _ hmh]; rfl⟩
      | none =>
        obtain ⟨m1, hm1, r1⟩ := mentGo_run hwf names fuel x m hx (fl hx3) hm
        refine ⟨_, hm1.ins h, ?_⟩
        simp only [StateT.run_bind, r1, ok_bind, StateT.run_pure, pure_ok, hd]
    | bvar _ => exact ⟨m, hm, by rw [mentP.eq_1, hv]; rfl⟩
    | sort _ => exact ⟨m, hm, by rw [mentP.eq_1, hv]; rfl⟩
    | const _ _ => exact ⟨m, hm, by rw [mentP.eq_1, hv]; rfl⟩
    | natLit _ => exact ⟨m, hm, by rw [mentP.eq_1, hv]; rfl⟩
    | strLit _ => exact ⟨m, hm, by rw [mentP.eq_1, hv]; rfl⟩

/-! ### `nestOccGo` -/

theorem noccGo_run {s : σ} (hwf : (IndCtx.store s).WF) (names : List Handle) (lo hi : Nat) :
    ∀ (fuel : Nat) (h : Handle) (m : Std.HashMap Handle Bool),
    ((IndCtx.store s).viewE? h).isSome = true → h < 3 * fuel →
    Memo (noccP (IndCtx.store s) names lo hi) m →
    ∃ m', Memo (noccP (IndCtx.store s) names lo hi) m' ∧
      (nestOccGo (σ := σ) names lo hi m fuel h).run s =
        .ok ((noccP (IndCtx.store s) names lo hi h, m'), s)
  | 0, h, m, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, h, m, hvs, hlt, hm => by
    obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hvs
    have hk := kids hwf hv
    rw [nestOccGo.eq_2, StateT.run_bind, view_run hv, ok_bind]
    have fl := fun {c : Nat} (hc : c + 3 ≤ h) => fuel_lt hc hlt
    cases w with
    | app f a =>
      obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
      have hd : noccP (IndCtx.store s) names lo hi h =
          (noccP (IndCtx.store s) names lo hi f || noccP (IndCtx.store s) names lo hi a) := by
        rw [noccP.eq_1, hv]; exact dite_eq_left ⟨lt3 hf3, lt3 ha3⟩
      dsimp only
      cases hmh : m[h]? with
      | some r => exact ⟨m, hm, by rw [hm _ _ hmh]; rfl⟩
      | none =>
        obtain ⟨m1, hm1, r1⟩ := noccGo_run hwf names lo hi fuel f m hf (fl hf3) hm
        cases hb1 : noccP (IndCtx.store s) names lo hi f with
        | true =>
          refine ⟨_, hm1.ins h, ?_⟩
          simp only [StateT.run_bind, r1, hb1, ok_bind, ite_true, StateT.run_pure, pure_ok, hd,
            Bool.true_or]
        | false =>
          obtain ⟨m2, hm2, r2⟩ := noccGo_run hwf names lo hi fuel a m1 ha (fl ha3) hm1
          refine ⟨_, hm2.ins h, ?_⟩
          simp only [StateT.run_bind, r1, r2, hb1, ok_bind, Bool.false_eq_true, ite_false,
            StateT.run_pure, pure_ok, hd, Bool.false_or]
    | lam f a =>
      obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
      have hd : noccP (IndCtx.store s) names lo hi h =
          (noccP (IndCtx.store s) names lo hi f || noccP (IndCtx.store s) names lo hi a) := by
        rw [noccP.eq_1, hv]; exact dite_eq_left ⟨lt3 hf3, lt3 ha3⟩
      dsimp only
      cases hmh : m[h]? with
      | some r => exact ⟨m, hm, by rw [hm _ _ hmh]; rfl⟩
      | none =>
        obtain ⟨m1, hm1, r1⟩ := noccGo_run hwf names lo hi fuel f m hf (fl hf3) hm
        cases hb1 : noccP (IndCtx.store s) names lo hi f with
        | true =>
          refine ⟨_, hm1.ins h, ?_⟩
          simp only [StateT.run_bind, r1, hb1, ok_bind, ite_true, StateT.run_pure, pure_ok, hd,
            Bool.true_or]
        | false =>
          obtain ⟨m2, hm2, r2⟩ := noccGo_run hwf names lo hi fuel a m1 ha (fl ha3) hm1
          refine ⟨_, hm2.ins h, ?_⟩
          simp only [StateT.run_bind, r1, r2, hb1, ok_bind, Bool.false_eq_true, ite_false,
            StateT.run_pure, pure_ok, hd, Bool.false_or]
    | forallE f a =>
      obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
      have hd : noccP (IndCtx.store s) names lo hi h =
          (noccP (IndCtx.store s) names lo hi f || noccP (IndCtx.store s) names lo hi a) := by
        rw [noccP.eq_1, hv]; exact dite_eq_left ⟨lt3 hf3, lt3 ha3⟩
      dsimp only
      cases hmh : m[h]? with
      | some r => exact ⟨m, hm, by rw [hm _ _ hmh]; rfl⟩
      | none =>
        obtain ⟨m1, hm1, r1⟩ := noccGo_run hwf names lo hi fuel f m hf (fl hf3) hm
        cases hb1 : noccP (IndCtx.store s) names lo hi f with
        | true =>
          refine ⟨_, hm1.ins h, ?_⟩
          simp only [StateT.run_bind, r1, hb1, ok_bind, ite_true, StateT.run_pure, pure_ok, hd,
            Bool.true_or]
        | false =>
          obtain ⟨m2, hm2, r2⟩ := noccGo_run hwf names lo hi fuel a m1 ha (fl ha3) hm1
          refine ⟨_, hm2.ins h, ?_⟩
          simp only [StateT.run_bind, r1, r2, hb1, ok_bind, Bool.false_eq_true, ite_false,
            StateT.run_pure, pure_ok, hd, Bool.false_or]
    | letE t v b =>
      obtain ⟨⟨ht, ht3⟩, ⟨hv', hv3⟩, ⟨hb, hb3⟩⟩ := hk
      have hd : noccP (IndCtx.store s) names lo hi h = (noccP (IndCtx.store s) names lo hi t ||
          noccP (IndCtx.store s) names lo hi v || noccP (IndCtx.store s) names lo hi b) := by
        rw [noccP.eq_1, hv]; exact dite_eq_left ⟨lt3 ht3, lt3 hv3, lt3 hb3⟩
      dsimp only
      cases hmh : m[h]? with
      | some r => exact ⟨m, hm, by rw [hm _ _ hmh]; rfl⟩
      | none =>
        obtain ⟨m1, hm1, r1⟩ := noccGo_run hwf names lo hi fuel t m ht (fl ht3) hm
        cases hb1 : noccP (IndCtx.store s) names lo hi t with
        | true =>
          refine ⟨_, hm1.ins h, ?_⟩
          simp only [StateT.run_bind, r1, hb1, ok_bind, ite_true, StateT.run_pure, pure_ok, hd,
            Bool.true_or]
        | false =>
          obtain ⟨m2, hm2, r2⟩ := noccGo_run hwf names lo hi fuel v m1 hv' (fl hv3) hm1
          cases hb2 : noccP (IndCtx.store s) names lo hi v with
          | true =>
            refine ⟨_, hm2.ins h, ?_⟩
            simp only [StateT.run_bind, r1, r2, hb1, hb2, ok_bind, Bool.false_eq_true, ite_false,
              ite_true, StateT.run_pure, pure_ok, hd, Bool.false_or, Bool.true_or]
          | false =>
            obtain ⟨m3, hm3, r3⟩ := noccGo_run hwf names lo hi fuel b m2 hb (fl hb3) hm2
            refine ⟨_, hm3.ins h, ?_⟩
            simp only [StateT.run_bind, r1, r2, r3, hb1, hb2, ok_bind, Bool.false_eq_true,
              ite_false, StateT.run_pure, pure_ok, hd, Bool.false_or]
    | proj sn i x =>
      obtain ⟨hx, hx3⟩ := hk
      have hd : noccP (IndCtx.store s) names lo hi h = noccP (IndCtx.store s) names lo hi x := by
        rw [noccP.eq_1, hv]; exact dite_eq_left (lt3 hx3)
      dsimp only
      cases hmh : m[h]? with
      | some r => exact ⟨m, hm, by rw [hm _ _ hmh]; rfl⟩
      | none =>
        obtain ⟨m1, hm1, r1⟩ := noccGo_run hwf names lo hi fuel x m hx (fl hx3) hm
        refine ⟨_, hm1.ins h, ?_⟩
        simp only [StateT.run_bind, r1, ok_bind, StateT.run_pure, pure_ok, hd]
    | bvar _ => exact ⟨m, hm, by rw [noccP.eq_1, hv]; rfl⟩
    | fvar _ _ => exact ⟨m, hm, by rw [noccP.eq_1, hv]; rfl⟩
    | sort _ => exact ⟨m, hm, by rw [noccP.eq_1, hv]; rfl⟩
    | const _ _ => exact ⟨m, hm, by rw [noccP.eq_1, hv]; rfl⟩
    | natLit _ => exact ⟨m, hm, by rw [noccP.eq_1, hv]; rfl⟩
    | strLit _ => exact ⟨m, hm, by rw [noccP.eq_1, hv]; rfl⟩

end WalkPureAux

open WalkPureAux in
/-- **The depth bound**: below the handle (so the machine's 32-bit depth and its `+ 1` are exact). -/
theorem depthP_le {st : Store} (hwf : st.WF) {h : Handle} (he : (st.viewE? h).isSome) : depthP st h ≤ h := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp he
    have hk := kids hwf hv
    have h1 := one_le hwf hv
    cases w with
    | app f a =>
      obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
      rw [depthP.eq_1, hv]; dsimp only; rw [dite_eq_left ⟨lt3 hf3, lt3 ha3⟩]
      exact le2 (ih f (lt3 hf3) hf) (ih a (lt3 ha3) ha) hf3 ha3
    | lam f a =>
      obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
      rw [depthP.eq_1, hv]; dsimp only; rw [dite_eq_left ⟨lt3 hf3, lt3 ha3⟩]
      exact le2 (ih f (lt3 hf3) hf) (ih a (lt3 ha3) ha) hf3 ha3
    | forallE f a =>
      obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
      rw [depthP.eq_1, hv]; dsimp only; rw [dite_eq_left ⟨lt3 hf3, lt3 ha3⟩]
      exact le2 (ih f (lt3 hf3) hf) (ih a (lt3 ha3) ha) hf3 ha3
    | letE t v b =>
      obtain ⟨⟨ht, ht3⟩, ⟨hv', hv3⟩, ⟨hb, hb3⟩⟩ := hk
      rw [depthP.eq_1, hv]; dsimp only; rw [dite_eq_left ⟨lt3 ht3, lt3 hv3, lt3 hb3⟩]
      exact le3 (ih t (lt3 ht3) ht) (ih v (lt3 hv3) hv') (ih b (lt3 hb3) hb) ht3 hv3 hb3
    | proj sn i x =>
      obtain ⟨hx, hx3⟩ := hk
      rw [depthP.eq_1, hv]; dsimp only; rw [dite_eq_left (lt3 hx3)]
      exact le1 (ih x (lt3 hx3) hx) hx3
    | bvar _ => rw [depthP.eq_1, hv]; exact h1
    | fvar _ _ => rw [depthP.eq_1, hv]; exact h1
    | sort _ => rw [depthP.eq_1, hv]; exact h1
    | const _ _ => rw [depthP.eq_1, hv]; exact h1
    | natLit _ => rw [depthP.eq_1, hv]; exact h1
    | strLit _ => rw [depthP.eq_1, hv]; exact h1

/-- **`depth` (M4b) is the memo-free depth**, its state unchanged. -/
theorem depth_run {s : σ} (hwf : (IndCtx.store s).WF) {e : Handle} (he : ((IndCtx.store s).viewE? e).isSome)
    (h32 : e < 2 ^ 32) : (depth (σ := σ) e).run s = .ok (depthP (IndCtx.store s) e, s) := by
  obtain ⟨m', -, r⟩ := WalkPureAux.depthGo_run (σ := σ) hwf coreWalkFuel e ∅ he
    (WalkPureAux.lt_fuel h32) (WalkPureAux.memo_empty _)
  simp only [ConLecheX86.Model.Ind.depth, StateT.run_bind, r, WalkPureAux.ok_bind, StateT.run_pure, WalkPureAux.pure_ok]

/-- **`whnfWalkFuel` (M4b) is the memo-free depth + `fuelSlack`**, its state unchanged. -/
theorem whnfWalkFuel_run {s : σ} (hwf : (IndCtx.store s).WF) {e : Handle}
    (he : ((IndCtx.store s).viewE? e).isSome) (h32 : e < 2 ^ 32) :
    (whnfWalkFuel (σ := σ) e).run s = .ok (depthP (IndCtx.store s) e + Ind.fuelSlack, s) := by
  simp only [ConLecheX86.Model.Ind.whnfWalkFuel, StateT.run_bind, depth_run hwf he h32, WalkPureAux.ok_bind, StateT.run_pure,
    WalkPureAux.pure_ok]

/-- **`mentionsAnyConst` (M4b) is the memo-free `mentP`**, its state unchanged. -/
theorem mentionsAnyConst_run {s : σ} (hwf : (IndCtx.store s).WF) (names : List Handle) {e : Handle}
    (he : ((IndCtx.store s).viewE? e).isSome) (h32 : e < 2 ^ 32) :
    (mentionsAnyConst (σ := σ) names e).run s = .ok (mentP (IndCtx.store s) names e, s) := by
  obtain ⟨m', -, r⟩ := WalkPureAux.mentGo_run (σ := σ) hwf names coreWalkFuel e ∅ he
    (WalkPureAux.lt_fuel h32) (WalkPureAux.memo_empty _)
  simp only [ConLecheX86.Model.Ind.mentionsAnyConst, StateT.run_bind, r, WalkPureAux.ok_bind, StateT.run_pure,
    WalkPureAux.pure_ok]

/-- **`nestOcc` (M4b) is the memo-free `noccP`**, its state unchanged. -/
theorem nestOcc_run {s : σ} (hwf : (IndCtx.store s).WF) (names : List Handle) (lo hi : Nat) {e : Handle}
    (he : ((IndCtx.store s).viewE? e).isSome) (h32 : e < 2 ^ 32) :
    (nestOcc (σ := σ) names lo hi e).run s = .ok (noccP (IndCtx.store s) names lo hi e, s) := by
  obtain ⟨m', -, r⟩ := WalkPureAux.noccGo_run (σ := σ) hwf names lo hi coreWalkFuel e ∅ he
    (WalkPureAux.lt_fuel h32) (WalkPureAux.memo_empty _)
  simp only [ConLecheX86.Model.Ind.nestOcc, StateT.run_bind, r, WalkPureAux.ok_bind, StateT.run_pure, WalkPureAux.pure_ok]

end ConLecheX86.Prove.F11
