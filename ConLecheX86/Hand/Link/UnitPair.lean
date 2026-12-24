module

public import ConLecheX86.Hand.Link.UnitBudget
public import ConLecheX86.M2.ExtKeep
public import ConLecheX86.M1.LinkBase
public import ConLecheX86.M3k.ContextRen
import all ConLecheX86.Names.RenDeep

public section

namespace ConLecheX86.Link

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Link.Kept ConLecheX86.Link.UnitBudget ConLecheX86.Names

/-- The terms that stand in the store, with any variables open, and have the property `Q`. -/
@[expose] def StandsU (st : Store) (Q : Expr → Prop) (h : Nat) (E : Expr) : Prop := (∃ G, (st.withCtx G).decodeE h = some E) ∧ Q E

theorem StandsU.here {st : Store} {Q : Expr → Prop} {h : Handle} {E : Expr} (hd : st.decodeE h = some E) (hQ : Q E) : StandsU st Q h E := ⟨⟨st.ctx, hd⟩, hQ⟩

theorem StandsU.ext {st st' : Store} (hx : Store.Ext st st') {Q : Expr → Prop} {h : Nat} {E : Expr} (hs : StandsU st Q h E) : StandsU st' Q h E :=
  let ⟨⟨G, hd⟩, hQ⟩ := hs
  ⟨⟨G, decodeE_ext (hx.withCtx G) hd⟩, hQ⟩

theorem StandsU.mono {st : Store} {Q Q' : Expr → Prop} {h : Nat} {E : Expr} (hQ : Q E → Q' E) (hs : StandsU st Q h E) : StandsU st Q' h E := ⟨hs.1, hQ hs.2⟩

/-- **A least budget does not see which variables are open**: one node, read in two contexts. -/
theorem ansAt_names {mode : CheckMode} {eager : Bool} {env : Env} (henv : EnvWF env) {st : Store} (hwf : st.WF) {G G' : List Handle} {h : Handle} {E E' : Expr}
    (hd : (st.withCtx G).decodeE h = some E) (hd' : (st.withCtx G').decodeE h = some E') {d d' : Nat} (hw : Expr.WScoped d E) (hw' : Expr.WScoped d' E')
    {o : Option Nat} (ha : AnsAt mode eager env d E o) : AnsAt mode eager env d' E' o := by
  obtain ⟨n, hn, rfl⟩ := decodeE_names hwf hd
  obtain ⟨n', hn', rfl⟩ := decodeE_names hwf hd'
  obtain rfl := Option.some.inj (hn.symm.trans hn')
  have h₁ : Apart (phi G) (Occ n) := phi_apart G _
  have h₂ : Apart (phi G') (Occ n) := phi_apart G' _
  have he : ren (fun k => phi G' (back (phi G) (Occ n) k)) (ren (phi G) n) = ren (phi G') n := across h₁
  have hap : Apart (fun k => phi G' (back (phi G) (Occ n) k)) (Occ (ren (phi G) n)) := across_apart h₁ h₂
  have hwr : Expr.WScoped d' (ren (fun k => phi G' (back (phi G) (Occ n) k)) (ren (phi G) n)) := by rw [he]; exact hw'
  have hg := widen_good (d := d) (dr := d') hap fun i hi _ => occ_low hwr i hi
  have hr := ren_widen (dr := d') (P := Occ (ren (phi G) n)) (ρ := fun k => phi G' (back (phi G) (Occ n) k)) (fun _ h => h) hw
  have hwu : Expr.WScoped (d' + d) (ren (phi G') n) := hw'.mono (Nat.le_add_right d' d)
  refine ansAt_depth henv hwu hw' fun g => ?_
  have hl := unitLikeLoop_ren henv (renClaims (mode := mode) henv eager) g d (d' + d) hg (T := ren (phi G) n)
    ⟨hw, by rw [hr, he]; exact hwu⟩
  rw [hr, he] at hl
  rw [hl]; exact ha g

/-- **A kept answer `r` of the unit-like test for the type `T`**; `Q` holds of every term it leans on. -/
@[expose] def UnitAns (Q : Expr → Prop) (env : Env) (eager : Bool) (st : Store) (T : Expr) (r : Bool) : Prop :=
  ∃ o : Option Nat, r = o.isSome ∧ (∀ d, Expr.wscopedB d T = true → AnsAt .verified eager env d T o) ∧
    ∀ m, o = some m → Dense .verified eager env (StandsU st Q) m

theorem UnitAns.mono {Q Q' : Expr → Prop} (hQ : ∀ E, Q E → Q' E) {env : Env} {eager : Bool} {st : Store} {T : Expr} {r : Bool}
    (h : UnitAns Q env eager st T r) : UnitAns Q' env eager st T r :=
  let ⟨o, h1, h2, h3⟩ := h
  ⟨o, h1, h2, fun m hm => (h3 m hm).mono fun _ E hE => ⟨hE.1, hQ E hE.2⟩⟩

/-- A store in which every term still stands keeps it. -/
theorem UnitAns.of_dec {Q : Expr → Prop} {env : Env} {eager : Bool} {st st' : Store}
    (hd : ∀ G h E, (st.withCtx G).decodeE h = some E → (st'.withCtx G).decodeE h = some E)
    {T : Expr} {r : Bool} (h : UnitAns Q env eager st T r) : UnitAns Q env eager st' T r :=
  let ⟨o, h1, h2, h3⟩ := h
  ⟨o, h1, h2, fun m hm => (h3 m hm).mono fun _ _ hE => ⟨hE.1.imp fun G h => hd G _ _ h, hE.2⟩⟩

/-- A larger store keeps it. -/
theorem UnitAns.ext {Q : Expr → Prop} {env : Env} {eager : Bool} {st st' : Store} (hx : Store.Ext st st') {T : Expr} {r : Bool}
    (h : UnitAns Q env eager st T r) : UnitAns Q env eager st' T r := h.of_dec fun G _ _ => decodeE_ext (hx.withCtx G)

/-- **It holds whatever variables are open**: the type's node `i`, read in two contexts. -/
theorem UnitAns.names {Q : Expr → Prop} {env : Env} (henv : EnvWF env) {eager : Bool} {st : Store} (hwf : st.WF) {G G' : List Handle} {i : Handle} {T T' : Expr} {r : Bool}
    (h : UnitAns Q env eager st T r) (hT : (st.withCtx G).decodeE i = some T) (hT' : (st.withCtx G').decodeE i = some T') {d : Nat} (hw : Expr.WScoped d T) :
    UnitAns Q env eager st T' r :=
  let ⟨o, h1, h2, h3⟩ := h
  ⟨o, h1, fun _ hd => ansAt_names henv hwf hT hT' hw (Expr.WScoped.of_wscopedB hd) (h2 d hw.to_wscopedB), h3⟩

/-- The test gives the same answers in an extension, on a resolving term. -/
theorem ansAt_env {P T : Env} (hx : EnvExtT P T) {eager : Bool} {d : Nat} {E : Expr} (hE : ResT P E) {o : Option Nat} :
    AnsAt .verified eager T d E o ↔ AnsAt .verified eager P d E o := by
  have h : ∀ g, unitLikeLoop (pureFns .verified eager T) T g d E = unitLikeLoop (pureFns .verified eager P) P g d E := fun g =>
    (ExtT.unitLikeLoop_rel (knot_extT .verified hx eager) hx g d hE).1
  exact ⟨fun h' g => by rw [← h g]; exact h' g, fun h' g => by rw [h g]; exact h' g⟩

/-- **A larger environment keeps it**: from the computing environment `env` to `env'`, both over the prefix `P` that resolves the terms. -/
theorem UnitAns.kept {P env env' : Env} {eager : Bool} {st : Store} {T : Expr} {r : Bool} (hT : ResT P T) (h₁ : EnvExtT P env) (h₂ : EnvExtT P env')
    (h : UnitAns (ResT P) env eager st T r) : UnitAns (ResT P) env' eager st T r :=
  let ⟨o, h1, h2, h3⟩ := h
  ⟨o, h1, fun d hd => (ansAt_env h₂ hT).mpr ((ansAt_env h₁ hT).mp (h2 d hd)), fun m hm k hk1 hk2 =>
    let ⟨a, E, d, hw, hs, ha⟩ := h3 m hm k hk1 hk2
    ⟨a, E, d, hw, hs, (ansAt_env h₂ hw.2).mpr ((ansAt_env h₁ hw.2).mp ha)⟩⟩

/-- A node that decodes stands below `2^32`. -/
theorem stands_lt {st : Store} (hwf : st.WF) {G : List Handle} {h : Handle} {E : Expr} (hd : (st.withCtx G).decodeE h = some E) : h < 2 ^ 32 := by
  obtain ⟨ent, he⟩ : ∃ ent, st.nodes[h]? = some ent := by
    cases hn : st.nodes[h]? with
    | some ent => exact ⟨ent, rfl⟩
    | none =>
      have hv : (st.withCtx G).viewE? h = none := by
        have h0 : (st.withCtx G).nodes[h]? = none := hn
        simp [Store.viewE?, Store.node?, h0]
      rw [Store.decodeE.eq_def, hv] at hd
      exact nomatch hd
  have h1 := (hwf.span h ent he).2
  have h2 := Node.words_pos ent.node
  have h3 := hwf.top_le
  have h4 := hwf.cap_le
  simp only [Handle] at h1 ⊢
  omega

/-- **A kept answer is con-leche's at con-leche's own budget.** -/
theorem UnitAns.at_fuel {Q : Expr → Prop} {env : Env} (henv : EnvWF env) {eager : Bool} {st : Store} (hwf : st.WF) {T : Expr} {r : Bool}
    (h : UnitAns Q env eager st T r) {d : Nat} (hd : Expr.wscopedB d T = true) :
    unitLikeLoop (pureFns .verified eager env) env unitLikeFuel d T = .ok r := by
  obtain ⟨o, rfl, h2, h3⟩ := h
  refine (h2 d hd).full fun m hm => ?_
  have h4 : m ≤ 2 ^ 32 := (h3 m hm).le (fun a E E' d d' k k' ⟨⟨G, h⟩, _⟩ ⟨⟨G', h'⟩, _⟩ hw hw' ha ha' => (ansAt_names henv hwf h h' hw hw' ha).unique ha')
    fun a E ⟨⟨G, h⟩, _⟩ => stands_lt hwf (G := G) h
  have h5 : unitLikeFuel = 4611686018427387904 := by unfold unitLikeFuel; rfl
  rw [h5]; omega

end ConLecheX86.Link
