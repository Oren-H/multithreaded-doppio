module

public import ConLecheX86.Hand.Link.RoundBudget
public import ConLecheX86.Hand.Link.UnitPair
import all ConLecheX86.Names.RenDeep

public section

namespace ConLecheX86.Link

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Link.Kept ConLecheX86.Link.RoundBudget ConLecheX86.Names

/-- **The term `E` is answered within con-leche's budget, by count**; `Q` holds of every term it leans on. -/
@[expose] def Counted (Q : Expr → Prop) (env : Env) (eager : Bool) (st : Store) (E : Expr) : Prop :=
  ∃ n, (∀ d, Expr.wscopedB d E = true → Rounds .verified eager env d E n) ∧ NoGap .verified eager env (StandsU st Q) n

theorem Counted.mono {Q Q' : Expr → Prop} (hQ : ∀ E, Q E → Q' E) {env : Env} {eager : Bool} {st : Store} {E : Expr} (h : Counted Q env eager st E) :
    Counted Q' env eager st E :=
  let ⟨n, h1, h2⟩ := h
  ⟨n, h1, h2.mono fun _ _ hE => hE.mono (hQ _)⟩

/-- A store in which every term still stands keeps it. -/
theorem Counted.of_dec {Q : Expr → Prop} {env : Env} {eager : Bool} {st st' : Store}
    (hd : ∀ G h E, (st.withCtx G).decodeE h = some E → (st'.withCtx G).decodeE h = some E) {E : Expr} (h : Counted Q env eager st E) : Counted Q env eager st' E :=
  let ⟨n, h1, h2⟩ := h
  ⟨n, h1, h2.mono fun _ _ hE => ⟨hE.1.imp fun G h => hd G _ _ h, hE.2⟩⟩

/-- A larger store keeps it. -/
theorem Counted.ext {Q : Expr → Prop} {env : Env} {eager : Bool} {st st' : Store} (hx : Store.Ext st st') {E : Expr} (h : Counted Q env eager st E) :
    Counted Q env eager st' E := h.of_dec fun G _ _ => decodeE_ext (hx.withCtx G)

/-! ## The variables that are open -/

/-- **A least number of rounds does not see which variables are open**: one node, read in two contexts. -/
theorem rounds_names {mode : CheckMode} {eager : Bool} {env : Env} (henv : EnvWF env) {st : Store} (hwf : st.WF) {G G' : List Handle} {h : Handle} {E E' : Expr}
    (hd : (st.withCtx G).decodeE h = some E) (hd' : (st.withCtx G').decodeE h = some E') {d d' : Nat} (hw : Expr.WScoped d E) (hw' : Expr.WScoped d' E')
    {n : Nat} (hr : Rounds mode eager env d E n) : Rounds mode eager env d' E' n := by
  obtain ⟨t, ht, rfl⟩ := decodeE_names hwf hd
  obtain ⟨t', ht', rfl⟩ := decodeE_names hwf hd'
  obtain rfl := Option.some.inj (ht.symm.trans ht')
  have h₁ : Apart (phi G) (Occ t) := phi_apart G _
  have h₂ : Apart (phi G') (Occ t) := phi_apart G' _
  have he : ren (fun k => phi G' (back (phi G) (Occ t) k)) (ren (phi G) t) = ren (phi G') t := across h₁
  have hap : Apart (fun k => phi G' (back (phi G) (Occ t) k)) (Occ (ren (phi G) t)) := across_apart h₁ h₂
  have hwr : Expr.WScoped d' (ren (fun k => phi G' (back (phi G) (Occ t) k)) (ren (phi G) t)) := by rw [he]; exact hw'
  have hg := widen_good (d := d) (dr := d') hap fun i hi _ => occ_low hwr i hi
  have hrw := ren_widen (dr := d') (P := Occ (ren (phi G) t)) (ρ := fun k => phi G' (back (phi G) (Occ t) k)) (fun _ h => h) hw
  have hwu : Expr.WScoped (d' + d) (ren (phi G') t) := hw'.mono (Nat.le_add_right d' d)
  refine rounds_depth henv hwu hw' ((rounds_congr fun m => ?_).mp hr)
  have hl := whnfLoop_ren henv (renClaims (mode := mode) henv eager) m hg (e := ren (phi G) t) ⟨hw, by rw [hrw, he]; exact hwu⟩
  rw [hrw, he] at hl
  rw [show loopAt mode eager env m (d' + d) (ren (phi G') t) = _ from hl]; exact ok_map.symm

/-- **It holds whatever variables are open**: the term's node `i`, read in two contexts. -/
theorem Counted.names {Q : Expr → Prop} {env : Env} (henv : EnvWF env) {eager : Bool} {st : Store} (hwf : st.WF) {G G' : List Handle} {i : Handle} {E E' : Expr}
    (h : Counted Q env eager st E) (hE : (st.withCtx G).decodeE i = some E) (hE' : (st.withCtx G').decodeE i = some E') {d : Nat} (hw : Expr.WScoped d E) :
    Counted Q env eager st E' :=
  let ⟨n, h1, h2⟩ := h
  ⟨n, fun _ hd => rounds_names henv hwf hE hE' hw (Expr.WScoped.of_wscopedB hd) (h1 d hw.to_wscopedB), h2⟩

/-! ## A larger environment -/

/-- The loop answers with the same rounds in an extension, on a resolving term. -/
theorem loop_env {P T : Env} (hx : EnvExtT P T) {eager : Bool} (n : Nat) {d : Nat} {E : Expr} (hE : ResT P E) :
    loopAt .verified eager T n d E = loopAt .verified eager P n d E :=
  (ExtT.whnfLoop_rel (knot_extT .verified hx eager) d hx n hE).1

theorem rounds_env {P T : Env} (hx : EnvExtT P T) {eager : Bool} {d : Nat} {E : Expr} (hE : ResT P E) {n : Nat} :
    Rounds .verified eager T d E n ↔ Rounds .verified eager P d E n := rounds_congr fun m => by rw [loop_env hx m hE]

/-- **A larger environment keeps it**: from the computing environment `env` to `env'`, both over the prefix `P` that resolves the terms. -/
theorem Counted.kept {P env env' : Env} {eager : Bool} {st : Store} {E : Expr} (hE : ResT P E) (h₁ : EnvExtT P env) (h₂ : EnvExtT P env')
    (h : Counted (ResT P) env eager st E) : Counted (ResT P) env' eager st E :=
  let ⟨n, h1, h2⟩ := h
  ⟨n, fun d hd => (rounds_env h₂ hE).mpr ((rounds_env h₁ hE).mp (h1 d hd)), fun y hy1 hy2 =>
    let ⟨a, F, d, m, hw, hs, hr, h3⟩ := h2 y hy1 hy2
    ⟨a, F, d, m, hw, hs, (rounds_env h₂ hw.2).mpr ((rounds_env h₁ hw.2).mp hr), h3⟩⟩

/-! ## The bound -/

/-- **A counted term's least number is inside con-leche's own budget.** -/
theorem Counted.le_fuel {Q : Expr → Prop} {env : Env} (henv : EnvWF env) {eager : Bool} {st : Store} (hwf : st.WF) {E : Expr} (h : Counted Q env eager st E)
    {d : Nat} (hd : Expr.wscopedB d E = true) : ∃ n, Rounds .verified eager env d E n ∧ n ≤ whnfLoopFuel := by
  obtain ⟨n, h1, h2⟩ := h
  refine ⟨n, h1 d hd, ?_⟩
  have h4 : n ≤ ownRounds + hitRounds * 2 ^ 32 :=
    h2.le (fun a E E' d d' k k' ⟨⟨G, h⟩, _⟩ ⟨⟨G', h'⟩, _⟩ hw hw' hr hr' => (rounds_names henv hwf h h' hw hw' hr).unique hr') fun a E ⟨⟨G, h⟩, _⟩ => stands_lt hwf (G := G) h
  have h5 : whnfLoopFuel = 4611686018427387904 := by unfold whnfLoopFuel; rfl
  rw [h5]; rw [ownRounds_eq] at h4; unfold hitRounds at h4; omega

/-- **What the loop answers for a counted term at any budget is con-leche's own answer.** -/
theorem Counted.whnf {Q : Expr → Prop} {env : Env} (henv : EnvWF env) {eager : Bool} {st : Store} (hwf : st.WF) {E w : Expr} (h : Counted Q env eager st E)
    {d m : Nat} (hd : Expr.wscopedB d E = true) (hw : loopAt .verified eager env m d E = .ok w) : loopAt .verified eager env whnfLoopFuel d E = .ok w :=
  let ⟨_, hr, hn⟩ := h.le_fuel henv hwf hd
  hr.whnf hn hw

/-! ## How a term comes to be counted -/

/-- **Its own run was short.** -/
theorem Counted.of_run {Q : Expr → Prop} {env : Env} (henv : EnvWF env) {eager : Bool} {st : Store} {E w : Expr} {d m : Nat} (hs : Expr.WScoped d E)
    (hw : loopAt .verified eager env m d E = .ok w) (hm : m ≤ ownRounds) : Counted Q env eager st E := by
  obtain ⟨n, hn, hr⟩ := rounds_of_ok hw
  exact ⟨n, fun d' hd' => rounds_depth henv hs (Expr.WScoped.of_wscopedB hd') hr, .own (Nat.le_trans hn hm)⟩

/-- **It is answered through a counted term `F`** with at most `hitRounds` rounds more. -/
theorem Counted.hit {Q : Expr → Prop} {env : Env} (henv : EnvWF env) {eager : Bool} {st : Store} {E F : Expr} {d k : Nat} (hE : Expr.WScoped d E) (hF : Expr.WScoped d F)
    (hk : k ≤ hitRounds) (h : Counted Q env eager st F) (hup : ∀ n w, loopAt .verified eager env n d F = .ok w → loopAt .verified eager env (n + k) d E = .ok w)
    {i : Handle} (hi : StandsU st Q i E) : Counted Q env eager st E := by
  obtain ⟨n, h1, h2⟩ := h
  obtain ⟨w, hw⟩ := (h1 d hF.to_wscopedB).1
  obtain ⟨m, hm, hr⟩ := rounds_of_ok (hup n w hw)
  exact ⟨m, fun d' hd' => rounds_depth henv hE (Expr.WScoped.of_wscopedB hd') hr, h2.hit hi hE hr (by omega)⟩

end ConLecheX86.Link
