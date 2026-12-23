import ConLecheX86.Prove.F11.Drv.PassCtorFieldBound
import ConLecheX86.Prove.F11.Blk.ReadBlockModel
import ConLecheX86.Prove.F11.G4.P4BlockModel

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Drv.ClsCtor

open ConLecheX86.Prove.F11.Blk.RbCut.RbmAux (bind_ok bind_run pure_ok tagOf_fwd getAppFn_fwd stripPis_fwd)
open ConLecheX86.Prove.F11.G4.P4.BlockModel (Ok ok_bind ok_bind' ok_pure ok_fail ok_failDanglingE ok_mono)

variable {σ : Type} [IndCtx σ]

/-! ## 0. Small run facts -/

omit [IndCtx σ] in
/-- A `fail` never returns. -/
theorem fail_ok {α : Type} {e : CheckError} {a : α} {u u' : σ}
    (h : (fail e : AM σ α) u = .ok (a, u')) : False := by
  rw [show (fail e : AM σ α) u = .error e.exit from rfl] at h
  exact nomatch h

omit [IndCtx σ] in
/-- `failDanglingE` is a `fail`. -/
theorem failDanglingE_ok {α : Type} {a : α} {u u' : σ}
    (h : (failDanglingE : AM σ α) u = .ok (a, u')) : False := fail_ok h

/-- `Ok` of an `if`, by its two branches. Unlike the `split` tactic this goes through a `have` of the do
block (`letFun`), which is how `targetMajorOf`'s `let ds := …` and `let pf := …` elaborate. -/
theorem ok_ite {α : Type} {c : Prop} [Decidable c] {a b : AM σ α} {Q : α → Prop}
    (ha : c → Ok a Q) (hb : ¬c → Ok b Q) : Ok (if c then a else b) Q := by
  by_cases h : c
  · rw [if_pos h]; exact ha h
  · rw [if_neg h]; exact hb h

/-- A bind whose first step is a `fail` never returns, so it satisfies anything (the `else` branches of the
do block's join points). -/
theorem ok_fail_bind {α β : Type} {e : CheckError} {f : α → AM σ β} {Q : β → Prop} :
    Ok ((fail e : AM σ α) >>= f) Q :=
  ok_bind (P := fun _ => False) (fun u v u' h => fail_ok h) (fun a ha => absurd ha not_false)

/-- **The environment lookup reads the store**: its answer is `findV` at the state's store, the state kept. -/
theorem find?_run (fe : EnvV) (n : Handle) (u : σ) :
    (fe.find? n : AM σ (Option CInfoH)) u = .ok (EnvV.findV (IndCtx.store u) fe n, u) := rfl

/-- **`viewConst` reads the store**: the node view at the state's store, the state kept. -/
theorem viewConst_run (h : Handle) (u : σ) :
    (viewConst h : AM σ (Option (Handle × Handle))) u =
      .ok (match (IndCtx.store u).viewE? h with
            | some (.const n us) => some (n, us)
            | _ => none, u) := by
  show (match (IndCtx.store u).viewE? h with
    | some (.const n us) => Pure.pure (some (n, us))
    | _ => Pure.pure none : AM σ (Option (Handle × Handle))) u = _
  rcases (IndCtx.store u).viewE? h with _ | v
  · rfl
  · cases v <;> rfl

theorem viewConst_keep {h : Handle} {o : Option (Handle × Handle)} {u u' : σ}
    (hr : (viewConst h : AM σ (Option (Handle × Handle))) u = .ok (o, u')) : u' = u := by
  rw [viewConst_run] at hr
  simp only [Except.ok.injEq, Prod.mk.injEq] at hr
  exact hr.2.symm

theorem stripPis_keep {k : Nat} {h : Handle} {r : Option (List Handle × Handle)} {u u' : σ}
    (hr : (stripPis (σ := σ) k h) u = .ok (r, u')) : u' = u :=
  (stripPis_fwd (σ := σ) k (s' := u) (Store.Ext.refl _) hr).1

theorem getAppFn_keep {fuel : Nat} {h r : Handle} {u u' : σ}
    (hr : (getAppFn (σ := σ) fuel h) u = .ok (r, u')) : u' = u :=
  (getAppFn_fwd (σ := σ) fuel (s' := u) (Store.Ext.refl _) hr).1

theorem tagOf_keep {h : Handle} {t : ETag} {u u' : σ}
    (hr : (Ind.tagOf h : AM σ ETag) u = .ok (t, u')) : u' = u := by
  obtain ⟨v, -, -, he, -⟩ := tagOf_fwd (s' := u) (Store.Ext.refl _) hr
  exact he

/-! ## 1. `nestCtorEntry`: the state is kept and the strip ran at it -/

/-- The shape of the facts one container entry gives: the state kept, and an answered entry's telescope
stripped AT that state. -/
abbrev EntryFact (o : Option (CValH × Nat × Nat)) (u u' : σ) : Prop :=
  u' = u ∧ ∀ e, o = some e →
    ∃ q : List Handle × Handle, (stripPis (σ := σ) (e.2.1 + e.2.2) e.1.type) u = .ok (some q, u)

theorem entryFact_none {o : Option (CValH × Nat × Nat)} {u u' : σ}
    (h : (Pure.pure none : AM σ (Option (CValH × Nat × Nat))) u = .ok (o, u')) :
    EntryFact (σ := σ) o u u' := by
  obtain ⟨rfl, rfl⟩ := pure_ok h
  exact ⟨rfl, fun e he => nomatch he⟩

/-- **One container entry**: `nestCtorEntry` keeps the state, and when it answers `some (cv, nPc, nF)` the
strip `stripPis (nPc + nF) cv.type` accepted at the very state it was called in. Every step of its body is a
read of the store (`stripPis_keep`, `getAppFn_keep`, `tagOf_keep`, `viewConst_keep`). -/
theorem nestCtorEntry_run {C : Handle} {ci : CInfoH} {o : Option (CValH × Nat × Nat)} {s s' : σ}
    (h : (nestCtorEntry (σ := σ) C ci) s = .ok (o, s')) : EntryFact (σ := σ) o s s' := by
  cases ci with
  | axiomInfo cv => exact entryFact_none h
  | defnInfo cv val hint => exact entryFact_none h
  | thmInfo cv => exact entryFact_none h
  | indInfo cv caps => exact entryFact_none h
  | recInfo cv mi rp isK rules => exact entryFact_none h
  | ctorInfo cv nPc nF ind =>
      unfold nestCtorEntry at h
      obtain ⟨r, s1, h1, h2⟩ := Dgen.am_bind_cases h
      obtain rfl := stripPis_keep h1
      cases r with
      | none => exact entryFact_none h2
      | some q =>
          obtain ⟨hd, s2, hfn, h3⟩ := Dgen.am_bind_cases h2
          obtain rfl := getAppFn_keep hfn
          obtain ⟨t, s3, ht, h4⟩ := Dgen.am_bind_cases h3
          obtain rfl := tagOf_keep ht
          by_cases hcs : (t == ETag.const) = true
          · rw [if_pos hcs] at h4
            obtain ⟨oc, s4, hvc, h5⟩ := Dgen.am_bind_cases h4
            obtain rfl := viewConst_keep hvc
            cases oc with
            | none => exact absurd h5 (fun hc => failDanglingE_ok hc)
            | some nu =>
                obtain ⟨nn, uu⟩ := nu
                dsimp only at h5
                by_cases hnc : (nn == C) = true
                · rw [if_pos hnc] at h5
                  obtain ⟨rfl, rfl⟩ := pure_ok h5
                  refine ⟨rfl, ?_⟩
                  intro e he
                  obtain rfl := Option.some.inj he
                  exact ⟨q, h1⟩
                · rw [if_neg hnc] at h5
                  exact entryFact_none h5
          · rw [if_neg hcs] at h4
            exact entryFact_none h4

/-! ## 2. `nestContainer`: every answered constructor's telescope was stripped at the lookup's state -/

/-- The container's list, built with `filterMapM`: the state is kept and every entry's strip accepted at it. -/
theorem strips_of_filterMapM {f : Handle → AM σ (Option (CValH × Nat × Nat))}
    (hf : ∀ (n : Handle) (o : Option (CValH × Nat × Nat)) (u u' : σ),
      f n u = .ok (o, u') → EntryFact (σ := σ) o u u') :
    ∀ (ns : List Handle) {cs : List (CValH × Nat × Nat)} {s s' : σ},
      (ns.filterMapM f) s = .ok (cs, s') →
      s' = s ∧ ∀ e ∈ cs, ∃ q : List Handle × Handle,
        (stripPis (σ := σ) (e.2.1 + e.2.2) e.1.type) s = .ok (some q, s)
  | [], cs, s, s', h => by
      rw [List.filterMapM_nil] at h
      obtain ⟨rfl, rfl⟩ := pure_ok h
      exact ⟨rfl, fun e he => absurd he List.not_mem_nil⟩
  | n :: ns, cs, s, s', h => by
      rw [List.filterMapM_cons] at h
      obtain ⟨o, s1, h1, h2⟩ := Dgen.am_bind_cases h
      obtain ⟨rfl, ho⟩ := hf n o s s1 h1
      cases o with
      | none => exact strips_of_filterMapM hf ns h2
      | some e0 =>
          obtain ⟨bs, s2, h3, h4⟩ := Dgen.am_bind_cases h2
          obtain ⟨rfl, hrest⟩ := strips_of_filterMapM hf ns h3
          obtain ⟨rfl, rfl⟩ := pure_ok h4
          refine ⟨rfl, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ho _ rfl
          · exact hrest x hx'

/-- **The container's constructors, with their strips**: an accepting `nestContainer fe C` keeps the state,
and for every pair `(cv, nF)` it answers there is a parameter count `n` with `stripPis (n + nF) cv.type`
accepting at the lookup's own state. -/
theorem strips_of_nestContainer {fe : EnvV} {C : Handle} {v : Nat × List (CValH × Nat)} {s s' : σ}
    (h : (nestContainer (σ := σ) fe C) s = .ok (some v, s')) :
    ∀ c ∈ v.2, ∃ (n : Nat) (q : List Handle × Handle),
      (stripPis (σ := σ) (n + c.2) c.1.type) s = .ok (some q, s) := by
  unfold nestContainer at h
  obtain ⟨oci, s1, h1, h2⟩ := Dgen.am_bind_cases h
  rw [find?_run] at h1
  simp only [Except.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨-, rfl⟩ := h1
  split at h2
  · rename_i cvI caps
    obtain ⟨cs, s2, hcs, h3⟩ := Dgen.am_bind_cases h2
    obtain ⟨rfl, hstr⟩ :=
      strips_of_filterMapM (f := fun n => do
        match ← fe.find? n with
        | some ci => nestCtorEntry C ci
        | none => pure none)
        (fun n o u u' hr => by
          obtain ⟨oc, u1, hr1, hr2⟩ := Dgen.am_bind_cases hr
          rw [find?_run] at hr1
          simp only [Except.ok.injEq, Prod.mk.injEq] at hr1
          obtain ⟨-, rfl⟩ := hr1
          split at hr2
          · exact nestCtorEntry_run hr2
          · exact entryFact_none hr2)
        caps.ctors hcs
    cases cs with
    | nil =>
        obtain ⟨he, -⟩ := pure_ok h3
        obtain rfl := Option.some.inj he
        intro c hc
        exact absurd hc List.not_mem_nil
    | cons c0 rest =>
        obtain ⟨he, -⟩ := pure_ok h3
        obtain rfl := Option.some.inj he
        intro c hc
        obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hc
        obtain ⟨q, hq⟩ := hstr e hem
        exact ⟨e.2.1, q, hq⟩
  · obtain ⟨he, -⟩ := pure_ok h2
    exact absurd he (by simp)

/-! ## 3. `targetMajorOf`: where a class's constructors come from -/

/-- **A class's constructors, by arm**: either they are a MEMBER's (the member arm, so the member conjunct
bounds them), or they are the answer of a container lookup the classes' check made (the outside arm). -/
def ClassCtors (fe : EnvV) (p : BlockShape) (M : TargetMajor) : Prop :=
  (∃ ms ∈ p.members, M.ctors = ms.ctors) ∨
    (M.member = none ∧ ∃ (I : Handle) (nPc : Nat) (s s' : σ),
      (nestContainer (σ := σ) fe I) s = .ok (some (nPc, M.ctors), s'))

/-- `unwrapOr` answers only what the option holds. -/
theorem ok_unwrapOr {α : Type} (o : Option α) (e : CheckError) :
    Ok (unwrapOr (σ := σ) o e) (fun a => o = some a) := by
  cases o with
  | none => exact ok_fail
  | some a => exact ok_pure rfl

/-- `targetCtorsOf fe I` IS `nestContainer fe I`, so an answer of it carries its own run. -/
theorem ok_targetCtorsOf (fe : EnvV) (I : Handle) :
    Ok (targetCtorsOf (σ := σ) fe I) (fun o => ∀ v, o = some v →
      ∃ (s s' : σ), (nestContainer (σ := σ) fe I) s = .ok (some v, s')) := by
  intro s o s' h
  rintro w rfl
  exact ⟨s, s', h⟩

/-! ## 4. The classes' check -/

/-! ## 5. The bound -/

theorem three_field_lt_of_guarded {fe : EnvV} {p : BlockShape} {M : TargetMajor}
    (hmem : ∀ m ∈ p.members, ∀ c ∈ m.ctors, 3 * c.2 < 2 ^ 32)
    (hg : M.member = none → ∀ c ∈ M.ctors, 3 * c.2 < 2 ^ 32)
    (h : ClassCtors (σ := σ) fe p M) : ∀ c ∈ M.ctors, 3 * c.2 < 2 ^ 32 := by
  rcases h with ⟨ms, hms, hc⟩ | ⟨hn, -⟩
  · intro c hcm
    exact hmem ms hms c (hc ▸ hcm)
  · exact hg hn

end ConLecheX86.Prove.F11.Drv.ClsCtor
