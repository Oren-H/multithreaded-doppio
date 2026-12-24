-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.M4b.Proof.Facts.ExprOps
import ConLecheX86.M3b.ProjGuardLink
open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLeche

set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.G0.LooseLink

open ConLecheX86.Prove.F11.WalkPureAux (kids fuel_lt)

variable {σ : Type} [IndCtx σ]

/-! ## The monad, in application form -/

omit [IndCtx σ] in
theorem bind_run {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s1 : σ} {a : α}
    (hx : x s = .ok (a, s1)) : (x >>= f) s = f a s1 := by
  show (x s >>= fun p => f p.1 p.2) = _
  rw [hx]; rfl

theorem view_ok {s : σ} {h : Handle} {w : NodeE} (hv : (IndCtx.store s).viewE? h = some w) :
    (view h : AM σ NodeE) s = .ok (w, s) :=
  ConLecheX86.Prove.F11.WalkPureAux.view_run hv

/-! ## Arithmetic on `Nat` -/

theorem lt_of_add3 {h fuel : Nat} (hlt : h + 3 < 3 * (fuel + 1)) : h < 3 * fuel := by omega

theorem kid_fuel {h c fuel : Nat} (hc : c + 3 ≤ h) (hlt : h + 3 < 3 * (fuel + 1)) : c + 3 < 3 * fuel := by
  omega

theorem top_fuel {e : Nat} (h32 : e ≤ 2 ^ 32) : e + 3 < 3 * coreWalkFuel := by
  unfold coreWalkFuel; omega

/-! ## The cutoff runs -/

theorem bbGo_tot {s : σ} (hwf : (IndCtx.store s).WF) : ∀ (fuel : Nat) (h : Handle)
    (m : Std.HashMap Handle Nat), ((IndCtx.store s).viewE? h).isSome = true → h < 3 * fuel →
    ∃ p, (bvarBoundGoSh m fuel h : AM σ (Nat × Std.HashMap Handle Nat)) s = .ok (p, s)
  | 0, h, m, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, h, m, hvs, hlt => by
    obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hvs
    have hk := kids hwf hv
    have fl := fun {c : Nat} (hc : c + 3 ≤ h) => fuel_lt hc hlt
    rw [bvarBoundGoSh.eq_2]
    cases hmh : m[h]? with
    | some r => exact ⟨_, rfl⟩
    | none =>
      dsimp only
      rw [bind_run (view_ok hv)]
      cases w with
      | bvar j => exact ⟨_, rfl⟩
      | fvar _ _ => exact ⟨_, rfl⟩
      | sort _ => exact ⟨_, rfl⟩
      | const _ _ => exact ⟨_, rfl⟩
      | natLit _ => exact ⟨_, rfl⟩
      | strLit _ => exact ⟨_, rfl⟩
      | app f a =>
        obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
        obtain ⟨⟨n1, m1⟩, r1⟩ := bbGo_tot hwf fuel f m hf (fl hf3)
        obtain ⟨⟨n2, m2⟩, r2⟩ := bbGo_tot hwf fuel a m1 ha (fl ha3)
        dsimp only
        rw [bind_run r1]
        dsimp only
        rw [bind_run r2]
        exact ⟨_, rfl⟩
      | lam f a =>
        obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
        obtain ⟨⟨n1, m1⟩, r1⟩ := bbGo_tot hwf fuel f m hf (fl hf3)
        obtain ⟨⟨n2, m2⟩, r2⟩ := bbGo_tot hwf fuel a m1 ha (fl ha3)
        dsimp only
        rw [bind_run r1]
        dsimp only
        rw [bind_run r2]
        exact ⟨_, rfl⟩
      | forallE f a =>
        obtain ⟨⟨hf, hf3⟩, ⟨ha, ha3⟩⟩ := hk
        obtain ⟨⟨n1, m1⟩, r1⟩ := bbGo_tot hwf fuel f m hf (fl hf3)
        obtain ⟨⟨n2, m2⟩, r2⟩ := bbGo_tot hwf fuel a m1 ha (fl ha3)
        dsimp only
        rw [bind_run r1]
        dsimp only
        rw [bind_run r2]
        exact ⟨_, rfl⟩
      | letE t v b =>
        obtain ⟨⟨ht, ht3⟩, ⟨hv', hv3⟩, ⟨hb, hb3⟩⟩ := hk
        obtain ⟨⟨n1, m1⟩, r1⟩ := bbGo_tot hwf fuel t m ht (fl ht3)
        obtain ⟨⟨n2, m2⟩, r2⟩ := bbGo_tot hwf fuel v m1 hv' (fl hv3)
        obtain ⟨⟨n3, m3⟩, r3⟩ := bbGo_tot hwf fuel b m2 hb (fl hb3)
        dsimp only
        rw [bind_run r1]
        dsimp only
        rw [bind_run r2]
        dsimp only
        rw [bind_run r3]
        exact ⟨_, rfl⟩
      | proj sn i x =>
        obtain ⟨hx, hx3⟩ := hk
        obtain ⟨p1, r1⟩ := bbGo_tot hwf fuel x m hx (fl hx3)
        dsimp only
        rw [bind_run r1]
        exact ⟨_, rfl⟩

theorem bvarB_tot {s : σ} (hwf : (IndCtx.store s).WF) {fuel : Nat} {h : Handle}
    (hvs : ((IndCtx.store s).viewE? h).isSome = true) (hlt : h < 3 * fuel) :
    ∃ n, (bvarB fuel h : AM σ Nat) s = .ok (n, s) := by
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hvs
  unfold bvarB
  rw [bind_run (ConLecheX86.Link.Ind.Facts.ExprOpsAux.getStore_apply s)]
  dsimp only
  rw [hv]
  dsimp only
  by_cases hsat : ((IndCtx.store s).lbr h == satLbr) = true
  · rw [ite_eq_left hsat]
    obtain ⟨p, hp⟩ := bbGo_tot hwf fuel h ∅ hvs hlt
    rw [bind_run hp]
    exact ⟨_, rfl⟩
  · rw [ite_eq_right hsat]
    exact ⟨_, rfl⟩

/-! ## The memo invariant and the pure side's equations -/

/-- Every recorded answer is the real one at the key's own cursor (M4b StructParts' `LooseMemoOK`). -/
def LMemo (tbl : Std.HashMap (Handle × Nat) Bool) (st : Store) : Prop :=
  ∀ (k : Handle × Nat) (r : Bool), tbl[k]? = some r →
    ∃ e, Store.decodeE st k.1 = some e ∧ r = Expr.hasLooseBVarB k.2 e

theorem LMemo.empty {st : Store} : LMemo ∅ st := by
  intro k r h; simp at h

theorem LMemo.insert {tbl : Std.HashMap (Handle × Nat) Bool} {st : Store}
    (hm : LMemo tbl st) {h : Handle} {i : Nat} {hP : Expr} {r : Bool}
    (hd : Store.decodeE st h = some hP) (heq : r = Expr.hasLooseBVarB i hP) :
    LMemo (tbl.insert (h, i) r) st := by
  intro k r' hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hbeq
    cases hk
    rw [← eq_of_beq hbeq]
    exact ⟨hP, hd, heq⟩
  · exact hm k r' hk

theorem hlb_cut {i : Nat} {e : Expr} (hc : e.bvarB ≤ i) : Expr.hasLooseBVarB i e = false := by
  cases e <;> (rw [Expr.hasLooseBVarB]; exact ite_eq_left hc)

theorem hlb_bvar {i j : Nat} (hc : ¬ (Expr.bvar j).bvarB ≤ i) :
    Expr.hasLooseBVarB i (.bvar j) = (i == j) := by
  rw [Expr.hasLooseBVarB]; exact ite_eq_right hc

theorem hlb_app {i : Nat} {f a : Expr} (hc : ¬ (Expr.app f a).bvarB ≤ i) :
    Expr.hasLooseBVarB i (.app f a) = (Expr.hasLooseBVarB i f || Expr.hasLooseBVarB i a) := by
  rw [Expr.hasLooseBVarB]; exact ite_eq_right hc

theorem hlb_lam {i : Nat} {ty b : Expr} (hc : ¬ (Expr.lam ty b).bvarB ≤ i) :
    Expr.hasLooseBVarB i (.lam ty b) = (Expr.hasLooseBVarB i ty || Expr.hasLooseBVarB (i + 1) b) := by
  rw [Expr.hasLooseBVarB]; exact ite_eq_right hc

theorem hlb_forallE {i : Nat} {ty b : Expr} (hc : ¬ (Expr.forallE ty b).bvarB ≤ i) :
    Expr.hasLooseBVarB i (.forallE ty b) =
      (Expr.hasLooseBVarB i ty || Expr.hasLooseBVarB (i + 1) b) := by
  rw [Expr.hasLooseBVarB]; exact ite_eq_right hc

theorem hlb_letE {i : Nat} {t v b : Expr} (hc : ¬ (Expr.letE t v b).bvarB ≤ i) :
    Expr.hasLooseBVarB i (.letE t v b) =
      (Expr.hasLooseBVarB i t || Expr.hasLooseBVarB i v || Expr.hasLooseBVarB (i + 1) b) := by
  rw [Expr.hasLooseBVarB]; exact ite_eq_right hc

theorem hlb_proj {i : Nat} {n : ConLeche.Name} {k : Nat} {e : Expr} (hc : ¬ (Expr.proj n k e).bvarB ≤ i) :
    Expr.hasLooseBVarB i (.proj n k e) = Expr.hasLooseBVarB i e := by
  rw [Expr.hasLooseBVarB]; exact ite_eq_right hc

/-! ## The walk runs, to the real answer -/

theorem hlbGo_run {s : σ} (hwf : (IndCtx.store s).WF) : ∀ (fuel : Nat)
    (memo : Std.HashMap (Handle × Nat) Bool) (i : Nat) (h : Nat) (E : Expr),
    (IndCtx.store s).decodeE h = some E → h + 3 < 3 * fuel → LMemo memo (IndCtx.store s) →
    ∃ m', LMemo m' (IndCtx.store s) ∧
      (hasLooseBVarBGoSh memo i fuel h : AM σ (Bool × Std.HashMap (Handle × Nat) Bool)) s =
        .ok ((Expr.hasLooseBVarB i E, m'), s)
  | 0, memo, i, h, E, _, hlt, _ => absurd hlt (by omega)
  | fuel + 1, memo, i, h, E, hd, hlt, hm => by
    have hvs := ConLecheX86.Prove.F11.WalkPureAux.viewE_isSome_of_decodeE (by rw [hd]; rfl)
    obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hvs
    have hk := kids hwf hv
    have fl := fun {c : Nat} (hc : c + 3 ≤ h) => kid_fuel hc hlt
    obtain ⟨n, hn⟩ := bvarB_tot hwf (fuel := fuel) hvs (lt_of_add3 hlt)
    obtain ⟨-, hnv⟩ := ConLecheX86.Link.Ind.Facts.ExprOpsAux.bvarB_run hwf hn
    have hnE : n = E.bvarB := by rw [Expr.bvarB_eq]; exact hnv E hd
    have fin : ∀ (y : Bool × Std.HashMap (Handle × Nat) Bool), y.1 = Expr.hasLooseBVarB i E →
        LMemo y.2 (IndCtx.store s) → ∃ m', LMemo m' (IndCtx.store s) ∧
          (pure (hasLooseBVarBInsSh h i y) : AM σ (Bool × Std.HashMap (Handle × Nat) Bool)) s =
            .ok ((Expr.hasLooseBVarB i E, m'), s) := by
      intro y hy hmy
      exact ⟨_, LMemo.insert hmy hd hy, by rw [← hy]; rfl⟩
    have hit : ∀ r₀, memo[(h, i)]? = some r₀ → ∃ m', LMemo m' (IndCtx.store s) ∧
        (pure (r₀, memo) : AM σ (Bool × Std.HashMap (Handle × Nat) Bool)) s =
          .ok ((Expr.hasLooseBVarB i E, m'), s) := by
      intro r₀ hlk
      obtain ⟨e, he, hre⟩ := hm (h, i) r₀ hlk
      rw [hd] at he
      cases he
      exact ⟨memo, hm, by rw [← hre]; rfl⟩
    rw [hasLooseBVarBGoSh.eq_2, bind_run hn]
    by_cases hc : n ≤ i
    · rw [ite_eq_left hc]
      exact ⟨memo, hm, by rw [hlb_cut (hnE ▸ hc)]; rfl⟩
    · rw [ite_eq_right hc, bind_run (view_ok hv)]
      have hcE : ¬ E.bvarB ≤ i := hnE ▸ hc
      have h0 := ConLecheX86.Link.decodeE_of_view hwf hv
      rw [hd] at h0
      cases w with
      | bvar j =>
        cases Option.some.inj h0
        exact ⟨memo, hm, by rw [hlb_bvar hcE]; rfl⟩
      | fvar k ty =>
        obtain ⟨t, -, ht⟩ := Option.map_eq_some_iff.1 h0.symm
        subst ht
        have hf : ∀ m, Expr.hasLooseBVarB i (.fvar m t) = false := fun m => by
          rw [Expr.hasLooseBVarB]; split <;> rfl
        exact ⟨memo, hm, by rw [hf]; rfl⟩
      | sort u =>
        obtain ⟨l, -, hl⟩ := Option.map_eq_some_iff.1 h0.symm
        subst hl
        exact ⟨memo, hm, by rw [show Expr.hasLooseBVarB i (.sort l) = false by
          rw [Expr.hasLooseBVarB]; split <;> rfl]; rfl⟩
      | const n us =>
        obtain ⟨x, y, -, -, hxy⟩ := ConLecheX86.Link.opt2_eq_some.1 h0.symm
        subst hxy
        exact ⟨memo, hm, by rw [show Expr.hasLooseBVarB i (.const x y) = false by
          rw [Expr.hasLooseBVarB]; split <;> rfl]; rfl⟩
      | natLit k =>
        cases Option.some.inj h0
        exact ⟨memo, hm, by rw [show Expr.hasLooseBVarB i (.lit (.natVal k)) = false by
          rw [Expr.hasLooseBVarB]; split <;> rfl]; rfl⟩
      | strLit x =>
        obtain ⟨t, hl, -⟩ := ConLecheX86.Link.decodeE_strLit_lit hwf hv
        cases Option.some.inj (hd.symm.trans hl)
        exact ⟨memo, hm, by rw [show Expr.hasLooseBVarB i (.lit t) = false by
          rw [Expr.hasLooseBVarB]; split <;> rfl]; rfl⟩
      | app f a =>
        obtain ⟨ef, ea, hf, ha, hfa⟩ := ConLecheX86.Link.opt2_eq_some.1 h0.symm
        subst hfa
        obtain ⟨⟨-, hf3⟩, ⟨-, ha3⟩⟩ := hk
        dsimp only
        cases hlk : memo[(h, i)]? with
        | some r₀ => exact hit r₀ hlk
        | none =>
          dsimp only
          obtain ⟨m1, hm1, r1⟩ := hlbGo_run hwf fuel memo i f ef hf (fl hf3) hm
          rw [bind_run r1]
          cases hb1 : Expr.hasLooseBVarB i ef
          · dsimp only
            obtain ⟨m2, hm2, r2⟩ := hlbGo_run hwf fuel m1 i a ea ha (fl ha3) hm1
            rw [bind_run r2]
            exact fin _ (by rw [hlb_app hcE, hb1]; rfl) hm2
          · dsimp only
            exact fin (true, m1) (by rw [hlb_app hcE, hb1]; rfl) hm1
      | lam ty b =>
        obtain ⟨et, eb, ht, hb, htb⟩ := ConLecheX86.Link.opt2_eq_some.1 h0.symm
        subst htb
        obtain ⟨⟨-, ht3⟩, ⟨-, hb3⟩⟩ := hk
        dsimp only
        cases hlk : memo[(h, i)]? with
        | some r₀ => exact hit r₀ hlk
        | none =>
          dsimp only
          obtain ⟨m1, hm1, r1⟩ := hlbGo_run hwf fuel memo i ty et ht (fl ht3) hm
          rw [bind_run r1]
          cases hb1 : Expr.hasLooseBVarB i et
          · dsimp only
            obtain ⟨m2, hm2, r2⟩ := hlbGo_run hwf fuel m1 (i + 1) b eb hb (fl hb3) hm1
            rw [bind_run r2]
            exact fin _ (by rw [hlb_lam hcE, hb1]; rfl) hm2
          · dsimp only
            exact fin (true, m1) (by rw [hlb_lam hcE, hb1]; rfl) hm1
      | forallE ty b =>
        obtain ⟨et, eb, ht, hb, htb⟩ := ConLecheX86.Link.opt2_eq_some.1 h0.symm
        subst htb
        obtain ⟨⟨-, ht3⟩, ⟨-, hb3⟩⟩ := hk
        dsimp only
        cases hlk : memo[(h, i)]? with
        | some r₀ => exact hit r₀ hlk
        | none =>
          dsimp only
          obtain ⟨m1, hm1, r1⟩ := hlbGo_run hwf fuel memo i ty et ht (fl ht3) hm
          rw [bind_run r1]
          cases hb1 : Expr.hasLooseBVarB i et
          · dsimp only
            obtain ⟨m2, hm2, r2⟩ := hlbGo_run hwf fuel m1 (i + 1) b eb hb (fl hb3) hm1
            rw [bind_run r2]
            exact fin _ (by rw [hlb_forallE hcE, hb1]; rfl) hm2
          · dsimp only
            exact fin (true, m1) (by rw [hlb_forallE hcE, hb1]; rfl) hm1
      | letE t v b =>
        obtain ⟨et, ev, eb, ht, hv', hb, htvb⟩ := ConLecheX86.Link.opt3_eq_some.1 h0.symm
        subst htvb
        obtain ⟨⟨-, ht3⟩, ⟨-, hv3⟩, ⟨-, hb3⟩⟩ := hk
        dsimp only
        cases hlk : memo[(h, i)]? with
        | some r₀ => exact hit r₀ hlk
        | none =>
          dsimp only
          obtain ⟨m1, hm1, r1⟩ := hlbGo_run hwf fuel memo i t et ht (fl ht3) hm
          rw [bind_run r1]
          cases hb1 : Expr.hasLooseBVarB i et
          · dsimp only
            obtain ⟨m2, hm2, r2⟩ := hlbGo_run hwf fuel m1 i v ev hv' (fl hv3) hm1
            rw [bind_run r2]
            cases hb2 : Expr.hasLooseBVarB i ev
            · dsimp only
              obtain ⟨m3, hm3, r3⟩ := hlbGo_run hwf fuel m2 (i + 1) b eb hb (fl hb3) hm2
              rw [bind_run r3]
              exact fin _ (by rw [hlb_letE hcE, hb1, hb2]; rfl) hm3
            · dsimp only
              exact fin (true, m2) (by rw [hlb_letE hcE, hb1, hb2]; rfl) hm2
          · dsimp only
            exact fin (true, m1) (by rw [hlb_letE hcE, hb1]; rfl) hm1
      | proj sn k x =>
        obtain ⟨nm, es, -, hx, hnx⟩ := ConLecheX86.Link.opt2_eq_some.1 h0.symm
        subst hnx
        obtain ⟨-, hx3⟩ := hk
        dsimp only
        cases hlk : memo[(h, i)]? with
        | some r₀ => exact hit r₀ hlk
        | none =>
          dsimp only
          obtain ⟨m1, hm1, r1⟩ := hlbGo_run hwf fuel memo i x es hx (fl hx3) hm
          rw [bind_run r1]
          exact fin _ (by rw [hlb_proj hcE]) hm1

/-- **THE LINK**: in a state whose store is well formed, for a handle `rest` that decodes, M4b's
`hasLooseBVarBFastSh 0 rest` runs, on the state unchanged, to M3b's `looseBVarBS st rest 0` (the value
`has_loose_bvar`'s contract answers). -/
theorem hlbFast_link (s : σ) (rest : Handle) (hwf : (IndCtx.store s).WF)
    (hdr : ((IndCtx.store s).decodeE rest).isSome = true) :
    ∃ b, looseBVarBS (IndCtx.store s) rest 0 = some b ∧
      (hasLooseBVarBFastSh 0 rest : AM σ Bool) s = .ok (b, s) := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hdr
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp
    (ConLecheX86.Prove.F11.WalkPureAux.viewE_isSome_of_decodeE hdr)
  obtain ⟨ent, he, -⟩ := ConLecheX86.Prove.F11.entry_of_viewE hv
  have hsp : @LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat instHAdd rest ent.node.words)
      (IndCtx.store s).top := (hwf.span rest ent he).2
  have hle : @LE.le Nat instLENat rest (2 ^ 32) := by
    have h1 := hwf.top_le
    have h2 := hwf.cap_le
    omega
  obtain ⟨m', -, hrun⟩ := hlbGo_run hwf coreWalkFuel ∅ 0 rest E hE (top_fuel hle) LMemo.empty
  refine ⟨Expr.hasLooseBVarB 0 E, ?_, ?_⟩
  · rw [ConLecheX86.Link.pg_looseBVarBS_spec hwf hE, Expr.hasLooseBVarB_eq]
  · delta hasLooseBVarBFastSh
    rw [bind_run hrun]
    rfl

end ConLecheX86.Prove.F11.G0.LooseLink
