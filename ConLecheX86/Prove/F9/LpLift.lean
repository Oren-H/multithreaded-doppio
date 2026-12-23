import ConLecheX86.Prove.F9.LpSpec
import ConLecheX86.Prove.F9.ResolveC
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.M4a.WalksLink
import ConLecheX86.Prove.F7.KFacts

open Kraken.X64

namespace ConLecheX86.Prove.F9.LpM

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLeche
open ConLecheX86.Prove.F11.WalkPureAux

variable {σ : Type} [IndCtx σ]

/-- The memo invariant of `allLevelParamsDefinedGoSh` (the form of M4b Specs' `ALPMemoOK`). -/
def AlpMemo (st : Store) (ks : List Name) (memo : Std.HashMap Handle Bool) : Prop :=
  ∀ k b, memo[k]? = some b → ∃ x, st.decodeE k = some x ∧ b = Expr.allLevelParamsDefined ks x

theorem AlpMemo.ins {st : Store} {ks : List Name} {m : Std.HashMap Handle Bool} (hm : AlpMemo st ks m)
    {h : Handle} {x : Expr} (hd : st.decodeE h = some x) :
    AlpMemo st ks (m.insert h (Expr.allLevelParamsDefined ks x)) := by
  intro k c hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hkh
    have hk' : h = k := by simpa using hkh
    subst hk'
    cases hk
    exact ⟨x, hd, rfl⟩
  · exact hm k c hk

theorem alpMemo_empty (st : Store) (ks : List Name) : AlpMemo st ks (∅ : Std.HashMap Handle Bool) := by
  intro k r h
  rw [Std.HashMap.getElem?_empty] at h
  cases h

theorem readLevelM_run {s : σ} {u : Handle} {l : Level} (hl : (IndCtx.store s).decodeL u = some l) :
    (readLevelM (σ := σ) u).run s = .ok (l, s) := by
  simp only [readLevelM, getStore, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_ok, ok_bind]
  rw [hl]; rfl

theorem readLevelsM_run {s : σ} {u : Handle} {l : List Level} (hl : (IndCtx.store s).decodeLs u = some l) :
    (readLevelsM (σ := σ) u).run s = .ok (l, s) := by
  simp only [readLevelsM, getStore, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_ok, ok_bind]
  rw [hl]; rfl

theorem readNameM_run {s : σ} {u : Handle} {l : Name} (hl : (IndCtx.store s).decodeN u = some l) :
    (readNameM (σ := σ) u).run s = .ok (l, s) := by
  simp only [readNameM, getStore, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_ok, ok_bind]
  rw [hl]; rfl

theorem mapM_readNameM_run {s : σ} : ∀ {lps : List Handle} {ks : List Name},
    lps.mapM (IndCtx.store s).decodeN = some ks → (lps.mapM (readNameM (σ := σ))).run s = .ok (ks, s)
  | [], ks, h => by
    simp only [List.mapM_nil] at h
    cases h; rfl
  | p :: ps, ks, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨n, hn, ns, hns, rfl⟩ := h
    simp only [List.mapM_cons, StateT.run_bind, readNameM_run hn, ok_bind, mapM_readNameM_run hns,
      StateT.run_pure, pure_ok]

set_option linter.unusedSimpArgs false in
/-- **One run of `allLevelParamsDefinedGoSh`** from a handle that decodes to `x`, below
`3 * fuel`, with a good memo: it ends, answers `Expr.allLevelParamsDefined ks x`, keeps the memo good and the
state unchanged (totality and value at once; the form of `mentGo_run`). -/
theorem alpGo_ok {s : σ} (hwf : (IndCtx.store s).WF) (ks : List Name) : ∀ (fuel : Nat) (h : Handle)
    (m : Std.HashMap Handle Bool) (x : Expr), (IndCtx.store s).decodeE h = some x →
    h < 3 * fuel → AlpMemo (IndCtx.store s) ks m →
    ∃ m', AlpMemo (IndCtx.store s) ks m' ∧
      (allLevelParamsDefinedGoSh (σ := σ) ks m fuel h).run s =
        .ok ((Expr.allLevelParamsDefined ks x, m'), s)
  | 0, h, m, x, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, h, m, x, hd, hlt, hm => by
    rw [allLevelParamsDefinedGoSh.eq_2]
    cases hmh : m[h]? with
    | some r =>
      obtain ⟨x', hx', hr⟩ := hm h r hmh
      rw [hd] at hx'; cases hx'
      refine ⟨m, hm, ?_⟩
      subst hr
      rfl
    | none =>
      obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp (viewE_isSome_of_decodeE (by rw [hd]; rfl))
      have hk := kids hwf hv
      have hd' := ConLecheX86.Link.decodeE_of_view hwf hv
      rw [hd] at hd'
      have fl := fun {c : Nat} (hc : c + 3 ≤ h) => fuel_lt hc hlt
      dsimp only
      simp only [StateT.run_bind, view_run hv, ok_bind]
      have IH := fun (c : Handle) (m1 : Std.HashMap Handle Bool) (xc : Expr)
          (hc : (IndCtx.store s).decodeE c = some xc) (hc3 : c + 3 ≤ h) (hm1 : AlpMemo (IndCtx.store s) ks m1) =>
        alpGo_ok hwf ks fuel c m1 xc hc (fl hc3) hm1
      cases w with
      | bvar i =>
        cases hd'
        refine ⟨_, hm.ins hd, ?_⟩
        simp only [StateT.run_bind, ok_bind, StateT.run_pure, pure_ok]
        first | rfl | simp [Expr.allLevelParamsDefined]
      | natLit n =>
        cases hd'
        refine ⟨_, hm.ins hd, ?_⟩
        simp only [StateT.run_bind, ok_bind, StateT.run_pure, pure_ok]
        first | rfl | simp [Expr.allLevelParamsDefined]
      | strLit y =>
        obtain ⟨l, hl, -⟩ := ConLecheX86.Link.decodeE_strLit_lit hwf hv
        cases Option.some.inj (hd.symm.trans hl)
        refine ⟨_, hm.ins hd, ?_⟩
        simp only [StateT.run_bind, ok_bind, StateT.run_pure, pure_ok]
        first | rfl | simp [Expr.allLevelParamsDefined]
      | sort u =>
        obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hd'.symm
        refine ⟨_, hm.ins hd, ?_⟩
        simp only [StateT.run_bind, readLevelM_run hl, ok_bind, StateT.run_pure, pure_ok]
        first | rfl | simp [Expr.allLevelParamsDefined]
      | const n us =>
        obtain ⟨nn, ls, -, hls, rfl⟩ := ConLecheX86.Link.opt2_eq_some.mp hd'.symm
        refine ⟨_, hm.ins hd, ?_⟩
        simp only [StateT.run_bind, readLevelsM_run hls, ok_bind, StateT.run_pure, pure_ok]
        first | rfl | simp [Expr.allLevelParamsDefined]
      | fvar idx t =>
        obtain ⟨xt, ht, rfl⟩ := Option.map_eq_some_iff.mp hd'.symm
        obtain ⟨m1, hm1, r1⟩ := IH t m xt ht hk.2 hm
        refine ⟨_, hm1.ins hd, ?_⟩
        simp only [StateT.run_bind, r1, ok_bind, StateT.run_pure, pure_ok]
        first | rfl | simp [Expr.allLevelParamsDefined]
      | proj sn i y =>
        obtain ⟨nn, xe, -, he, rfl⟩ := ConLecheX86.Link.opt2_eq_some.mp hd'.symm
        obtain ⟨m1, hm1, r1⟩ := IH y m xe he hk.2 hm
        refine ⟨_, hm1.ins hd, ?_⟩
        simp only [StateT.run_bind, r1, ok_bind, StateT.run_pure, pure_ok]
        first | rfl | simp [Expr.allLevelParamsDefined]
      | app f a =>
        obtain ⟨xf, xa, hf, ha, rfl⟩ := ConLecheX86.Link.opt2_eq_some.mp hd'.symm
        obtain ⟨m1, hm1, r1⟩ := IH f m xf hf hk.1.2 hm
        cases hb : Expr.allLevelParamsDefined ks xf with
        | false =>
          refine ⟨_, hm1.ins hd, ?_⟩
          simp only [StateT.run_bind, r1, ok_bind, StateT.run_pure, pure_ok, hb, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          first | rfl | simp [Expr.allLevelParamsDefined, hb]
        | true =>
          obtain ⟨m2, hm2, r2⟩ := IH a m1 xa ha hk.2.2 hm1
          refine ⟨_, hm2.ins hd, ?_⟩
          simp only [StateT.run_bind, r1, r2, ok_bind, StateT.run_pure, pure_ok, hb, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          first | rfl | simp [Expr.allLevelParamsDefined, hb]
      | lam t b =>
        obtain ⟨xt, xb, ht, hb', rfl⟩ := ConLecheX86.Link.opt2_eq_some.mp hd'.symm
        obtain ⟨m1, hm1, r1⟩ := IH t m xt ht hk.1.2 hm
        cases hb : Expr.allLevelParamsDefined ks xt with
        | false =>
          refine ⟨_, hm1.ins hd, ?_⟩
          simp only [StateT.run_bind, r1, ok_bind, StateT.run_pure, pure_ok, hb, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          first | rfl | simp [Expr.allLevelParamsDefined, hb]
        | true =>
          obtain ⟨m2, hm2, r2⟩ := IH b m1 xb hb' hk.2.2 hm1
          refine ⟨_, hm2.ins hd, ?_⟩
          simp only [StateT.run_bind, r1, r2, ok_bind, StateT.run_pure, pure_ok, hb, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          first | rfl | simp [Expr.allLevelParamsDefined, hb]
      | forallE t b =>
        obtain ⟨xt, xb, ht, hb', rfl⟩ := ConLecheX86.Link.opt2_eq_some.mp hd'.symm
        obtain ⟨m1, hm1, r1⟩ := IH t m xt ht hk.1.2 hm
        cases hb : Expr.allLevelParamsDefined ks xt with
        | false =>
          refine ⟨_, hm1.ins hd, ?_⟩
          simp only [StateT.run_bind, r1, ok_bind, StateT.run_pure, pure_ok, hb, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          first | rfl | simp [Expr.allLevelParamsDefined, hb]
        | true =>
          obtain ⟨m2, hm2, r2⟩ := IH b m1 xb hb' hk.2.2 hm1
          refine ⟨_, hm2.ins hd, ?_⟩
          simp only [StateT.run_bind, r1, r2, ok_bind, StateT.run_pure, pure_ok, hb, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          first | rfl | simp [Expr.allLevelParamsDefined, hb]
      | letE t v b =>
        obtain ⟨xt, xv, xb, ht, hv2, hb', rfl⟩ := ConLecheX86.Link.opt3_eq_some.mp hd'.symm
        obtain ⟨m1, hm1, r1⟩ := IH t m xt ht hk.1.2 hm
        cases hb : Expr.allLevelParamsDefined ks xt with
        | false =>
          refine ⟨_, hm1.ins hd, ?_⟩
          simp only [StateT.run_bind, r1, ok_bind, StateT.run_pure, pure_ok, hb, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          first | rfl | simp [Expr.allLevelParamsDefined, hb]
        | true =>
          obtain ⟨m2, hm2, r2⟩ := IH v m1 xv hv2 hk.2.1.2 hm1
          cases hc : Expr.allLevelParamsDefined ks xv with
          | false =>
            refine ⟨_, hm2.ins hd, ?_⟩
            simp only [StateT.run_bind, r1, r2, ok_bind, StateT.run_pure, pure_ok, hb, hc, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
            first | rfl | simp [Expr.allLevelParamsDefined, hb, hc]
          | true =>
            obtain ⟨m3, hm3, r3⟩ := IH b m2 xb hb' hk.2.2.2 hm2
            refine ⟨_, hm3.ins hd, ?_⟩
            simp only [StateT.run_bind, r1, r2, r3, ok_bind, StateT.run_pure, pure_ok, hb, hc, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
            first | rfl | simp [Expr.allLevelParamsDefined, hb, hc]

/-- **M4b's `allLevelParamsDefined lps e` runs to the end** (the fuel `coreWalkFuel` never runs out below
`2^32`, no read fails when every entry of `lps` is a name) and answers con-leche's `Expr.allLevelParamsDefined`
at the decoded names; its state is unchanged. -/
theorem alp_ok {s : σ} (hwf : (IndCtx.store s).WF) {lps : List Handle} {ks : List Name} {e : Handle}
    {x : Expr} (hks : (IndCtx.store s).decNs lps = some ks) (hd : (IndCtx.store s).decodeE e = some x)
    (h32 : e < 2 ^ 32) :
    (allLevelParamsDefined (σ := σ) lps e).run s = .ok (Expr.allLevelParamsDefined ks x, s) := by
  have hf := lt_fuel h32
  have hn : (lps.mapM (readNameM (σ := σ))).run s = .ok (ks, s) := mapM_readNameM_run hks
  obtain ⟨m', -, r⟩ := alpGo_ok (σ := σ) hwf ks coreWalkFuel e ∅ x hd hf (alpMemo_empty _ _)
  unfold allLevelParamsDefined
  rw [StateT.run_bind, hn, ok_bind]
  dsimp only
  rw [StateT.run_bind, r]
  rfl

end ConLecheX86.Prove.F9.LpM

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11 ConLecheX86.Prove.Walk

namespace ConLecheX86.Prove.F9.Lp

variable [XHost]

section Refine

open Std.ExtHashMap (sep_mono)

variable {α β : Type}

/-- **`Contract.Meets.refine` with the callee's result in the post obligation**: the post of `c2` may use
`c1.res` at the same final state (here: the native's answer in `rax` gives the knot's model equation). The proof
is `Contract.Meets.refine`'s, with `hpo _ hr` for `hpo _`. -/
theorem refineR {c1 : Contract α} {c2 : Contract β} {d : Nat} {entry : Int64}
    (h : c1.Meets d entry)
    (hpre : ∀ (y : β) (t : MachineData) (m : Mem 64) (R : SepProp), c2.args y t.noMem →
      c2.acc y t.noMem → m ⊨ c2.pre y t.noMem ∗ R →
      ∃ (x : α) (F : SepProp), (c2.pre y t.noMem ⊢ c1.pre x t.noMem ∗ F) ∧ c1.args x t.noMem ∧
        c1.acc x t.noMem ∧
        (∀ s, c1.res x t.noMem s → c1.post x t.noMem s ∗ F ⊢ c2.post y t.noMem s) ∧
        (∀ s, c1.res x t.noMem s → c2.res y t.noMem s) ∧
        (∀ a s, c1.ends x t.noMem a s → c2.ends y t.noMem a s)) :
    c2.Meets d entry := by
  intro y R ra t hcall hargs hacc hstk
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hsat : t.dmem ⊨ c2.pre y t.noMem ∗ R := satisfies_of_sep_right (sep_mono (fun _ h => h)
    (fun _ h => satisfies_of_sep_right h) hm)
  obtain ⟨x, F, hpe, hxa, hxacc, hpo, hres, hends⟩ := hpre y t t.dmem R hargs hacc hsat
  have e1 : c2.pre y t.noMem ∗ R ⊢ c1.pre x t.noMem ∗ (F ∗ R) := by
    rw [← sepConj_assoc]; exact sepConj_mono_left hpe
  refine h.use (x := x) (R := F ∗ R) ⟨hal, hdf, sep_mono (fun _ h => h)
    (fun _ h => sep_mono (fun _ h => h) (fun _ h => SepProp.Satisfies.mono e1 h) h) hm⟩ hxa hxacc hstk ?_
  intro st ho
  apply Eventually.done
  rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => SepProp.Satisfies.mono ?_ h) h) hmem⟩, hk, hres _ hr⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (hpo _ hr)
  · refine Or.inr ⟨hends _ _ he, SepProp.Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

end Refine

section Lift

open ConLecheX86.Prove.View ConLecheX86.Prove.Kept

omit [XHost] in
theorem decode_of_live {st : Store} (hwf : st.WF) {h : Handle} (hl : LiveE st h) : (st.decodeE h).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (st.viewE? h).isSome = true from hl)
  exact ConLecheX86.Link.decodeE_isSome_of_view hwf hv

/-- The pure facts of the read-only list, read off the entry's memory. -/
theorem lps_facts {A B D R : SepProp} {Lp : BitVec 64} {l : List Handle} {m : Mem 64}
    (h : m ⊨ (A ∗ B ∗ LpsRO Lp l ∗ D) ∗ R) :
    ∃ vs : List (BitVec 32), vs.map BitVec.toNat = l ∧ l.length < 2 ^ 32 ∧ RdOK Lp (4 * (l.length + 1)) := by
  have e : (A ∗ B ∗ LpsRO Lp l ∗ D) ∗ R ⊢ ⌜∃ vs : List (BitVec 32), vs.map BitVec.toNat = l ∧
      l.length < 2 ^ 32 ∧ RdOK Lp (4 * (l.length + 1))⌝ ∗ anyHeap := by
    rw [show ((A ∗ B ∗ LpsRO Lp l ∗ D) ∗ R) = (LpsRO Lp l ∗ (A ∗ B ∗ D ∗ R)) by ac_nf]
    unfold LpsRO
    rw [sepExists_sepConj]
    refine Entails.sepExists_elim fun vs => ?_
    rw [sepConj_assoc]
    refine Entails.pure_left fun hφ => ?_
    exact entails_trans (entails_anyHeap _) (pure_intro ⟨vs, hφ⟩)
  obtain ⟨hp, hh, -⟩ := SepProp.Satisfies.mono e h
  rw [pure_sepConj] at hh
  exact hh.1

omit [XHost] in
theorem map_toNat_inj {vs ws : List (BitVec 32)} (h : vs.map BitVec.toNat = ws.map BitVec.toNat) : vs = ws :=
  match vs, ws, h with
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [BitVec.eq_of_toNat_eq h.1, map_toNat_inj h.2]

omit [XHost] in
/-- The entry's memory, reordered (atoms: the arena words, the store's rest, `T`'s cells, the environment, the H
area, the other kept cells (X-map, PAIR, `S_LIT_RES`, T10, T12, then the walk's three words, then the bulk walk's
three scratch words and `inst_lift`'s two), the limit, fuel and tower words, the list, the stack area) into the native's cells and the
frame. -/
theorem perm_pre (Ar SR Tc En H X P G Lc D1 D2 W1 W2 W3 I1 I2 I3 I4 I5 Lm Fu To O M : SepProp) :
    (((Ar ∗ SR) ∗ Tc ∗ En ∗ H ∗ X ∗ P ∗ G ∗ Lc ∗ D1 ∗ D2 ∗ W1 ∗ W2 ∗ W3 ∗ I1 ∗ I2 ∗ I3 ∗ I4 ∗ I5) ∗ (Lm ∗ Fu ∗ To) ∗ O ∗ M) =
      ((Ar ∗ O ∗ Lm ∗ W2 ∗ W1 ∗ W3 ∗ M) ∗
        (SR ∗ Tc ∗ En ∗ H ∗ X ∗ P ∗ G ∗ Lc ∗ D1 ∗ D2 ∗ I1 ∗ I2 ∗ I3 ∗ I4 ∗ I5 ∗ Fu ∗ To)) := by
  ac_nf

omit [XHost] in
theorem entails_of_eq {P Q : SepProp} (h : P = Q) : P ⊢ Q := h ▸ entails_refl P

omit [XHost] in
/-- The list's existential at the entry, eliminated. -/
theorem pre_elim {A B M Q : SepProp} {φ : List (BitVec 32) → Prop} {C : List (BitVec 32) → SepProp}
    (h : ∀ vs, φ vs → A ∗ B ∗ C vs ∗ M ⊢ Q) : A ∗ B ∗ (∃∗ vs, ⌜φ vs⌝ ∗ C vs) ∗ M ⊢ Q := by
  rw [sepExists_sepConj, sepConj_sepExists, sepConj_sepExists]
  refine Entails.sepExists_elim fun vs => ?_
  rw [sepConj_assoc, sepConj_pure_left_comm, sepConj_pure_left_comm]
  exact Entails.pure_left (h vs)

omit [XHost] in
/-- The list's existential at the return, introduced. -/
theorem lift_post_intro {A B M P : SepProp} {φ : List (BitVec 32) → Prop} {C : List (BitVec 32) → SepProp}
    (vs : List (BitVec 32)) (hφ : φ vs) (h : P ⊢ A ∗ B ∗ C vs ∗ M) : P ⊢ A ∗ B ∗ (∃∗ vs, ⌜φ vs⌝ ∗ C vs) ∗ M := by
  rw [sepExists_sepConj, sepConj_sepExists, sepConj_sepExists]
  refine Entails.sepExists_right vs ?_
  rw [sepConj_assoc, sepConj_pure_left_comm, sepConj_pure_left_comm]
  exact Entails.pure_right hφ h

omit [XHost] in
/-- The native's two existentials at the return, eliminated. -/
theorem post_elim2 {ψ : BitVec 32 → List (BitVec 64) → Prop} {Nc : BitVec 32 → List (BitVec 64) → SepProp}
    {F Q : SepProp} (h : ∀ g a, ψ g a → Nc g a ∗ F ⊢ Q) :
    (∃∗ g, ∃∗ a, ⌜ψ g a⌝ ∗ Nc g a) ∗ F ⊢ Q := by
  rw [sepExists_sepConj]
  refine Entails.sepExists_elim fun g => ?_
  rw [sepExists_sepConj]
  refine Entails.sepExists_elim fun a => ?_
  rw [sepConj_assoc]
  exact Entails.pure_left (h g a)

end Lift

end ConLecheX86.Prove.F9.Lp
