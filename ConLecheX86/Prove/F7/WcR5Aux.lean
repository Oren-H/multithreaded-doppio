import ConLecheX86.Prove.F7.WhnfCoreLemmas
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.Prove.Env.View
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.M1.LinkBase
import ConLecheX86.M1.LinkIntern

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLeche

namespace ConLecheX86.Prove.F7.WhnfCore.R5Aux

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore

/-! ## Runs of the model -/

theorem bind_ok {α β : Type} {x : RM α} {f : α → RM β} {a : α} {σ σ' : RState} (h : x σ = .ok (a, σ')) :
    (x >>= f) σ = f a σ' := by
  show StateT.bind x f σ = _
  simp only [StateT.bind, h]
  rfl

theorem bind_congr_run {α β : Type} {x y : RM α} {f : α → RM β} {σ : RState} (hxy : x σ = y σ) :
    (x >>= f) σ = (y >>= f) σ := by
  show StateT.bind x f σ = StateT.bind y f σ
  simp only [StateT.bind, hxy]

theorem bind_err {α β : Type} {x : RM α} {f : α → RM β} {σ : RState} {s : Stop} (h : x σ = .error s) :
    (x >>= f) σ = .error s := by
  show StateT.bind x f σ = _
  simp only [StateT.bind, h]
  rfl

theorem readS_run {α : Type} {f : Store → Option α} {a : α} {σ : RState} (h : f σ.store = some a) :
    Red.readS f σ = .ok (a, σ) := by
  simp [Red.readS, h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure,
    Except.pure, Except.bind]

theorem appArgsArr_run {h : Handle} {L : List Handle} {σ : RState} (hL : Red.appArgsAccS σ.store h [] = some L) :
    Red.appArgsArr h σ = .ok (L.toArray, σ) := by
  unfold Red.appArgsArr Red.appArgs
  rw [bind_ok (readS_run hL)]
  rfl

theorem runW_some {α : Type} {f : Store → Option (α × Store)} {a : α} {st' : Store} {σ : RState}
    (h : f σ.store = some (a, st')) : Red.runW f σ = .ok (a, { σ with store := st' }) := by
  simp [Red.runW, h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set,
    StateT.set, Pure.pure, StateT.pure, Except.pure, Except.bind]

theorem runW_none {α : Type} {f : Store → Option (α × Store)} {σ : RState}
    (h : f σ.store = none) : Red.runW f σ = .error .exhausted := by
  simp [Red.runW, h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, Except.pure,
    Except.bind, throw, throwThe, MonadExceptOf.throw, StateT.lift]

/-! ## The store facts of interning one application at a time (after the model fork's `NL`) -/

section Store

open ConLecheX86.Link

abbrev DE (st : Store) (h : Handle) : Prop := (st.decodeE h).isSome = true

theorem viewE_ext {st st' : Store} (hx : Store.Ext st st') {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : st'.viewE? h = some v := by
  unfold Store.viewE? Store.node? at *
  cases hn : st.nodes[h]? with
  | none => simp [hn] at hv
  | some ent => rw [hx.nodes h ent hn]; simpa [hn] using hv

theorem lsLen_ext {st st' : Store} (hx : Store.Ext st st') {h : Handle} {n : Nat}
    (hv : st.lsLen? h = some n) : st'.lsLen? h = some n := by
  unfold Store.lsLen? Store.viewLs? Store.node? at *
  cases hn : st.nodes[h]? with
  | none => simp [hn] at hv
  | some ent => rw [hx.nodes h ent hn]; simpa [hn] using hv

theorem appFnS_ext {st st' : Store} (hx : Store.Ext st st') :
    ∀ h r, Red.appFnS st h = some r → Red.appFnS st' h = some r := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro r hr
  rw [Red.appFnS] at hr ⊢
  cases hv : st.viewE? h with
  | none => simp [hv] at hr
  | some v =>
    rw [hv] at hr
    rw [viewE_ext hx hv]
    cases v with
    | app f a =>
      by_cases hf : f < h
      · simp only [hf, ↓reduceIte] at hr ⊢
        exact ih f hf r hr
      · simp [hf] at hr
    | _ => exact hr

theorem numArgsS_ext {st st' : Store} (hx : Store.Ext st st') :
    ∀ h n r, Red.numArgsS st h n = some r → Red.numArgsS st' h n = some r := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro n r hr
  rw [Red.numArgsS] at hr ⊢
  cases hv : st.viewE? h with
  | none => simp [hv] at hr
  | some v =>
    rw [hv] at hr
    rw [viewE_ext hx hv]
    cases v with
    | app f a =>
      by_cases hf : f < h
      · simp only [hf, ↓reduceIte] at hr ⊢
        exact ih f hf _ r hr
      · simp [hf] at hr
    | _ => exact hr

theorem appArgsAccS_ext {st st' : Store} (hx : Store.Ext st st') :
    ∀ h acc r, Red.appArgsAccS st h acc = some r → Red.appArgsAccS st' h acc = some r := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro acc r hr
  rw [Red.appArgsAccS] at hr ⊢
  cases hv : st.viewE? h with
  | none => simp [hv] at hr
  | some v =>
    rw [hv] at hr
    rw [viewE_ext hx hv]
    cases v with
    | app f a =>
      by_cases hf : f < h
      · simp only [hf, ↓reduceIte] at hr ⊢
        exact ih f hf _ r hr
      · simp [hf] at hr
    | _ => exact hr

theorem numArgsS_add (st : Store) : ∀ h n, Red.numArgsS st h n = (Red.numArgsS st h 0).map (· + n) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro n
  rw [Red.numArgsS, Red.numArgsS]
  cases hv : st.viewE? h with
  | none => rfl
  | some v =>
    cases v with
    | app f a =>
      by_cases hf : f < h
      · simp only [hf, ↓reduceIte]
        rw [ih f hf (n + 1), ih f hf 1, Option.map_map]
        congr 1
        funext x
        simp only [Function.comp]
        omega
      · simp [hf]
    | _ => simp

theorem appFnS_app {st : Store} {fa v a : Handle} (hv : st.viewE? fa = some (.app v a)) (hlt : v < fa) :
    Red.appFnS st fa = Red.appFnS st v := by
  conv => lhs; rw [Red.appFnS, hv]
  simp [hlt]

theorem numArgsS_app {st : Store} {fa v a : Handle} (hv : st.viewE? fa = some (.app v a)) (hlt : v < fa) :
    Red.numArgsS st fa 0 = (Red.numArgsS st v 0).map (· + 1) := by
  conv => lhs; rw [Red.numArgsS, hv]
  simp only [hlt, ↓reduceIte]
  exact numArgsS_add st v 1

theorem DE_of_live {st : Store} (hwf : st.WF) {h : Handle} (hl : (st.viewE? h).isSome = true) : DE st h := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hl
  have hn : st.node? h = some (.e w) := by
    unfold Store.viewE? at hw
    cases hn : st.node? h with
    | none => rw [hn] at hw; cases hw
    | some x =>
      rw [hn] at hw
      cases x <;> simp at hw
      rw [hw]
  exact hwf.decodes_of_node hn

theorem mkApp_ok {σ σ1 : RState} {v a fa : Handle} (hwf : σ.store.WF) (hdv : DE σ.store v)
    (hda : DE σ.store a) (hm : Red.mkApp v a σ = .ok (fa, σ1)) :
    σ1.store.WF ∧ Store.Ext σ.store σ1.store ∧ σ1.store.decl = σ.store.decl ∧
      σ1.store.viewE? fa = some (.app v a) ∧ v < fa := by
  cases hi : σ.store.internE (.app v a) with
  | none =>
    have := runW_none (f := (·.internE (.app v a))) (σ := σ) hi
    unfold Red.mkApp Red.mkE at hm
    rw [this] at hm
    cases hm
  | some p =>
    obtain ⟨h, st'⟩ := p
    have := runW_some (f := (·.internE (.app v a))) (σ := σ) hi
    unfold Red.mkApp Red.mkE at hm
    rw [this] at hm
    simp only [Except.ok.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨hwf', hX, hN, -⟩ := intern_spec (v := .e (.app v a)) hwf
      (by simp only [Store.KidsOK]; exact ⟨hdv, hda⟩) hi
    refine ⟨hwf', hX, ?_, viewE_of_node hN, hwf'.kids_lt hN v (by simp [Node.kids])⟩
    rcases intern_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
    · rfl
    · rfl

/-- **`mkAppRange` from `i` to `j`**: the store only grows, keeps its declarations and stays well formed; the
result has the head of `v` and `j - i` more arguments, and is an application when `i < j`. -/
theorem mar_spec {args : Array Handle} {j : Nat} :
    ∀ n i (σ σ' : RState) (v r : Handle), j - i = n → j ≤ args.size → σ.store.WF →
      (∀ a ∈ args.toList, (σ.store.viewE? a).isSome = true) → (σ.store.viewE? v).isSome = true →
      Red.mkAppRange v args i j σ = .ok (r, σ') →
      σ'.store.WF ∧ Store.Ext σ.store σ'.store ∧ σ'.store.decl = σ.store.decl ∧
        (∀ H, Red.appFnS σ.store v = some H → Red.appFnS σ'.store r = some H) ∧
        (∀ c, Red.numArgsS σ.store v 0 = some c → Red.numArgsS σ'.store r 0 = some (c + (j - i))) ∧
        (σ'.store.viewE? r).isSome = true ∧ (i < j → ∃ a b, σ'.store.viewE? r = some (.app a b)) := by
  intro n
  induction n with
  | zero =>
    intro i σ σ' v r hn _ hwf _ hv hm
    rw [Red.mkAppRange, dite_eq_right (by omega)] at hm
    cases hm
    refine ⟨hwf, Store.Ext.refl _, rfl, fun H h => h, fun c h => by rw [h]; congr 1; omega, hv,
      fun h => by omega⟩
  | succ n ih =>
    intro i σ σ' v r hn hj hwf hlive hv hm
    have hi : i < j ∧ i < args.size := ⟨by omega, by omega⟩
    rw [Red.mkAppRange, dite_eq_left hi] at hm
    cases h1 : Red.mkApp v args[i] σ with
    | error e => rw [bind_err h1] at hm; cases hm
    | ok p =>
      obtain ⟨fa, σ1⟩ := p
      rw [bind_ok h1] at hm
      have hda : DE σ.store args[i] := DE_of_live hwf (hlive _ (by simp))
      obtain ⟨hwf1, hX, hdecl, hvfa, hlt⟩ := mkApp_ok hwf (DE_of_live hwf hv) hda h1
      have hlive1 : ∀ a ∈ args.toList, (σ1.store.viewE? a).isSome = true := by
        intro a ha
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hlive a ha)
        rw [viewE_ext hX hw]; rfl
      obtain ⟨hwf2, hX2, hd2, hA2, hN2, hv2, -⟩ :=
        ih (i + 1) σ1 σ' fa r (by omega) hj hwf1 hlive1 (by rw [hvfa]; rfl) hm
      refine ⟨hwf2, hX.trans hX2, hd2.trans hdecl, ?_, ?_, hv2, ?_⟩
      · intro H hH
        apply hA2
        rw [appFnS_app hvfa hlt]
        exact appFnS_ext hX _ _ hH
      · intro c hc
        rw [hN2 (c + 1) (by rw [numArgsS_app hvfa hlt, numArgsS_ext hX _ _ _ hc]; rfl)]
        congr 1; omega
      · intro _
        by_cases hk : i + 1 < j
        · exact (ih (i + 1) σ1 σ' fa r (by omega) hj hwf1 hlive1 (by rw [hvfa]; rfl) hm).2.2.2.2.2.2 hk
        · have hz : j - (i + 1) = 0 := by omega
          rw [Red.mkAppRange, dite_eq_right (by omega)] at hm
          cases hm
          exact ⟨_, _, hvfa⟩

theorem live_of_decodeE {st : Store} {h : Handle} (hs : (st.decodeE h).isSome) : LiveE st h := by
  unfold LiveE
  cases hv : st.viewE? h with
  | none => rw [Store.decodeE.eq_def, hv] at hs; simp at hs
  | some _ => rfl

theorem app_live {st : Store} (hwf : st.WF) {h f a : Handle} (hv : st.viewE? h = some (.app f a)) :
    LiveE st f ∧ LiveE st a := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hs
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨F, A, hF, hA, -⟩ := ConLecheX86.Link.opt2_eq_some.1 hE
  exact ⟨live_of_decodeE (by rw [hF]; rfl), live_of_decodeE (by rw [hA]; rfl)⟩

/-- The arguments of a spine: as many as `numArgsS` counts, every one live. -/
theorem spine_args {st : Store} (hwf : st.WF) (h : Handle) : ∀ (acc L : List Handle),
    Red.appArgsAccS st h acc = some L → (∀ a ∈ acc, LiveE st a) →
      ∃ j, Red.numArgsS st h 0 = some j ∧ L.length = j + acc.length ∧ (∀ a ∈ L, LiveE st a) := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc L hL hacc
    cases hv : st.viewE? h with
    | none => rw [Red.appArgsAccS, hv] at hL; cases hL
    | some v =>
      by_cases hav : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hav
        by_cases hf : f < h
        · rw [ConLecheX86.Prove.F5.Spine.appArgsAccS_app hv hf] at hL
          have ha := (app_live hwf hv).2
          obtain ⟨j, hj, hlen, hlv⟩ := ih f hf (a :: acc) L hL (by
            intro b hb
            rcases List.mem_cons.1 hb with rfl | hb
            · exact ha
            · exact hacc b hb)
          refine ⟨j + 1, ?_, ?_, hlv⟩
          · rw [ConLecheX86.Prove.F5.Spine.numArgsS_app hv hf, ConLecheX86.Prove.F5.Spine.numArgsS_shift, hj]; rfl
          · rw [hlen]; simp only [List.length_cons]; omega
        · rw [Red.appArgsAccS, hv] at hL; simp [hf] at hL
      · have hna : ∀ f a, v ≠ .app f a := fun f a he => hav ⟨f, a, he⟩
        rw [ConLecheX86.Prove.F5.Spine.appArgsAccS_other hv hna] at hL
        cases hL
        exact ⟨0, ConLecheX86.Prove.F5.Spine.numArgsS_other hv hna 0, by simp, hacc⟩

/-- A spine has at most as many arguments as its handle. -/
theorem numArgsS_le {st : Store} (h : Handle) : ∀ j, Red.numArgsS st h 0 = some j → j ≤ h := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro j hj
    rcases ConLecheX86.Prove.F5.Spine.numArgsS_cases hj with ⟨_, _, _, rfl⟩ | ⟨f, a, _, hf, h1, hj'⟩
    · exact Nat.zero_le _
    · have := ih f hf _ hj'; omega

end Store

/-! ## Numbers, the stack, the frame (after R2, R4) -/

theorem toNat_sub_of_le {a : BitVec 64} {n : Nat} (h : n ≤ a.toNat) : (a - BitVec.ofNat 64 n).toNat = a.toNat - n := by
  have := a.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]; omega

theorem fb_toNat {t : MachineData} (h : 120 ≤ t.regs.rsp.toBitVec.toNat) :
    (fb t).toNat = t.regs.rsp.toBitVec.toNat - 120 := by
  unfold fb; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem pk_toNat {t : MachineData} {P : List Handle} (h : 16 * P.length + 120 ≤ t.regs.rsp.toBitVec.toNat) :
    (pk t P).toNat = t.regs.rsp.toBitVec.toNat - 120 - 16 * P.length := by
  unfold pk
  have := fb_toNat (t := t) (by omega)
  have hP : 16 * P.length < 2 ^ 64 := by have := t.regs.rsp.toBitVec.isLt; omega
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, this]
  omega

theorem stack_sub [XHost] {lo r r' : BitVec 64} (h : StackArea lo r) (h1 : lo.toNat ≤ r'.toNat)
    (h2 : r'.toNat ≤ r.toNat) : StackArea lo r' := by
  obtain ⟨h0, hr, hw⟩ := h
  refine ⟨h1, by omega, hw.within ?_⟩
  rw [BitVec.sub_self, BitVec.toNat_zero]; omega

theorem stack_rd [XHost] {lo r a : BitVec 64} {n : Nat} (h : StackArea lo r) (h1 : lo.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ r.toNat + 8) : RdOK a n := by
  obtain ⟨h0, hr, hw⟩ := h
  refine RdOK.within_wr hw ?_
  have := a.isLt; have := lo.isLt
  simp only [BitVec.toNat_sub]; omega

theorem wr_in [XHost] {lo r a : BitVec 64} {n : Nat} (h : StackArea lo r) (h1 : lo.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ r.toNat + 8) : WrOK a n := by
  refine h.2.2.within ?_
  rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using h1)]
  omega

theorem hs_size (ws : List (BitVec 32)) : (hs ws).size = ws.length := by simp [hs]

theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem sat_swap {m : DataMem} {A X Y Rst : SepProp} (hm : m ⊨ A) (h1 : A ⊢ X ∗ Rst) (h2 : X ⊢ Y) :
    m ⊨ Y ∗ Rst :=
  SepProp.Satisfies.mono (SepProp.entails_trans h1 (sepConj_mono_left h2)) hm

theorem wpS_subst [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : DataMem → Prop} (s' : MachineData) (hs : s = s') (h : wpS rest Q E s' M) :
    wpS rest Q E s M := hs ▸ h

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- A region of `4k` bytes opened as `k` u32 cells of some contents. -/
theorem wpS_open_words [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {B : BitVec 64} {k : Nat}
    (he : P ⊢ memRegion B (4 * k) ∗ F) (hb : B.toNat + 4 * k ≤ 2 ^ 64)
    (h : ∀ old : List (BitVec 32), old.length = k →
      wpS p Q E s (SepProp.Satisfies (ConLecheX86.Prove.Store.pointsToWords32 B old ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have hm' := SepProp.Satisfies.mono (SepProp.entails_trans he (sepConj_mono_left (region_words32 hb))) hm
  rw [sepExists_sepConj] at hm'
  obtain ⟨hp, ⟨old, hold⟩, hk⟩ := hm'
  change ((⌜old.length = k⌝ ∗ ConLecheX86.Prove.Store.pointsToWords32 B old) ∗ F).holds hp at hold
  rw [sepConj_assoc, pure_sepConj] at hold
  exact h old hold.1 m ⟨hp, hold.2, hk⟩

/-- The block `whnf_core__nl` (`c16`) inside the function. -/
theorem nl_infix [XHost] {k : Nat} (hk : XInfixAt code k) :
    XInfixAt c16 (k + List.length c0 + List.length c1 + List.length c2 + List.length c3 + List.length c4 +
      List.length c5 + List.length c6 + List.length c7 + List.length c8 + List.length c9 + List.length c10 +
      List.length c11 + List.length c12 + List.length c13 + List.length c14 + List.length c15) := by
  have hk' : XInfixAt (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13 ++
    c14 ++ c15 ++ c16 ++ c17 ++ c18 ++ c19 ++ c20 ++ c21 ++ c22 ++ c23 ++ c24 ++ c25 ++ c26 ++ c27 ++ c28 ++ c29 ++
    c30 ++ c31 ++ c32 ++ c33 ++ c34) k := hk
  exact infix_right_at (infix_append_left (infix_append_left (infix_append_left (infix_append_left
    (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left
    (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left
    (infix_append_left (infix_append_left (infix_append_left (infix_append_left hk'))))))))))))))))))
    (by simp only [List.length_append, Nat.add_assoc])

/-- The block `whnf_core__acc` (`c19`) inside the function. -/
theorem acc_infix [XHost] {k : Nat} (hk : XInfixAt code k) :
    XInfixAt c19 (k + List.length c0 + List.length c1 + List.length c2 + List.length c3 + List.length c4 +
      List.length c5 + List.length c6 + List.length c7 + List.length c8 + List.length c9 + List.length c10 +
      List.length c11 + List.length c12 + List.length c13 + List.length c14 + List.length c15 + List.length c16 +
      List.length c17 + List.length c18) := by
  have hk' : XInfixAt (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13 ++
    c14 ++ c15 ++ c16 ++ c17 ++ c18 ++ c19 ++ c20 ++ c21 ++ c22 ++ c23 ++ c24 ++ c25 ++ c26 ++ c27 ++ c28 ++ c29 ++
    c30 ++ c31 ++ c32 ++ c33 ++ c34) k := hk
  exact infix_right_at (infix_append_left (infix_append_left (infix_append_left (infix_append_left
    (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left
    (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left
    (infix_append_left hk')))))))))))))))
    (by simp only [List.length_append, Nat.add_assoc])

theorem hi32_fld (w : BitVec 64) : BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32)) = BitVec.ofNat 64 (fld w 32 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Store.fld,
    Nat.shiftRight_eq_div_pow] <;> omega

theorem lo32_fld (w : BitVec 64) : BitVec.setWidth 64 (BitVec.setWidth 32 w) = BitVec.ofNat 64 (fld w 0 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Store.fld, Nat.pow_zero, Nat.div_one] <;> omega

theorem byte_eq {w : BitVec 64} {c : Nat} (hc : c < 256) (h : BitVec.setWidth 8 w = BitVec.ofNat 8 c) :
    fld w 0 8 = c := by
  rw [← ConLecheX86.Prove.F5.Spine.tag_byte, h, BitVec.toNat_ofNat]; omega

theorem byte_ne {w : BitVec 64} {c : Nat} (hc : c < 256) (h : (BitVec.setWidth 8 w == BitVec.ofNat 8 c) = false)
    (hf : fld w 0 8 = c) : False := by
  have : BitVec.setWidth 8 w = BitVec.ofNat 8 c := by
    apply BitVec.eq_of_toNat_eq
    rw [ConLecheX86.Prove.F5.Spine.tag_byte, hf, BitVec.toNat_ofNat]; omega
  rw [this] at h; simp at h

theorem idx8 {ob : BitVec 64} {o : Nat} (h : ob.toNat = o) (ho : o < 2 ^ 61) : (ob * 8#64).toNat / 8 = o := by
  rw [BitVec.toNat_mul, h, BitVec.toNat_ofNat]; omega

theorem fld_lt (w : BitVec 64) (lo n : Nat) : fld w lo n < 2 ^ n := by
  unfold Store.fld; exact Nat.mod_lt _ (Nat.two_pow_pos n)

theorem ls_len_lt {st : Store} (hwf : st.WF) {us : Handle} {L : List Handle} (hl : st.viewLs? us = some L) :
    L.length < 2 ^ 33 := by
  obtain ⟨ent, hent, hev⟩ := node?_eq_some (ConLecheX86.Link.node?_of_viewLs hl)
  obtain ⟨-, h1⟩ := hwf.span us ent hent
  have h3 := hwf.top_le
  have h4 := hwf.cap_le
  have h5 : ent.node.words = 2 + (L.length + 1) / 2 := by rw [hev]; rfl
  simp only [Handle] at h1
  omega

/-! ## Store and environment facts (after R3, R4) -/

theorem const_of_tag {v : NodeE} (h : tagOf (.e v) = 4) : ∃ cn us, v = .const cn us := by
  cases v <;> simp [tagOf] at h ⊢

/-- The level list of a live constant node is a level-list node. -/
theorem const_us {st : Store} (hwf : st.WF) {h c us : Handle} (hv : st.viewE? h = some (.const c us)) :
    ∃ L, st.viewLs? us = some L := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE
  obtain ⟨N, U, -, hU, -⟩ := ConLecheX86.Link.opt2_eq_some.1 hE
  unfold Store.decodeLs at hU
  cases hl : st.viewLs? us with
  | none => rw [hl] at hU; cases hU
  | some L => exact ⟨L, rfl⟩

/-- The name of a live constant node is a NAME node. -/
theorem const_name' {st : Store} (hwf : st.WF) {h c us : Handle} (hv : st.viewE? h = some (.const c us)) :
    ∃ v, st.node? c = some (.n v) := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE
  obtain ⟨N, U, hN, -, -⟩ := ConLecheX86.Link.opt2_eq_some.1 hE
  rw [Store.decodeN] at hN
  cases hvn : st.viewN? c with
  | none => rw [hvn] at hN; simp at hN
  | some v =>
    refine ⟨v, ?_⟩
    unfold Store.viewN? at hvn
    split at hvn
    · rename_i w hn; cases hvn; exact hn
    · cases hvn

/-- A level-list node's count word and place. -/
theorem ls_word {st : Store} {img : StoreImg} (hok : StoreImgOK st img) {us : Handle} {L : List Handle}
    (hl : st.viewLs? us = some L) :
    img.ws.getD (us + 1) 0 = BitVec.ofNat 64 L.length ∧ us + 2 ≤ img.ws.length ∧ us < 2 ^ 32 := by
  have hn := ConLecheX86.Link.node?_of_viewLs hl
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  obtain ⟨-, hF⟩ := hok.arena.node us ent hent
  have h1 := hok.wf.span us ent hent
  have h2 := two_le_words ent.node
  have h3 := hok.wf.top_le
  have h4 := hok.wf.cap_le
  have h5 := hok.arena.len
  rw [hev] at hF
  refine ⟨hF.1, ?_, ?_⟩ <;> simp only [Handle] at h1 ⊢ <;> omega

/-- **The constant `env_find` found is the one of that name.** -/
theorem findV_name {st : Store} {fe : EnvV} {img : StoreImg} {e : EnvImg} (hr : EnvRep st fe img e) {n : Handle}
    {c : CInfoH} (hf : fe.findV st n = some c) : c.cv.name = n := by
  unfold EnvV.findV at hf
  split at hf
  · rename_i c' hc'
    cases hf
    have := List.find?_some hc'
    simpa using this
  · unfold EnvT.findH at hf
    split at hf
    · rename_i i hi
      have hd : st.declOf n ≠ 0 := by rw [hi]; omega
      obtain ⟨v, hv⟩ := hr.decl_name n hd
      exact hr.name n v i c hv hi hf
    · cases hf

/-- The kind byte 6 is a recursor's. -/
theorem kind_rec {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hk : fld (ws.getD o 0) 0 8 = 6) : ∃ cv mI rP isK rules, c = .recInfo cv mI rP isK rules := by
  obtain ⟨-, -, -, -, hK⟩ := hc
  cases c with
  | recInfo cv mI rP isK rules => exact ⟨cv, mI, rP, isK, rules, rfl⟩
  | axiomInfo _ => simp only [KindAt] at hK; omega
  | defnInfo _ _ _ => simp only [KindAt] at hK; omega
  | thmInfo _ => simp only [KindAt] at hK; omega
  | indInfo _ _ => simp only [KindAt] at hK; omega
  | ctorInfo _ _ _ _ => simp only [KindAt] at hK; omega

/-- The eight state words of the environment's cells. -/
def EnvW3 (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb)

theorem crec_split3 [XHost] {st : Store} {fe : EnvV} {img : StoreImg} {e : EnvImg} {c : CInfoH}
    {rax rdx : BitVec 64} (S : BitVec 64) (hr : EnvRep st fe img e) (ha : EnvAcc e) (h : CRecAt e c rax rdx) :
    ∃ (base : BitVec 64) (ws : List (BitVec 64)) (lim o : Nat) (ob : BitVec 64) (Rest : SepProp),
      rax = base + ob * 8#64 ∧ ob.toNat = o ∧ rdx = base ∧ CRecOK ws lim o c ∧ lim ≤ ws.length ∧
      base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ RdOK base (8 * ws.length) ∧ EnvCells S e = (base ↦₆₄* ws) ∗ Rest := by
  have hob : ∀ o : Nat, o < 2 ^ 61 → (BitVec.ofNat 64 o).toNat = o ∧
      BitVec.ofNat 64 (8 * o) = BitVec.ofNat 64 o * 8#64 := by
    intro o ho
    refine ⟨by simp only [BitVec.toNat_ofNat]; omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_mul]
    omega
  obtain ⟨o, ⟨h1, h2, hc⟩ | ⟨h1, h2, hc⟩⟩ := h
  · have hl := hc.1
    have := hr.et_le
    have := hr.eb_geom
    obtain ⟨ho1, ho2⟩ := hob o (by omega)
    refine ⟨e.eb, e.ews, e.et, o, BitVec.ofNat 64 o,
      EnvW3 S e ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws),
      by rw [h1, ho2], ho1, h2, hc, hr.et_le, hr.eb_geom.2, RdOK.of_wr ha.1, ?_⟩
    simp only [EnvCells, EnvW3, sepConj_assoc]
    ac_rfl
  · have hl := hc.1
    have := hr.rt_le
    have := hr.rb_geom
    obtain ⟨ho1, ho2⟩ := hob o (by omega)
    refine ⟨e.rb, e.rws, e.rt, o, BitVec.ofNat 64 o,
      EnvW3 S e ∗ (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws),
      by rw [h1, ho2], ho1, h2, hc, hr.rt_le, (Nat.le_of_lt hr.rb_geom.2), RdOK.of_wr ha.2.2.2, ?_⟩
    simp only [EnvCells, EnvW3, sepConj_assoc]
    ac_rfl

theorem wpS_set_rax_rdx [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : DataMem → Prop} {a d : BitVec 64}
    (ha : s.regs.rax.toBitVec = a) (hd : s.regs.rdx.toBitVec = d)
    (h : wpS rest Q E { s with regs := { s.regs with rax := UInt64.ofBitVec a, rdx := UInt64.ofBitVec d } } M) :
    wpS rest Q E s M := by
  have e : { s with regs := { s.regs with rax := UInt64.ofBitVec a, rdx := UInt64.ofBitVec d } } = s := by
    rw [← ha, ← hd]
  rw [e] at h; exact h

theorem wpS_set_rax [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : DataMem → Prop} {a : BitVec 64} (ha : s.regs.rax.toBitVec = a)
    (h : wpS rest Q E { s with regs := { s.regs with rax := UInt64.ofBitVec a } } M) : wpS rest Q E s M := by
  have e : { s with regs := { s.regs with rax := UInt64.ofBitVec a } } = s := by rw [← ha]
  rw [e] at h; exact h

theorem wpS_set_rcx [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : DataMem → Prop} {a : BitVec 64} (ha : s.regs.rcx.toBitVec = a)
    (h : wpS rest Q E { s with regs := { s.regs with rcx := UInt64.ofBitVec a } } M) : wpS rest Q E s M := by
  have e : { s with regs := { s.regs with rcx := UInt64.ofBitVec a } } = s := by rw [← ha]
  rw [e] at h; exact h

theorem wpS_set_rsi [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : DataMem → Prop} {a : BitVec 64} (ha : s.regs.rsi.toBitVec = a)
    (h : wpS rest Q E { s with regs := { s.regs with rsi := UInt64.ofBitVec a } } M) : wpS rest Q E s M := by
  have e : { s with regs := { s.regs with rsi := UInt64.ofBitVec a } } = s := by rw [← ha]
  rw [e] at h; exact h

theorem wpS_set_rsp [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : DataMem → Prop} {a : BitVec 64} (ha : s.regs.rsp.toBitVec = a)
    (h : wpS rest Q E { s with regs := { s.regs with rsp := UInt64.ofBitVec a } } M) : wpS rest Q E s M := by
  have e : { s with regs := { s.regs with rsp := UInt64.ofBitVec a } } = s := by rw [← ha]
  rw [e] at h; exact h

/-- A spine buffer `B` of `n` bytes below `A`, given back: the stack region grows to `A` again. -/
theorem wpS_free_buf [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {lo A B : BitVec 64} {cs : List (BitVec 32)} {n : Nat}
    (he : P ⊢ ((ConLecheX86.Prove.Store.pointsToWords32 B cs ∗
      memRegion (B + BitVec.ofNat 64 (4 * cs.length)) (n - 4 * cs.length)) ∗ memRegion lo (B.toNat - lo.toNat)) ∗ F)
    (hAB : A - BitVec.ofNat 64 n = B) (hBn : B.toNat + n = A.toNat) (hlo : lo.toNat ≤ B.toNat)
    (hcs : 4 * cs.length ≤ n)
    (h : wpS p Q E s (SepProp.Satisfies (memRegion lo (A.toNat - lo.toNat) ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  refine wpS_ent (SepProp.entails_trans he (sepConj_mono_left ?_)) h
  have hA := A.isLt
  rw [memRegion_split_below (lo := lo) (r := A) (n := n) (by omega), hAB,
    show A.toNat - n - lo.toNat = B.toNat - lo.toNat by omega]
  exact sepConj_mono_left (buf_region (ws := cs) hcs (by omega))

/-! ## The model of the three ends of `whnf_core__nl` -/

section Model

variable {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {c : Bool} {m : Nat} {P : List Handle} {cur : Handle}

/-- No ι test holds: the spine applied, done. -/
theorem nl_acc_run {v r : Handle} {args : Array Handle} {σ σ1 : RState}
    (hacc : whnfAppH fe e k d v args 0 σ =
      (do let r ← Red.mkAppRange v args 0 args.size; pure (WhnfStepH.done r)) σ)
    (hm : Red.mkAppRange v args 0 args.size σ = .ok (r, σ1)) :
    nlRest fe e k d c m P cur v args σ = finH fe e c (pushKey (!c && !(r == cur)) cur P) r σ1 := by
  unfold nlRest
  rw [bind_congr_run hacc, bind_assoc, bind_ok hm]
  rfl

/-- The ι test holds at step `j = mI - nv` and ι answers `e''`: the rest of the spine on `e''`, the loop. -/
theorem nl_some_run {v cn us fa e'' r : Handle} {cv : CValH} {mI rP nv : Nat} {isK : Bool}
    {rules : List RecRuleH} {args : Array Handle} {L : List Handle} {σ σ1 σ2 σ3 : RState}
    (hpre : whnfAppH fe e k d v args 0 σ =
      (do
        let fa ← Red.mkAppRange v args 0 (mI - nv + 1)
        let fargs ← Red.appArgsArr fa
        match ← iotaRecH fe e k d cn us cv mI rP isK rules fargs with
        | some e'' => pure (WhnfStepH.cont (← Red.mkAppRange e'' args (mI - nv + 1) args.size))
        | none => whnfAppH fe e k d fa args (mI - nv + 1)) σ)
    (h1 : Red.mkAppRange v args 0 (mI - nv + 1) σ = .ok (fa, σ1))
    (h2 : Red.appArgsAccS σ1.store fa [] = some L)
    (h3 : iotaRecH fe e k d cn us cv mI rP isK rules L.toArray σ1 = .ok (some e'', σ2))
    (h4 : Red.mkAppRange e'' args (mI - nv + 1) args.size σ2 = .ok (r, σ3)) :
    nlRest fe e k d c m P cur v args σ = whnfCoreLoopH fe e k d c m (pushKey (!c) cur P) r σ3 := by
  unfold nlRest
  rw [bind_congr_run hpre]
  simp only [bind_assoc]
  rw [bind_ok h1, bind_ok (appArgsArr_run h2), bind_ok h3]
  simp only [bind_assoc]
  rw [bind_ok h4]
  rfl

/-- The ι test holds at step `j` and ι answers none: the rest of the spine on `fa`, done. -/
theorem nl_none_run {v cn us fa r : Handle} {cv : CValH} {mI rP nv : Nat} {isK : Bool}
    {rules : List RecRuleH} {args : Array Handle} {L : List Handle} {σ σ1 σ2 σ3 : RState}
    (hpre : whnfAppH fe e k d v args 0 σ =
      (do
        let fa ← Red.mkAppRange v args 0 (mI - nv + 1)
        let fargs ← Red.appArgsArr fa
        match ← iotaRecH fe e k d cn us cv mI rP isK rules fargs with
        | some e'' => pure (WhnfStepH.cont (← Red.mkAppRange e'' args (mI - nv + 1) args.size))
        | none => whnfAppH fe e k d fa args (mI - nv + 1)) σ)
    (h1 : Red.mkAppRange v args 0 (mI - nv + 1) σ = .ok (fa, σ1))
    (h2 : Red.appArgsAccS σ1.store fa [] = some L)
    (h3 : iotaRecH fe e k d cn us cv mI rP isK rules L.toArray σ1 = .ok (none, σ2))
    (hpost : whnfAppH fe e k d fa args (mI - nv + 1) σ2 =
      (do let r ← Red.mkAppRange fa args (mI - nv + 1) args.size; pure (WhnfStepH.done r)) σ2)
    (h4 : Red.mkAppRange fa args (mI - nv + 1) args.size σ2 = .ok (r, σ3)) :
    nlRest fe e k d c m P cur v args σ = finH fe e c (pushKey (!c && !(r == cur)) cur P) r σ3 := by
  unfold nlRest
  rw [bind_congr_run hpre]
  simp only [bind_assoc]
  rw [bind_ok h1, bind_ok (appArgsArr_run h2), bind_ok h3]
  show (whnfAppH fe e k d fa args (mI - nv + 1) >>= _) σ2 = _
  rw [bind_congr_run hpost, bind_assoc, bind_ok h4]
  rfl

end Model

section Region

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

theorem com_next {n f : Nat} {y : KArgs (KView.withEnv W) HFD} {t : MachineData} {σ : RState}
    {x : KImg (KView.withEnv W)} {φ : Nat} {P : List Handle} {sp : BitVec 64} {rest : RM Handle} {s : MachineData}
    (hC : Com W K n f y t σ x φ P sp rest s) {σ' : RState} {x' : KImg (KView.withEnv W)} {φ' : Nat}
    {P' : List Handle} {sp' : BitVec 64} {rest' : RM Handle} {s' : MachineData}
    (hsp : s'.regs.rsp.toBitVec = sp') (hbp : s'.regs.rbp = s.regs.rbp)
    (h12 : s'.regs.r12.toBitVec.toNat = P'.length) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = false) (hkept : Kept t s')
    (hal : sp'.toNat % 16 = 0) (hlim : y.lim.toNat ≤ sp'.toNat + 120) (hsppk : sp'.toNat ≤ (pk t P').toNat)
    (hP : 16 * P'.length + 120 ≤ t.regs.rsp.toBitVec.toNat) (hφ : φ' ≤ φ) (hmod : rest σ = rest' σ')
    (hrep : KRep (KView.withEnv W) y.fe x' σ') (hgeo : KGeom (KView.withEnv W) x x') (hext : σ.store.Ext σ'.store)
    (hlive : ∀ p ∈ P', LiveE σ'.store p) (hcheap : y.a.f = true → P' = []) :
    Com W K n f y t σ' x' φ' P' sp' rest' s' := by
  obtain ⟨h14t, h15t, hal8, harea, hslack, hlimt, hφtop, -, hbp0, -, h140, h150, -, -, -, -, -, -, hn, hyn, hφy,
    hmod0, -, hgeo0, hext0, hacc0, -, -⟩ := hC
  exact ⟨h14t, h15t, hal8, harea, hslack, hlimt, hφtop, hsp, by rw [hbp]; exact hbp0, h12, by rw [h14, h140],
    by rw [h15, h150], hdf, hkept, hal, hlim, hsppk, hP, hn, hyn, by omega, hmod0.trans hmod, hrep, hgeo0.trans hgeo,
    hext0.trans hext, hacc0.of_geom hgeo, hlive, hcheap⟩

/-- The target of the region `whnf_core__nl` entered at `s`. -/
abbrev NT (f : Nat) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState)
    (x : KImg (KView.withEnv W)) (φ m : Nat) (P : List Handle) (cur : Handle) (ws : List (BitVec 32)) (v : Nat)
    (s : MachineData) : MachineState → Prop :=
  (cuts W K (f + 1) y R ra t).Tgt ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t)
    ((cuts W K (f + 1) y R ra t).meas (.nl σ x φ m P cur ws v) s)

set_option maxHeartbeats 4000000 in
/-- **`whnf_core__acc`**: no ι test holds; `mk_app_n(v, A, 0, k)`, buffer A given back, `done_key`. -/
theorem acc_tail {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K N)
    (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState)
    (x : KImg (KView.withEnv W)) (φ m : Nat) (P : List Handle) (cur : Handle) (ws : List (BitVec 32)) (v : Nat)
    (f : Nat) (s : MachineData)
    (hC : Com W K (f + 1) f y t σ x φ P (pk t P - BitVec.ofNat 64 (bufSz ws.length))
      (nlRest y.fe y.e (K y.fe f y.e) y.a.d y.a.f m P cur v (hs ws)) s)
    (hbx : s.regs.rbx.toBitVec.toNat = cur) (hlcur : LiveE σ.store cur)
    (h13 : s.regs.r13.toBitVec = pk t P - BitVec.ofNat 64 (bufSz ws.length))
    (hlv : LiveE σ.store v) (hlws : ∀ w ∈ ws, LiveE σ.store w.toNat)
    (hmod : whnfAppH y.fe y.e (K y.fe f y.e) y.a.d v (hs ws) 0 σ =
      (do let r ← Red.mkAppRange v (hs ws) 0 (hs ws).size; pure (WhnfStepH.done r)) σ)
    (φ2 : Nat) (hφ2 : φ2 ≤ φ) (l : Loc) (h16 : l.w16.toNat = ws.length) (h24 : l.w24.toNat = bufSz ws.length)
    (h32 : l.w32.toNat = v)
    (s2 : MachineData) (hbp2 : s2.regs.rbp = s.regs.rbp) (hsp2 : s2.regs.rsp = s.regs.rsp)
    (h132 : s2.regs.r13 = s.regs.r13) (h142 : s2.regs.r14 = s.regs.r14) (h152 : s2.regs.r15 = s.regs.r15)
    (hbx2 : s2.regs.rbx = s.regs.rbx) (h122 : s2.regs.r12 = s.regs.r12) (hdf2 : s2.df = false)
    (hkept2 : Kept t s2) (mm : DataMem)
    (hm : mm ⊨ Fr ra t y.a.d y.a.f l P ∗ Buf (pk t P - BitVec.ofNat 64 (bufSz ws.length)) ws (bufSz ws.length) ∗
      (KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ2 y.e ∗
        memRegion y.lo ((pk t P - BitVec.ofNat 64 (bufSz ws.length)).toNat - y.lo.toNat)) ∗ R) :
    Runs (Kraken.Labels.label! "whnf_core__acc") { s2 with dmem := mm } (NT W K f y R ra t σ x φ m P cur ws v s) := by
  have hC0 := hC
  unfold NT
  obtain ⟨hS, hB, hal8, harea, hslack, hlimt, hφtop, hsp, hbp, h12, h14, h15, hdf, hkept, hal, hlim, hspk, hP120,
    -, hφn, hφ1, hmod0, hrep, hgeo, hext, hacc, hPl, hcP⟩ := hC
  have hb := acc_infix hk
  refine X86WP.Loop.region_enter_at hb (X86WP.Loop.label_head hb rfl) (X86WP.Loop.fall_key c19 _) hm ?_
  refine wpS_subst
    { s2 with regs := { s2.regs with rbp := s.regs.rbp, rsp := s.regs.rsp, r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15, rbx := s.regs.rbx, r12 := s.regs.r12 } }
    (by rw [← hbp2, ← hsp2, ← h132, ← h142, ← h152, ← hbx2, ← h122]) ?_
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hslk : cStackSlack = 1048576 := rfl
  have hbsz : bufSz ws.length < 2 ^ 64 := h24 ▸ l.w24.isLt
  have hpkN := pk_toNat hP120
  have h4 := bufSz_ge ws.length
  have hA : s.regs.rsp.toBitVec.toNat + bufSz ws.length = (pk t P).toNat := by
    have key : (pk t P - BitVec.ofNat 64 (bufSz ws.length)).toNat =
        (2 ^ 64 - bufSz ws.length + (pk t P).toNat) % 2 ^ 64 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbsz]
    have := (pk t P).isLt
    rw [hsp, key]; rw [key] at hspk; omega
  have hBw : WrOK s.regs.r15.toBitVec (8 * x.img.ws.length) := by rw [h15']; exact hacc.1.2.1
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14']; exact hacc.1.1
  obtain ⟨hfr, hfw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard (by omega)
  have hfw' : WrOK s.regs.rbp.toBitVec 128 := by rw [hbp]; exact hfw
  have hfr' : RdOK s.regs.rbp.toBitVec 128 := by rw [hbp]; exact hfr
  clear hfw hfr
  have hv32 : v < 2 ^ 32 := hlv.lt32 hrep.1.wf
  have h13' : s.regs.r13.toBitVec = s.regs.rsp.toBitVec := by rw [h13, hsp]
  rw [← hsp] at hal hlim hspk
  rw [← hsp]
  simp only [Fr, LocCells, Buf]
  rw [← hbp]
  xrun hk
  wcallK H.mkn with (⟨y.S, y.B, y.fe, x, σ, φ2, y.e, y.lo, y.lim, ⟨v, s.regs.rsp.toBitVec, ws, 0, ws.length⟩⟩ :
    KArgs (KView.withEnv W) MA) (frame := F1)
  case hmem =>
    simp only [KAt, MA.xcells]
    xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs =>
    refine ⟨Whnf.zext32 h32 hv32, h13', rfl, h16, Nat.zero_le _, Nat.le_refl _, ?_, hlv, hlws⟩
    show s.regs.rsp.toBitVec.toNat + 4 * ws.length < 2 ^ 64
    have := (pk t P).isLt
    omega
  case hrep => exact hrep
  case hn => show φ2 ≤ fuelTop; omega
  case htop => show φ2 ≤ fuelTop; omega
  case hlo => exact hslack
  case hneed => show y.lo.toNat + N.nm + 8 ≤ s.regs.rsp.toBitVec.toNat; have := H.hnm; omega
  case hacc => exact hacc
  case hxacc => show RdOK s.regs.rsp.toBitVec (4 * ws.length); exact stack_rd harea (by omega) (by omega)
  case harea =>
    show StackArea y.lo (s.regs.rsp.toBitVec - 8#64)
    refine stack_sub harea ?_ ?_ <;> rw [toNat_sub_of_le (by omega)] <;> omega
  case hal => exact hal
  case hdf => exact hdf2
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' h14 h15 hkept2 (end_any hm' (by xent))))
  case hret =>
    intro s3 r σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3
    obtain ⟨hr3, hl3⟩ := hres3
    have hr3' : s3.regs.rax.toBitVec.toNat = r := hr3
    have hφ3' : φ3 ≤ φ := Nat.le_trans hφ3 hφ2
    have hm3' : Red.mkAppRange v (hs ws) 0 (hs ws).size σ = .ok (r, σ3) := by rw [hs_size]; exact hm3
    have hmodel := nl_acc_run (c := y.a.f) (m := m) (P := P) (cur := cur) hmod hm3'
    have hrsp' : l.w24 + s.regs.rsp.toBitVec = pk t P := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, h24]; have := (pk t P).isLt; omega
    simp only [KAt, MA.xcells]
    xrun hk
    xcut (.donek σ3 x3 φ3 P cur r)
    · refine ⟨f, com_next W K hC0 hrsp' rfl h12 rfl rfl rfl hkept2 (by omega) (by omega) (Nat.le_refl _) hP120 hφ3'
        hmodel hrep3 hgeo3 hext3 (fun p hp => (hPl p hp).ext hext3) hcP, hbx, hr3', hlcur.ext hext3, hl3⟩
    · refine ⟨l, ?_⟩
      have hbuf : (ConLecheX86.Prove.Store.pointsToWords32 s.regs.rsp.toBitVec ws ∗ memRegion (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * ws.length))
          (bufSz ws.length - 4 * ws.length)) ⊢ memRegion s.regs.rsp.toBitVec (bufSz ws.length) :=
        buf_region h4 (by have := (pk t P).isLt; omega)
      have hm2 := sat_swap hm (by xent) hbuf
      rw [memRegion_split_below (n := bufSz ws.length) (by omega), ← hsp,
        show (pk t P).toNat - bufSz ws.length - y.lo.toNat = s.regs.rsp.toBitVec.toNat - y.lo.toNat by omega]
      simp only [Fr, LocCells]
      rw [← hbp]
      xsep hm2
    · show φ3 * 2 ^ 66 + (2 ^ 64 + 2) < φ * 2 ^ 66 + (2 ^ 64 + 4)
      omega

/-- `acc_tail` as an exit to `whnf_core__acc` (the state `s2` named by the exit). -/
theorem acc_exit {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K N)
    (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState)
    (x : KImg (KView.withEnv W)) (φ m : Nat) (P : List Handle) (cur : Handle) (ws : List (BitVec 32)) (v : Nat)
    (f : Nat) (s : MachineData)
    (hC : Com W K (f + 1) f y t σ x φ P (pk t P - BitVec.ofNat 64 (bufSz ws.length))
      (nlRest y.fe y.e (K y.fe f y.e) y.a.d y.a.f m P cur v (hs ws)) s)
    (hbx : s.regs.rbx.toBitVec.toNat = cur) (hlcur : LiveE σ.store cur)
    (h13 : s.regs.r13.toBitVec = pk t P - BitVec.ofNat 64 (bufSz ws.length))
    (hlv : LiveE σ.store v) (hlws : ∀ w ∈ ws, LiveE σ.store w.toNat)
    (hmod : whnfAppH y.fe y.e (K y.fe f y.e) y.a.d v (hs ws) 0 σ =
      (do let r ← Red.mkAppRange v (hs ws) 0 (hs ws).size; pure (WhnfStepH.done r)) σ)
    (φ2 : Nat) (hφ2 : φ2 ≤ φ) (l : Loc) (h16 : l.w16.toNat = ws.length) (h24 : l.w24.toNat = bufSz ws.length)
    (h32 : l.w32.toNat = v)
    (s2 : MachineData) (hbp2 : s2.regs.rbp = s.regs.rbp) (hsp2 : s2.regs.rsp = s.regs.rsp)
    (h132 : s2.regs.r13 = s.regs.r13) (h142 : s2.regs.r14 = s.regs.r14) (h152 : s2.regs.r15 = s.regs.r15)
    (hbx2 : s2.regs.rbx = s.regs.rbx) (h122 : s2.regs.r12 = s.regs.r12) (hdf2 : s2.df = false)
    (hkept2 : Kept t s2) (M : DataMem → Prop)
    (hM : ∀ mm, M mm → mm ⊨ Fr ra t y.a.d y.a.f l P ∗ Buf (pk t P - BitVec.ofNat 64 (bufSz ws.length)) ws (bufSz ws.length) ∗
      (KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ2 y.e ∗
        memRegion y.lo ((pk t P - BitVec.ofNat 64 (bufSz ws.length)).toNat - y.lo.toNat)) ∗ R) :
    ExitS (fun a s' => Runs a s' (NT W K f y R ra t σ x φ m P cur ws v s)) (Kraken.Labels.label! "whnf_core__acc") s2
      M :=
  fun mm hmm => acc_tail W K hk H y R ra t σ x φ m P cur ws v f s hC hbx hlcur h13 hlv hlws hmod φ2 hφ2 l h16 h24 h32
    s2 hbp2 hsp2 h132 h142 h152 hbx2 h122 hdf2 hkept2 mm (hM mm hmm)

end Region

end ConLecheX86.Prove.F7.WhnfCore.R5Aux
