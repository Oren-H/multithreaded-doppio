module

public import ConLecheX86.F2.Models.Head.HotHead
public import ConLecheX86.F2.Models.Head.HotKept
public import ConLecheX86.F2.Models.LamWantedKept
import ConLecheX86.M3b.Final
import ConLecheX86.M2.MaskExt
import ConLeche.Verify.Shift

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.M3c ConLecheX86.Link.Kept

variable {P env : Env} {fe : EnvV} {eager : Bool}

/-! ## The piece -/

theorem hasFvar_mkAppN : ∀ (as : List Expr) (f : Expr), (Expr.mkAppN f as).hasFvar = false ↔ f.hasFvar = false ∧ ∀ a ∈ as, a.hasFvar = false
  | [], f => ⟨fun h => ⟨h, fun _ h => absurd h List.not_mem_nil⟩, fun h => h.1⟩
  | a :: as, f => by
    show (Expr.mkAppN (.app f a) as).hasFvar = false ↔ _
    rw [hasFvar_mkAppN as]
    simp only [Expr.hasFvar, Bool.or_eq_false_iff, List.mem_cons, forall_eq_or_imp, and_assoc]

theorem bounded_mkAppN {k : Nat} : ∀ (as : List Expr) (f : Expr),
    (Expr.mkAppN f as).looseBVarsBounded k = true ↔ f.looseBVarsBounded k = true ∧ ∀ a ∈ as, a.looseBVarsBounded k = true
  | [], f => ⟨fun h => ⟨h, fun _ h => absurd h List.not_mem_nil⟩, fun h => h.1⟩
  | a :: as, f => by
    show (Expr.mkAppN (.app f a) as).looseBVarsBounded k = true ↔ _
    rw [bounded_mkAppN as]
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, and_assoc]

theorem decodeE_view_app {st : Store} (hwf : st.WF) {h f a : Handle} {E : Expr} (hd : st.decodeE h = some E) (hv : st.viewE? h = some (.app f a)) :
    ∃ F A, E = .app F A ∧ st.decodeE f = some F ∧ st.decodeE a = some A := by
  have h1 := decodeE_of_view hwf hv
  simp only at h1
  rw [hd] at h1
  obtain ⟨x, y, hx, hy, he⟩ := opt2_eq_some.mp h1.symm
  exact ⟨x, y, he.symm, hx, hy⟩

theorem decodeE_view_const {st : Store} (hwf : st.WF) {h n us : Handle} {E : Expr} (hd : st.decodeE h = some E) (hv : st.viewE? h = some (.const n us)) :
    ∃ K US, E = .const K US ∧ st.decodeN n = some K ∧ st.decodeLs us = some US := by
  have h1 := decodeE_of_view hwf hv
  simp only at h1
  rw [hd] at h1
  obtain ⟨x, y, hx, hy, he⟩ := opt2_eq_some.mp h1.symm
  exact ⟨x, y, he.symm, hx, hy⟩

/-- **The spine**: the head, the arguments, and how many of the last ones may hold a variable. -/
theorem headSpine_spec {st : Store} (hwf : st.WF) : ∀ (n : Nat) {e : Handle} {as : List Handle} {m : Nat} {h : Handle} {bs : List Handle} {m' : Nat} {EE : Expr},
    headSpine st n e as m = some (h, bs, m') → st.decodeE e = some EE →
    ∃ (H : Expr) (cs : List Handle) (CS : List Expr) (j : Nat), st.decodeE h = some H ∧ bs = cs ++ as ∧ cs.map st.decodeE = CS.map some ∧ EE = Expr.mkAppN H CS ∧
      m' = m + j ∧ j ≤ CS.length ∧ ∀ a ∈ CS.take (CS.length - j), a.hasFvar = false := by
  have atHead : ∀ {e : Handle} {as : List Handle} {m : Nat} {h : Handle} {bs : List Handle} {m' : Nat} {EE : Expr}, some (e, as, m) = some (h, bs, m') →
      st.decodeE e = some EE → ∃ (H : Expr) (cs : List Handle) (CS : List Expr) (j : Nat), st.decodeE h = some H ∧ bs = cs ++ as ∧ cs.map st.decodeE = CS.map some ∧
        EE = Expr.mkAppN H CS ∧ m' = m + j ∧ j ≤ CS.length ∧ ∀ a ∈ CS.take (CS.length - j), a.hasFvar = false := fun h hd => by
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, [], [], 0, hd, rfl, rfl, rfl, rfl, Nat.le_refl _, fun a h => by simp at h⟩
  intro n
  induction n with
  | zero =>
    intro e as m h bs m' EE hr hd
    rw [headSpine] at hr
    split at hr
    · exact nomatch hr
    · exact atHead hr hd
  | succ n ih =>
    intro e as m h bs m' EE hr hd
    rw [headSpine] at hr
    split at hr
    · rename_i f a hv
      obtain ⟨F, A, rfl, hF, hA⟩ := decodeE_view_app hwf hd hv
      obtain ⟨H, cs, CS, j, g1, g2, g3, g4, g5, g6, g7⟩ := ih hr hF
      have hfv := hasFV_spec hwf hd
      have hl : (CS ++ [A]).length = CS.length + 1 := by simp
      have e1 : Expr.app F A = Expr.mkAppN H (CS ++ [A]) := by rw [mkAppN_append, ← g4]; rfl
      have e2 : (cs ++ [a]).map st.decodeE = (CS ++ [A]).map some := by simp [g3, hA]
      by_cases hh : st.hasFV e = true
      · rw [hh, ite_eq_left rfl] at g5
        refine ⟨H, cs ++ [a], CS ++ [A], j + 1, g1, by simp [g2], e2, e1, by omega, by omega, fun x hx => g7 x ?_⟩
        rwa [hl, Nat.add_sub_add_right, List.take_append_of_le_length (by omega)] at hx
      · rw [ite_eq_right hh] at g5
        have hn : (Expr.app F A).hasFvar = false := by rw [← hfv]; exact Bool.eq_false_iff.mpr hh
        rw [e1, hasFvar_mkAppN] at hn
        exact ⟨H, cs ++ [a], CS ++ [A], j, g1, by simp [g2], e2, e1, g5, by omega, fun x hx => hn.2 x (List.mem_of_mem_take hx)⟩
    · exact atHead hr hd

/-- What `headDefn` needs of the names. -/
structure DefnOK (P env : Env) (fe : EnvV) (num : Handle → Nat) : Prop where
  natk : NatKinds P
  link : ∀ {σ : RState} {n : Handle} {c : CInfoH}, KOKL P env fe σ → fe.base.findH σ.store n = some c → fe.findV σ.store n = some c
  num : ∀ {σ : RState} {n : Handle} {N : Name}, KOKL P env fe σ → σ.store.decodeN n = some N → num n ≤ 8 ∨ 24 < num n → N ≠ byteArraySizeName ∧ N ∉ natBinNames

theorem headDefn_spec {num : Handle → Nat} (hD : DefnOK P env fe num) {σ : RState} (hs : KOKL P env fe σ) {h : Handle} {H : Expr} (hd : σ.store.decodeE h = some H)
    (hh : headDefn fe num σ.store h = true) : ∃ (K : Name) (us : List Level) (cv : ConstantVal) (value : Expr) (hint : ReducibilityHint),
      H = .const K us ∧ env.find? K = some (.defnInfo cv value hint) ∧ us.length = cv.levelParams.length ∧ PlainName K := by
  unfold headDefn at hh
  split at hh
  · rename_i n us hv
    obtain ⟨K, US, rfl, hN, hUS⟩ := decodeE_view_const hs.wf hd hv
    split at hh
    · exact nomatch hh
    · rename_i hnum
      split at hh
      · rename_i cv x hint hl
        have h1 := hD.link hs hl
        have h2 := rd_findV hs.view hN
        rw [h1] at h2
        obtain ⟨ci, g1, g2⟩ := h2
        have hfP : P.find? K = some ci := by rw [← hs.base.find n K hN, hl]; exact g1
        obtain ⟨CV, val, hcv, -, rfl⟩ := rd_decCI g1
        have h0 := natk_defn hD.natk hfP
        obtain ⟨n1, n2⟩ := hD.num hs hN (.inl (by omega))
        have hlen := rd_mapM_length (rd_decCV hcv).2.1
        have hu := lsLen_of_decodeLs hUS (of_decide_eq_true hh)
        exact ⟨K, US, CV, val, hint, rfl, g2, by omega, h0, n1, n2⟩
      · exact nomatch hh
  · exact nomatch hh

/-- **The next step's piece.** -/
theorem headPiece_spec {num : Handle → Nat} (hD : DefnOK P env fe num) {σ : RState} (hs : KOKL P env fe σ) {E c : Handle} {as bs : List Handle} {EE : Expr}
    (hd : σ.store.decodeE E = some EE) (hb : EE.looseBVarsBounded 0 = true) (hp : headPiece fe num σ.store E = some (c, as, bs)) :
    ∃ (K : Name) (us : List Level) (cv : ConstantVal) (value : Expr) (hint : ReducibilityHint) (AS BS : List Expr), σ.store.decodeE c = some (.const K us) ∧
      as.map σ.store.decodeE = AS.map some ∧ bs.map σ.store.decodeE = BS.map some ∧ EE = Expr.mkAppN (Expr.mkAppN (.const K us) AS) BS ∧
      (∀ a ∈ AS, a.hasFvar = false ∧ a.looseBVarsBounded 0 = true) ∧ (∀ r ∈ BS, r.looseBVarsBounded 0 = true) ∧ env.find? K = some (.defnInfo cv value hint) ∧
      us.length = cv.levelParams.length ∧ PlainName K := by
  unfold headPiece at hp
  split at hp
  · exact nomatch hp
  · rename_i h all m hsp
    split at hp
    · exact nomatch hp
    · split at hp
      · rename_i hdf
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl, rfl⟩ := hp
        obtain ⟨H, cs, CS, j, g1, g2, g3, g4, g5, g6, g7⟩ := headSpine_spec hs.wf 8 hsp hd
        obtain ⟨K, us, cv, value, hint, rfl, k1, k2, k3⟩ := headDefn_spec hD hs g1 hdf
        rw [List.append_nil] at g2
        subst g2
        obtain rfl : m = j := by omega
        have hl : all.length = CS.length := by have := congrArg List.length g3; simpa using this
        rw [g4, bounded_mkAppN] at hb
        refine ⟨K, us, cv, value, hint, CS.take (CS.length - m), CS.drop (CS.length - m), g1, ?_, ?_, ?_, fun a ha => ⟨g7 a ha, hb.2 a (List.mem_of_mem_take ha)⟩,
          fun r hr => hb.2 r (List.mem_of_mem_drop hr), k1, k2, k3⟩
        · rw [hl, List.map_take, g3, ← List.map_take]
        · rw [hl, List.map_drop, g3, ← List.map_drop]
        · rw [← mkAppN_append, List.take_append_drop]; exact g4
      · exact nomatch hp

/-! ## A step -/

theorem takeLams_spec {st : Store} (hwf : st.WF) : ∀ (m : Nat) {w : Handle} {W : Expr}, st.decodeE w = some W →
    ∃ (ts : List Expr) (b : Expr), W = lamsOf ts b ∧ ts.length = (takeLams st m w).2 ∧ (takeLams st m w).2 ≤ m ∧ st.decodeE (takeLams st m w).1 = some b
  | 0, w, W, hd => ⟨[], W, rfl, rfl, Nat.le_refl _, hd⟩
  | m + 1, w, W, hd => by
    rw [takeLams]
    split
    · rename_i ty b hv
      obtain ⟨TY, B, rfl, -, hB⟩ := decodeE_view_lam hwf hd hv
      obtain ⟨ts, b', g1, g2, g3, g4⟩ := takeLams_spec hwf m hB
      exact ⟨TY :: ts, b', by rw [g1]; rfl, by simp only [List.length_cons, g2], Nat.succ_le_succ g3, g4⟩
    · exact ⟨[], W, rfl, rfl, Nat.zero_le _, hd⟩

theorem lamsOf_parts : ∀ {ts : List Expr} {b : Expr} {k : Nat}, (lamsOf ts b).hasFvar = false → (lamsOf ts b).looseBVarsBounded k = true →
    (∀ t ∈ ts, t.hasFvar = false) ∧ b.hasFvar = false ∧ b.looseBVarsBounded (k + ts.length) = true
  | [], b, k, h1, h2 => ⟨fun _ h => absurd h List.not_mem_nil, h1, h2⟩
  | t :: ts, b, k, h1, h2 => by
    have h1' : (Expr.lam t (lamsOf ts b)).hasFvar = false := h1
    have h2' : (Expr.lam t (lamsOf ts b)).looseBVarsBounded k = true := h2
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h1'
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h2'
    obtain ⟨g1, g2, g3⟩ := lamsOf_parts h1'.2 h2'.2
    refine ⟨fun x hx => ?_, g2, by rw [List.length_cons, show k + (ts.length + 1) = k + 1 + ts.length by omega]; exact g3⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1'.1
    · exact g1 x hx

theorem argsDec_of_map {st : Store} {l : List Handle} {L : List Expr} (h : l.map st.decodeE = L.map some) : ArgsDec st l.toArray L.toArray := by
  have hl : l.length = L.length := by have := congrArg List.length h; simpa using this
  refine ⟨by simpa using hl, fun i h1 h2 => ?_⟩
  have h1 : i < l.length := by simpa using h1
  have := congrArg (fun x => x[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem (hl ▸ h1), Option.map_some, Option.some.injEq] at this
  simpa using this

/-- The arguments put behind a head. -/
theorem mkApps_runs {σ : RState} (hs : KOKL P env fe σ) {f : Handle} {F : Expr} {l : List Handle} {L : List Expr} (hf : σ.store.decodeE f = some F)
    (hl : l.map σ.store.decodeE = L.map some) : Runs P env fe σ (Red.mkAppRange f l.toArray 0 l.length) (fun st r => st.decodeE r = some (Expr.mkAppN F L)) := by
  have hn : l.length = L.length := by have := congrArg List.length hl; simpa using this
  have h := Red.mkAppRange_runs (P := P) (env := env) (fe := fe) (l.length - 0) rfl hs hf (argsDec_of_map hl)
  intro r s' hr
  obtain ⟨h1, h2, h3⟩ := h r s' hr
  refine ⟨h1, h2, ?_⟩
  rw [hn, show L.length = L.toArray.size by simp, mkAppRange_size] at h3
  simpa using h3

theorem headTakeH_runs {σ : RState} (hs : KOKL P env fe σ) {w : Handle} {W : Expr} {bs : List Handle} {BS : List Expr} (hw : σ.store.decodeE w = some W)
    (hb : bs.map σ.store.decodeE = BS.map some) : Runs P env fe σ (headTakeH w bs) (fun st r => ∃ ts b, W = lamsOf ts b ∧ ts.length ≤ BS.length ∧
      st.decodeE r = some (Expr.mkAppN (b.instantiateList (BS.take ts.length).reverse) (BS.drop ts.length))) := by
  have hn : bs.length = BS.length := by have := congrArg List.length hb; simpa using this
  obtain ⟨ts, b, g1, g2, g3, g4⟩ := takeLams_spec hs.wf bs.length hw
  unfold headTakeH
  refine Runs.bind_read (fun a s' h => by cases h; rfl) (fun s₁ hs₁ => ?_)
  obtain rfl : σ = s₁ := by cases hs₁; rfl
  dsimp only
  refine Runs.bind (ifaceOK_holds.instListRevH hs g4 (Vs := BS.take ts.length) (by rw [List.map_take, hb, ← List.map_take, g2])) ?_
  intro e σ₁ _ hs₁ hx₁ he
  refine (mkApps_runs hs₁ he (L := BS.drop ts.length) (map_decodeE_ext hx₁ (by rw [List.map_drop, hb, ← List.map_drop, g2]))).mono ?_
  exact fun st r _ hr => ⟨ts, b, g1, by omega, hr⟩

/-- `whnfCore`'s answer for a term without a variable has none. -/
theorem whnfCore_noFvar {env : Env} (henv : EnvWF env) {d : Nat} {e v : Expr} (he : e.hasFvar = false) (h : whnfCore .verified eager env d e false = .ok v) :
    v.hasFvar = false := by
  have h0 : whnfCore .verified eager env 0 e false = .ok v := by
    rw [← h]; exact whnfCore_depth_inv henv (Expr.WScoped.of_not_hasFvar he).to_wscopedB (Expr.WScoped.of_not_hasFvar he).to_wscopedB
  exact ConLeche.Expr.not_hasFvar_of_fvarsBelow_zero (whnfCore_WScoped henv h0 (Expr.WScoped.of_not_hasFvar he)).fvarsBelow

variable {k : KnotH}

/-- **The steps.** -/
theorem headLoopH_runs {num : Handle → Nat} (henv : EnvWF env) (hD : DefnOK P env fe num) (hk : KnotSpec P env fe eager k) {D : Nat} {E₀ : Expr} :
    ∀ (n : Nat) {σ : RState} {E : Handle} {EE : Expr} {j : Nat}, KOKL P env fe σ → σ.store.decodeE E = some EE → HotRun eager env D E₀ j EE →
      Runs P env fe σ (headLoopH fe num k D n E) (fun st o => ∀ E', o = some E' → ∃ EE' j', st.decodeE E' = some EE' ∧ HotRun eager env D E₀ j' EE' ∧ j' ≤ j + n) := by
  intro n
  induction n with
  | zero =>
    intro σ E EE j hs hd hr
    rw [headLoopH]
    refine Runs.bind_read (fun a s' h => by cases h; rfl) (fun l hl => ?_)
    refine Runs.ite (fun _ => Runs.pure' hs fun _ h => nomatch h) (fun _ => Runs.pure' hs fun E' h => ?_)
    obtain rfl := Option.some.inj h
    exact ⟨EE, j, hd, hr, Nat.le_refl _⟩
  | succ n ih =>
    intro σ E EE j hs hd hr
    rw [headLoopH]
    have same : Runs P env fe σ (pure (some E)) (fun st o => ∀ E', o = some E' → ∃ EE' j', st.decodeE E' = some EE' ∧ HotRun eager env D E₀ j' EE' ∧ j' ≤ j + (n + 1)) :=
      Runs.pure' hs fun E' h => by obtain rfl := Option.some.inj h; exact ⟨EE, j, hd, hr, Nat.le_add_right _ _⟩
    refine Runs.bind_read (fun a s' h => by cases h; rfl) (fun l hl => ?_)
    obtain rfl : l = σ.store.lbr E := by cases hl; rfl
    refine Runs.ite (fun _ => Runs.pure' hs fun _ h => nomatch h) (fun h0 => ?_)
    have hb := bounded_of_lbr hs.wf hd (Decidable.of_not_not h0)
    refine Runs.bind_read (fun a s' h => by cases h; rfl) (fun s₁ hs₁ => ?_)
    obtain rfl : σ = s₁ := by cases hs₁; rfl
    split
    · exact same
    · rename_i c as bs hp
      obtain ⟨K, us, cv, value, hint, AS, BS, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := headPiece_spec hD hs hd hb hp
      have hval : (value.instantiateLevelParams cv.levelParams us).hasFvar = false := (unfoldDefinition_value_wf henv g7 us).1
      refine Runs.bind (Q := fun st r => ∃ cv val hint, env.find? K = some (.defnInfo cv val hint) ∧ st.decodeE r = some (val.instantiateLevelParams cv.levelParams us))
        (triple_iff_run.mp (constValAtFH_step rd_constValMiss _ c K us hs g1 fun _ _ _ hf' => by rw [g7] at hf'; cases hf'; exact g8)) ?_
      rintro v σ₁ - hs₁ hx₁ ⟨cv', val', hint', hf', hv⟩
      rw [g7] at hf'; cases hf'
      have same₁ : ∀ {σ' : RState}, KOKL P env fe σ' → Store.Ext σ.store σ'.store → Runs P env fe σ' (pure (some E))
          (fun st o => ∀ E', o = some E' → ∃ EE' j', st.decodeE E' = some EE' ∧ HotRun eager env D E₀ j' EE' ∧ j' ≤ j + (n + 1)) := fun hs' hx' =>
        Runs.pure' hs' fun E' h => by obtain rfl := Option.some.inj h; exact ⟨EE, j, decodeE_ext hx' hd, hr, Nat.le_add_right _ _⟩
      refine Runs.bind_read (fun a s' h => by cases h; rfl) (fun l hl => ?_)
      refine Runs.ite (fun _ => same₁ hs₁ hx₁) (fun _ => ?_)
      refine Runs.bind (mkApps_runs hs₁ hv (map_decodeE_ext hx₁ g2)) ?_
      intro C σ₂ _ hs₂ hx₂ hC
      have hCf : (Expr.mkAppN (value.instantiateLevelParams cv.levelParams us) AS).hasFvar = false := (hasFvar_mkAppN AS _).mpr ⟨hval, fun a ha => (g5 a ha).1⟩
      refine Runs.bind (triple_iff_run.mp (hk.whnfCore false σ₂ D C _ hs₂ hC (Expr.WScoped.of_not_hasFvar hCf))) ?_
      rintro w σ₃ - hs₃ hx₃ ⟨W, hW, -, hop⟩
      have hx := (hx₁.trans hx₂).trans hx₃
      refine Runs.bind_read (fun a s' h => by cases h; rfl) (fun l hl => ?_)
      obtain rfl : l = σ₃.store.lbr w := by cases hl; rfl
      refine Runs.ite (fun _ => same₁ hs₃ hx) (fun hw0 => ?_)
      have hWb := bounded_of_lbr hs₃.wf hW (Decidable.of_not_not hw0)
      have hWf := whnfCore_noFvar henv hCf hop
      refine Runs.bind (headTakeH_runs hs₃ hW (map_decodeE_ext hx g3)) ?_
      rintro E' σ₄ - hs₄ hx₄ ⟨ts, b, rfl, hts, hE'⟩
      obtain ⟨-, b1, b2⟩ := lamsOf_parts hWf hWb
      rw [Nat.zero_add] at b2
      refine (ih hs₄ hE' (.cons hr ⟨K, us, AS, BS, cv, value, hint, ts, b, g4, g5, g6, g7, g8, g9, hop, hts, b1, b2, rfl⟩)).mono ?_
      intro st o _ h E'' he
      obtain ⟨EE', j', k1, k2, k3⟩ := h E'' he
      exact ⟨EE', j', k1, k2, by omega⟩

/-! ## The binders -/

theorem mkLamH_runs {σ : RState} (hs : KOKL P env fe σ) {t b : Handle} {T B : Expr} (ht : σ.store.decodeE t = some T) (hb : σ.store.decodeE b = some B) :
    Runs P env fe σ (mkLamH t b) (fun st r => st.decodeE r = some (.lam T B)) := by
  intro r s' hr
  unfold mkLamH mkE at hr
  obtain ⟨st', hi, rfl⟩ := liftW_ok.mp hr
  have hk : σ.store.KidsOK (.e (.lam t b)) := by simp only [Store.KidsOK, ht, hb, Option.isSome_some, and_self]
  obtain ⟨hwf', hx, hd⟩ := mkLam_spec hs.wf ht hb hi
  exact ⟨hs.grow hwf' (intern_grows hs.wf hk hi), hx, hd⟩

theorem headLamsH_runs : ∀ {ts : List Handle} {TS : List Expr} {σ : RState} {c : Handle} {C : Expr}, KOKL P env fe σ → ts.map σ.store.decodeE = TS.map some →
    σ.store.decodeE c = some C → Runs P env fe σ (headLamsH ts c) (fun st r => st.decodeE r = some (lamsOf TS C))
  | [], [], σ, c, C, hs, _, hc => Runs.pure' hs hc
  | [], _ :: _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, h, _ => by simp at h
  | t :: ts, T :: TS, σ, c, C, hs, h, hc => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [headLamsH]
    refine Runs.bind (headLamsH_runs hs h.2 hc) ?_
    intro b σ₁ _ hs₁ hx₁ hb
    exact mkLamH_runs hs₁ (decodeE_ext hx₁ h.1) hb

/-- The stored range of a closed term whose range the store knows is 0. -/
theorem lbr_closed {st : Store} (hwf : st.WF) {h : Handle} {E : Expr} (hd : st.decodeE h = some E) (hb : E.looseBVarsBounded 0 = true) (hs : NoSat E) : st.lbr h = 0 := by
  have h1 := (lbr_spec hwf hd).2 ((noSat_iff hwf hd).mpr hs)
  have := Expr.looseBVarsBounded_iff.mp hb
  omega

/-- **The binders**: `m` more may be opened; `FV` are open, their types `TS` as they stand in `RE`. -/
theorem headOpenH_runs {num : Handle → Nat} (henv : EnvWF env) (hD : DefnOK P env fe num) (hk : KnotSpec P env fe eager k) {d : Nat} {R : Handle} {PE RE : Expr}
    (hP : PE.hasFvar = false) (hR : whnfCore .verified eager env d PE false = .ok RE) (hRf : RE.hasFvar = false) (hRb : RE.looseBVarsBounded 0 = true)
    (hRl : ∃ t b, RE = .lam t b) (hRs : NoSat RE) :
    ∀ (m : Nat) {σ : RState} {b : Handle} {ts vs : List Handle} {B : Expr} {TS FV : List Expr}, KOKL P env fe σ → Nest σ.store vs d → σ.store.decodeE R = some RE →
      σ.store.decodeE b = some B → ts.map σ.store.decodeE = TS.map some → vs.map σ.store.decodeE = FV.map some → FVsAt d FV → TS.length = FV.length →
      RE = lamsOf TS B → (ResT P PE → ∀ x ∈ FV, ResT P x) → (FV = [] → 1 ≤ m ∧ ∃ t b, B = .lam t b) →
      Runs P env fe σ (headOpenH fe num k d R m b ts vs) (HeadGives P eager PE) := by
  have body : ∀ {σ : RState} {b : Handle} {ts vs : List Handle} {B : Expr} {TS FV : List Expr}, KOKL P env fe σ → Nest σ.store vs d → σ.store.decodeE R = some RE →
      σ.store.decodeE b = some B → ts.map σ.store.decodeE = TS.map some → vs.map σ.store.decodeE = FV.map some → FVsAt d FV → TS.length = FV.length →
      RE = lamsOf TS B → (ResT P PE → ∀ x ∈ FV, ResT P x) → FV ≠ [] → Runs P env fe σ (headBodyH fe num k d R b ts vs) (HeadGives P eager PE) := by
    intro σ b ts vs B TS FV hs hN hRd hb hts hvs hFV hl hRE hres h1
    have hvl : vs.length = FV.length := by have := congrArg List.length hvs; simpa using this
    have hB := lamsOf_parts (ts := TS) (b := B) (k := 0) (hRE ▸ hRf) (hRE ▸ hRb)
    rw [Nat.zero_add] at hB
    have ans : ∀ {σ' : RState}, KOKL P env fe σ' → Store.Ext σ.store σ'.store → Runs P env fe σ' (pure R) (HeadGives P eager PE) := fun hs' hx' =>
      Runs.pure' hs' ⟨RE, decodeE_ext hx' hRd, lbr_closed hs'.wf (decodeE_ext hx' hRd) hRb hRs, hRf, hRb, fun hr => by obtain ⟨t, b, rfl⟩ := hRl; exact headKept_ans hs.ext hr hP hR⟩
    unfold headBodyH
    refine Runs.bind (ifaceOK_holds.instListRevH hs hb (by simpa using hvs)) ?_
    intro E₀ σ₁ _ hs₁ hx₁ hE₀
    refine Runs.bind (headLoopH_runs henv hD hk (D := d + vs.length) 8 hs₁ hE₀ .nil) ?_
    intro o σ₂ _ hs₂ hx₂ ho
    have hx := hx₁.trans hx₂
    unfold headEndH
    split
    · exact ans hs₂ hx
    · obtain ⟨EE, j, k1, k2, k3⟩ := ho _ rfl
      refine Runs.bind (Runs.closeH hs₂ (hN.ext hx) k1) ?_
      intro c σ₃ _ hs₃ hx₃ hc
      have hx' := hx.trans hx₃
      unfold headFormOf
      refine Runs.bind (headLamsH_runs hs₃ (map_decodeE_ext hx' hts) hc) ?_
      intro Q σ₄ _ hs₄ hx₄ hQ
      refine Runs.bind_read (fun a s' h => by cases h; rfl) (fun s₁ hs₁ => ?_)
      obtain rfl : σ₄ = s₁ := by cases hs₁; rfl
      refine Runs.ite (fun hq => ?_) (fun _ => ans hs₄ (hx'.trans hx₄))
      refine Runs.pure' hs₄ ⟨_, hQ, hq.1, by rw [← hasFV_spec hs₄.wf hQ]; exact hq.2, bounded_of_lbr hs₄.wf hQ hq.1, fun hr => ?_⟩
      rw [hvl] at k2 ⊢
      refine headKept_of hs.ext hr hP (hRE ▸ hR) hl hl hB.2.1 (hl ▸ hB.2.2) rfl (fun m hm => ?_) (hres hr) ?_ (by unfold hotRounds; omega) k2
      · obtain ⟨ty, h, -⟩ := hFV m hm
        exact ⟨ty, h⟩
      · exact List.length_pos_iff.mpr h1
  intro m
  induction m with
  | zero =>
    intro σ b ts vs B TS FV hs hN hRd hb hts hvs hFV hl hRE hres h0
    rw [headOpenH]
    exact body hs hN hRd hb hts hvs hFV hl hRE hres fun h => absurd (h0 h).1 (by omega)
  | succ m ih =>
    intro σ b ts vs B TS FV hs hN hRd hb hts hvs hFV hl hRE hres h0
    rw [headOpenH]
    refine Runs.bind_read (fun a s' h => by cases h; rfl) (fun s₁ hs₁ => ?_)
    obtain rfl : σ = s₁ := by cases hs₁; rfl
    split
    · rename_i ty bd hv
      obtain ⟨TY, BD, rfl, hTY, hBD⟩ := decodeE_view_lam hs.wf hb hv
      have hvl : vs.length = FV.length := by have := congrArg List.length hvs; simpa using this
      obtain ⟨p1, p2, p3⟩ := lamsOf_parts (ts := TS) (b := .lam TY BD) (k := 0) (hRE ▸ hRf) (hRE ▸ hRb)
      simp only [Expr.hasFvar, Bool.or_eq_false_iff] at p2
      refine Runs.bind (ifaceOK_holds.instListRevH hs hTY (by simpa using hvs)) ?_
      intro tyo σ₁ _ hs₁ hx₁ htyo
      have hFw : ∀ x ∈ FV.reverse, Expr.WScoped (d + vs.length) x := fun x hx => hFV.scoped (by omega) x (List.mem_reverse.mp hx)
      have hwt : Expr.WScoped (d + vs.length) (TY.instantiateList FV.reverse) := wscoped_instantiateList (Expr.WScoped.of_not_hasFvar p2.1) _ 0 hFw
      refine Runs.withOpen henv hs₁ htyo hwt (Q' := HeadGives P eager PE) (fun v σ₂ hO => ?_) (fun st r _ hq hkeep => ?_)
      · have hs₂ := hO.ok
        have hFV' : FVsAt d (FV ++ [Expr.fvar (d + vs.length) (TY.instantiateList FV.reverse)]) := by
          intro q hq
          simp only [List.length_append, List.length_singleton] at hq
          rcases Nat.lt_or_ge q FV.length with h | h
          · obtain ⟨ty', hty', hwt'⟩ := hFV q h
            exact ⟨ty', by rw [List.getElem_append_left h]; exact hty', hwt'⟩
          · obtain rfl : q = FV.length := by omega
            exact ⟨TY.instantiateList FV.reverse, by simp [hvl], by rw [← hvl]; exact hwt⟩
        refine ih (B := BD) (TS := TS ++ [TY]) (FV := FV ++ [Expr.fvar (d + vs.length) (TY.instantiateList FV.reverse)]) hs₂ ((hN.ext hx₁).snoc rfl hO)
          (hO.keep hs₁.wf (decodeE_ext hx₁ hRd) (Expr.WScoped.of_not_hasFvar hRf)) (hO.keep hs₁.wf (decodeE_ext hx₁ hBD) (Expr.WScoped.of_not_hasFvar p2.2))
          ?_ ?_ hFV' (by simp [hl]) ?_ (fun hr x hx => ?_) (fun h => absurd h (by simp))
        · have h1 := hO.keepMap hs₁.wf (map_decodeE_ext hx₁ hts) (fun x hx => Expr.WScoped.of_not_hasFvar (p1 x hx))
          have h2 := hO.keep hs₁.wf (decodeE_ext hx₁ hTY) (Expr.WScoped.of_not_hasFvar p2.1)
          simp [h1, h2]
        · have h1 := hO.keepMap hs₁.wf (map_decodeE_ext hx₁ hvs) (hFV.scoped (by omega))
          simp [h1, hO.var]
        · rw [hRE]
          unfold lamsOf
          rw [List.foldr_append]
          rfl
        · rcases List.mem_append.mp hx with h | h
          · exact hres hr x h
          · obtain rfl := List.mem_singleton.mp h
            have hRr : ResT P (lamsOf TS (.lam TY BD)) := (whnfCore_later hs.ext hr).2 ((whnfCore_later hs.ext hr).1.mp (hRE ▸ hR))
            have h1 := (res_lamsOf.mp hRr).2
            simp only [ResT, resolves, Bool.and_eq_true] at h1
            have h2 := res_instList (fun v hv => hres hr v (List.mem_reverse.mp hv)) 0 h1.1
            simpa only [ResT, resolves] using h2
      · obtain ⟨QE, g1, g0, g2, g3, g4⟩ := hq
        exact ⟨QE, hkeep _ _ g1 (Expr.WScoped.of_not_hasFvar g2), g0, g2, g3, g4⟩
    · rename_i hv
      refine body hs hN hRd hb hts hvs hFV hl hRE hres fun h => ?_
      obtain ⟨-, t, b', rfl⟩ := h0 h
      obtain ⟨ty, bd, hv', -⟩ := decodeE_lam_inv hb
      exact hv _ _ hv'

/-- The word that says that a head form is being made speaks of no term. -/
theorem headOnM_runs {σ : RState} (hk : KOKL P env fe σ) (v : BitVec 64) : Runs P env fe σ (headOnM v) (fun st _ => st = σ.store) := by
  intro r s' h
  cases h
  exact ⟨hk.hm _ rfl rfl, Store.Ext.refl _, rfl⟩

/-- **THE HEAD FORM THAT IS MADE MAY BE KEPT.** -/
theorem wmHeadH_runs {num : Handle → Nat} (henv : EnvWF env) (hD : DefnOK P env fe num) (hk : KnotSpec P env fe eager k) {σ : RState} (hs : KOKL P env fe σ)
    {p : Handle} {PE : Expr} (hp : σ.store.decodeE p = some PE) (hP : PE.hasFvar = false) (d : Nat) {nk : Nat} (hn : 1 ≤ nk) :
    Runs P env fe σ (wmHeadH fe num k p d nk) (fun st o => ∀ q, o = some q → HeadGives P eager PE st q) := by
  unfold wmHeadH
  refine Runs.bind (headOnM_runs hs 1) (fun _ σ₀ _ hs₀ hx₀ _ => ?_)
  have hp₀ := decodeE_ext hx₀ hp
  refine Runs.bind (Q := fun st r => r ≠ 0 → HeadGives P eager PE st r) ?_ (fun r σ₁ _ hs₁ _ hr => Runs.bind (headOnM_runs hs₁ 0) fun _ σ₂ _ hs₂ _ e₂ => Runs.pure' hs₂ fun q hq => ?_)
  · unfold headFormH
    refine Runs.bind (triple_iff_run.mp (hk.whnfCore false σ₀ d p PE hs₀ hp₀ (Expr.WScoped.of_not_hasFvar hP))) ?_
    rintro R σ₁ - hs₁ hx₁ ⟨RE, hR, -, hop⟩
    refine Runs.bind_read (fun a s' h => by cases h; rfl) (fun s₁ hs₁' => ?_)
    obtain rfl : σ₁ = s₁ := by cases hs₁'; rfl
    dsimp only
    split
    · rename_i ty b hv
      refine Runs.ite (fun h0 => ?_) (fun _ => Runs.pure' hs₁ fun h => absurd rfl h)
      obtain ⟨TY, B, rfl, -, -⟩ := decodeE_view_lam hs₁.wf hR hv
      refine (headOpenH_runs henv hD hk hP hop (by rw [← hasFV_spec hs₁.wf hR]; exact h0.2) (bounded_of_lbr hs₁.wf hR h0.1) ⟨_, _, rfl⟩ ((noSat_iff hs₁.wf hR).mp (by rw [h0.1]; decide)) (min nk 4) (TS := []) (FV := [])
        hs₁ .nil hR hR rfl rfl (fun m hm => absurd hm (Nat.not_lt_zero _)) rfl rfl (fun _ _ h => absurd h List.not_mem_nil)
        fun _ => ⟨by omega, _, _, rfl⟩).mono fun _ _ _ h _ => h
    · exact Runs.pure' hs₁ fun h => absurd rfl h
  · split at hq
    · exact nomatch hq
    · rename_i h0
      obtain rfl := Option.some.inj hq
      rw [e₂]; exact hr h0

/-- **A head form that was made is kept**, outside a block and in the plain tower, where the names of the application are installed. -/
theorem keepHead_runs {σ : RState} (hs : KOKL P env fe σ) {p q : Handle} {F X : Expr} (hp : σ.store.decodeE p = some (.app F X)) (h1 : (Expr.app F X).hasFvar = false)
    (h2 : (Expr.app F X).looseBVarsBounded 0 = true) (hg : HeadGives P eager (.app F X) σ.store q) : Runs P env fe σ (wantPut1H eager fe p q) (fun _ _ => True) := by
  unfold wantPut1H
  refine Runs.ite (fun _ => Runs.pure' hs trivial) (fun hc => ?_)
  obtain rfl : eager = false := by cases eager <;> simp_all
  intro r s' hr
  obtain ⟨u, s₂, h3, h4⟩ := RM.bind_ok.mp hr
  rw [freshH_run] at h3
  cases hf : σ.freshFor fe p with
  | none => simp only [hf] at h3; cases h3
  | some s₃ =>
    simp only [hf, Except.ok.injEq, Prod.mk.injEq] at h3
    obtain ⟨-, rfl⟩ := h3
    obtain ⟨hs₂, -, -, hx, -⟩ := hs.freshFor hp hf
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h4)
    obtain ⟨QE, g1, g0, g2, -, g4⟩ := hg
    dsimp only
    split
    · rename_i hb
      have hp' := decodeE_ext hx hp
      have hres := hs₂.toKOK.res_of_bit hb hp'
      refine ⟨hs₂.putHead hp' (decodeE_ext hx g1) hres h1 h2 g2 ((lbr_ext hx g1).trans g0) (g4 hres), ?_, trivial⟩
      unfold RState.putWRaw; rw [RState.xPut_store]; exact hx
    · exact ⟨hs₂, hx, trivial⟩

end ConLecheX86.Link.Head
