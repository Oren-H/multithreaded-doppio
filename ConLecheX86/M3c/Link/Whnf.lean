-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M3c.Link.Readers

@[expose] public section

namespace ConLecheX86.Link.M3c

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link Std.WP
open scoped Lean.Order

variable {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH} {s₀ : RState}

/-! ## Helpers -/

namespace WhnfL

theorem levelsNil_run (us : H) (s : RState) :
    levelsNilQH us s = .ok ((s.store.viewLs? us == some []), s) := rfl

theorem natLitV_run (s : RState) : natLitV fe s = .ok (natLitH s.store fe fe.wk, s) := rfl

theorem maxNat_run (s : RState) : maxNatSizeH s = .ok (s.maxNatSize, s) := rfl

theorem bind_det {α β : Type} {c : RM α} {f : α → RM β} {R : Store → β → Prop} {a₀ : α}
    (hc : c s₀ = .ok (a₀, s₀)) (hf : Runs P env fe s₀ (f a₀) R) : Runs P env fe s₀ (c >>= f) R := by
  refine Runs.bind_read (fun a s₁ h => ?_) (fun a h => ?_)
  · rw [hc] at h; cases h; rfl
  · rw [hc] at h; cases h; exact hf

theorem mkNatLit_runs (n : Nat) (hs : KOKL P env fe s₀) :
    Runs P env fe s₀ (mkNatLitH n) (fun st h => st.decodeE h = some (.lit (.natVal n))) := by
  intro r s' hr
  unfold mkNatLitH mkE at hr
  obtain ⟨st', hi, rfl⟩ := liftW_ok.mp hr
  obtain ⟨-, hX, hd⟩ := mkNatLit_spec hs.wf hi
  exact ⟨hs.grow (intern_spec (v := .e (.natLit n)) hs.wf trivial hi).1
    (Kept.intern_grows (v := .e (.natLit n)) hs.wf trivial hi), hX, hd⟩

theorem lsNil_runs (hs : KOKL P env fe s₀) :
    Runs P env fe s₀ lsNil (fun st h => st.decodeLs h = some []) := by
  intro r s' hr
  unfold lsNil at hr
  obtain ⟨st', hi, rfl⟩ := liftW_ok.mp hr
  obtain ⟨-, hX, hd⟩ := internLs_spec (lus := []) hs.wf rfl hi
  exact ⟨hs.grow (intern_spec hs.wf (by simp [Store.KidsOK]) hi).1
    (Kept.intern_grows hs.wf (by simp [Store.KidsOK]) hi), hX, hd⟩

theorem mkConst_runs {n us : H} {N : Name} {US : List Level} (hs : KOKL P env fe s₀)
    (hn : s₀.store.decodeN n = some N) (hu : s₀.store.decodeLs us = some US) :
    Runs P env fe s₀ (mkConstH n us) (fun st h => st.decodeE h = some (.const N US)) := by
  intro r s' hr
  unfold mkConstH mkE at hr
  obtain ⟨st', hi, rfl⟩ := liftW_ok.mp hr
  obtain ⟨-, hX, hd⟩ := mkConst_spec hs.wf hn hu hi
  exact ⟨hs.grow (intern_spec hs.wf (by simp [Store.KidsOK, hn, hu]) hi).1
    (Kept.intern_grows hs.wf (by simp [Store.KidsOK, hn, hu]) hi), hX, hd⟩

theorem nameIsC_eq' (c n : Name) : nameIsC c n = decide (c = n) := by
  unfold nameIsC
  by_cases h : c = n
  · subst h; simp
  · simp [h]

theorem natBinOpOfH_eq {c : H} {C : Name} (hs : KOK P env fe s₀) (hc : s₀.store.decodeN c = some C) :
    natBinOpOfH? fe c = NatBinOp.ofName? C := by
  have hI := nameIs_iff hs.wf hs.view.wk hc
  simp only [natBinOpOfH?, NatBinOp.ofName?, wkIs, hI, nameIsC_eq', beq_iff_eq, WkN.name,
    decide_eq_true_eq]

theorem ofName_name (op : NatBinOp) : NatBinOp.ofName? op.name = some op := by
  cases op <;> simp [NatBinOp.ofName?, NatBinOp.name, nameIsC_eq', natAddName, natSubName, natMulName,
    natPowName, natBeqName, natBleName, natDivName, natModName, natGcdName, natLandName, natLorName,
    natXorName, natShiftLeftName, natShiftRightName, natName]

theorem ofName_some {c : Name} {op : NatBinOp} (h : NatBinOp.ofName? c = some op) : c = op.name := by
  by_cases hex : ∃ op' : NatBinOp, c = op'.name
  · obtain ⟨op', rfl⟩ := hex
    rw [ofName_name] at h; cases h; rfl
  · have hn : ∀ op' : NatBinOp, ¬ c = op'.name := fun op' h' => hex ⟨op', h'⟩
    have h1 := hn .add; have h2 := hn .sub; have h3 := hn .mul; have h4 := hn .pow
    have h5 := hn .beq; have h6 := hn .ble; have h7 := hn .div; have h8 := hn .mod
    have h9 := hn .gcd; have h10 := hn .land; have h11 := hn .lor; have h12 := hn .xor
    have h13 := hn .shiftLeft; have h14 := hn .shiftRight
    simp only [NatBinOp.name] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    simp [NatBinOp.ofName?, nameIsC_eq', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14] at h

theorem ofName_none {c : Name} (h : NatBinOp.ofName? c = none) (op : NatBinOp) : c ≠ op.name := by
  rintro rfl
  rw [ofName_name] at h; cases h

theorem rawNatLitC_eq (e : Expr) : rawNatLitC? e = rawNatLit? e := by
  cases e with
  | lit l => cases l <;> rfl
  | const c us =>
    cases us with
    | nil =>
      show (if c == natZeroName then some 0 else none) = (if c = natZeroName then some 0 else none)
      by_cases hc : c = natZeroName <;> simp [hc]
    | cons u us => rfl
  | _ => rfl

theorem view_app {st : Store} (hwf : st.WF) {h f a : H} {E : Expr} (hv : st.viewE? h = some (.app f a))
    (hd : st.decodeE h = some E) :
    ∃ F A, E = .app F A ∧ st.decodeE f = some F ∧ st.decodeE a = some A := by
  have h0 := decodeE_of_view hwf hv
  rw [hd] at h0
  obtain ⟨F, A, h1, h2, rfl⟩ := opt2_eq_some.mp h0.symm
  exact ⟨F, A, rfl, h1, h2⟩

theorem view_const {st : Store} (hwf : st.WF) {h n us : H} {E : Expr}
    (hv : st.viewE? h = some (.const n us)) (hd : st.decodeE h = some E) :
    ∃ N US, E = .const N US ∧ st.decodeN n = some N ∧ st.decodeLs us = some US := by
  have h0 := decodeE_of_view hwf hv
  rw [hd] at h0
  obtain ⟨N, US, h1, h2, rfl⟩ := opt2_eq_some.mp h0.symm
  exact ⟨N, US, rfl, h1, h2⟩

theorem view_not_app {st : Store} {h : H} {v : NodeE} {E : Expr} (hv : st.viewE? h = some v)
    (hd : st.decodeE h = some E) (hna : ∀ f a, v = .app f a → False) : ∀ F A, E ≠ .app F A := by
  rintro F A rfl
  obtain ⟨f, a, hv', -⟩ := decodeE_app_inv hd
  rw [hv] at hv'; cases hv'; exact hna f a rfl

theorem view_not_const {st : Store} {h : H} {v : NodeE} {E : Expr} (hv : st.viewE? h = some v)
    (hd : st.decodeE h = some E) (hna : ∀ n us, v = .const n us → False) : ∀ N US, E ≠ .const N US := by
  rintro N US rfl
  obtain ⟨n, us, hv', -⟩ := decodeE_const_inv hd
  rw [hv] at hv'; cases hv'; exact hna n us rfl

theorem view_some {st : Store} {h : H} {E : Expr} (hd : st.decodeE h = some E) :
    ∃ v, st.viewE? h = some v := by
  cases hv : st.viewE? h with
  | none => rw [Store.decodeE.eq_def, hv] at hd; cases hd
  | some v => exact ⟨v, rfl⟩

/-- `levelsNilQH`'s answer on a decoded level list. -/
theorem levelsNil_iff {st : Store} {us : H} {US : List Level} (hd : st.decodeLs us = some US) :
    (st.viewLs? us == some []) = US.isEmpty := by
  obtain ⟨hs, hv, -, hl⟩ := decodeLs_inv hd
  rw [hv]
  cases hs with
  | nil => simp [Store.decodeLList] at hl; subst hl; rfl
  | cons a t =>
    have hlen := decodeLList_length hl
    cases US with
    | nil => simp at hlen
    | cons _ _ => rfl

variable (r : CoreFns) (d : Nat)

theorem rn_not_app {E : Expr} (h : ∀ F A, E ≠ .app F A) : reduceNat r env d E = pure none := by
  cases E <;> first | rfl | exact absurd rfl (h _ _)

theorem rn_app_other {F B : Expr} (h1 : ∀ F' A, F ≠ .app F' A) (h2 : ∀ N US, F ≠ .const N US) :
    reduceNat r env d (.app F B) = pure none := by
  cases F <;> first | rfl | exact absurd rfl (h1 _ _) | exact absurd rfl (h2 _ _)

theorem rn_const_lv {C : Name} {u : Level} {us : List Level} {B : Expr} :
    reduceNat r env d (.app (.const C (u :: us)) B) = pure none := rfl

theorem rn_succ {C : Name} {B : Expr} :
    reduceNat r env d (.app (.const C []) B) =
      if C = natSuccName ∧ natLitStored env then do
        match rawNatLit? (← r.whnf d B) with
        | some n => pure (some (.lit (.natVal (n + 1))))
        | none => pure none
      else if C = byteArraySizeName then do
        match rawByteLit? (← r.whnf d B) with
        | some b => pure (if byteLitStored env then some (.lit (.natVal b.size)) else none)
        | none => pure none
      else pure none := rfl

theorem rn_app2_other {F₂ A B : Expr} (h2 : ∀ N US, F₂ ≠ .const N US) :
    reduceNat r env d (.app (.app F₂ A) B) = pure none := by
  cases F₂ <;> first | rfl | exact absurd rfl (h2 _ _)

theorem rn_app2_lv {C : Name} {u : Level} {us : List Level} {A B : Expr} :
    reduceNat r env d (.app (.app (.const C (u :: us)) A) B) = pure none := rfl

theorem failE_bind {α β : Type} {e : CheckError} {f : α → RM β} {R : Store → β → Prop} :
    Runs P env fe s₀ (failE e >>= f) R := by
  intro r s' h
  obtain ⟨a, s₁, h1, -⟩ := RM.bind_ok.mp h
  exact absurd h1 RM.throw_ok

theorem nbv_inl {op : NatBinOp} {a b x : Nat} (h : natBinOpValue op a b = .inl x) :
    op.result a b = .lit (.natVal x) := by
  cases op <;> simp [natBinOpValue] at h <;> subst h <;> rfl

theorem nbv_inr {op : NatBinOp} {a b : Nat} {t : Bool} (h : natBinOpValue op a b = .inr t) :
    op.result a b = .const (if t then boolTrueName else boolFalseName) [] := by
  cases op <;> simp [natBinOpValue] at h <;> subst h <;> simp [NatBinOp.result]

theorem natOpResult_name (op : NatBinOp) (a b : Nat) : natOpResult op.name a b = some (op.result a b) := by
  cases op <;> rfl

theorem name_disj (op : NatBinOp) : (op.name = natAddName ∨ op.name = natSubName ∨ op.name = natMulName ∨
        op.name = natPowName ∨ op.name = natBeqName ∨ op.name = natBleName ∨
        op.name = natDivName ∨ op.name = natModName ∨ op.name = natGcdName ∨
        op.name = natLandName ∨ op.name = natLorName ∨ op.name = natXorName ∨
        op.name = natShiftLeftName ∨ op.name = natShiftRightName) := by
  cases op <;> simp [NatBinOp.name]

theorem not_disj {C : Name} (h : ∀ op : NatBinOp, C ≠ op.name) : ¬ (C = natAddName ∨ C = natSubName ∨ C = natMulName ∨
        C = natPowName ∨ C = natBeqName ∨ C = natBleName ∨
        C = natDivName ∨ C = natModName ∨ C = natGcdName ∨
        C = natLandName ∨ C = natLorName ∨ C = natXorName ∨
        C = natShiftLeftName ∨ C = natShiftRightName) := by
  simp only [not_or]
  exact ⟨h .add, h .sub, h .mul, h .pow, h .beq, h .ble, h .div, h .mod, h .gcd, h .land, h .lor,
    h .xor, h .shiftLeft, h .shiftRight⟩

theorem ws_app {d : Nat} {F A : Expr} (h : Expr.WScoped d (.app F A)) :
    Expr.WScoped d F ∧ Expr.WScoped d A := by
  rw [Expr.WScoped] at h; exact h

theorem ws_lit {d : Nat} {l : Literal} : Expr.WScoped d (.lit l) := by
  rw [Expr.WScoped]; trivial

theorem ws_const {d : Nat} {n : Name} {us : List Level} : Expr.WScoped d (.const n us) := by
  rw [Expr.WScoped]; trivial

theorem rn_bin {C : Name} {A B : Expr} :
    reduceNat r env d (.app (.app (.const C []) A) B) =
      if (C = natAddName ∨ C = natSubName ∨ C = natMulName ∨
        C = natPowName ∨ C = natBeqName ∨ C = natBleName ∨
        C = natDivName ∨ C = natModName ∨ C = natGcdName ∨
        C = natLandName ∨ C = natLorName ∨ C = natXorName ∨
        C = natShiftLeftName ∨ C = natShiftRightName) then do
        match rawNatLit? (← r.whnf d A) with
        | some n₁ =>
          match rawNatLit? (← r.whnf d B) with
          | some n₂ => pure (natOpResult C n₁ n₂)
          | none => pure none
        | none => pure none
      else if C = byteArrayGetAsNatName then do
        match rawByteLit? (← r.whnf d A) with
        | some ba =>
          match rawNatLit? (← r.whnf d B) with
          | some i =>
            pure (if byteLitStored env then some (.lit (.natVal (byteGetAsNat ba i))) else none)
          | none => pure none
        | none => pure none
      else pure none := rfl

theorem wl_step {r : CoreFns} {d n : Nat} {E E₁ : Expr} (h1 : r.whnfCore false d E = .ok E₁) :
    whnfLoop r env d (n+1) E = (do
      match ← reduceNat r env d E₁ with
      | some e₂ => if e₂.isLit then pure e₂ else whnfLoop r env d n e₂
      | none =>
        match unfoldDefinition env E₁ with
        | some e₂ => whnfLoop r env d n e₂
        | none => pure E₁) := by
  simp only [whnfLoop, whnfStep, h1]; rfl

end WhnfL

open WhnfL

/-- `rawByteLitH?`: con-leche's `rawByteLit?`, the bytes by their node. -/
theorem rawByteLitH?_runs {e : H} {E : Expr} (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E) :
    Runs P env fe s₀ (rawByteLitH? e) (fun st o => match o, rawByteLit? E with
      | none, none => True
      | some t, some b => st.decodeB t = some b
      | _, _ => False) := by
  obtain ⟨v, hv⟩ := view_some he
  unfold rawByteLitH?
  refine bind_det (viewE_ok.mpr ⟨hv, rfl⟩) ?_
  split
  · rename_i w
    rcases decodeE_lit_of_view hv he with ⟨hw, x, rfl, -⟩ | ⟨hw, b, rfl, hb⟩
    · rw [ite_eq_left hw]; exact Runs.pure' hs trivial
    · rw [ite_eq_right hw]; exact Runs.pure' hs hb
  · rename_i hne
    refine Runs.pure' hs ?_
    have : rawByteLit? E = none := by
      unfold rawByteLit?
      split
      · obtain ⟨w, hv', -⟩ := decodeE_byteLit_inv he
        rw [hv] at hv'; exact absurd (Option.some.inj hv') (hne w)
      · rfl
    rw [this]; trivial

/-- `rawNatIdxH?`: con-leche's `rawNatLit?`; the state is read only. -/
theorem rawNatIdxH?_runs {e : H} {E : Expr} (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E) :
    Runs P env fe s₀ (rawNatIdxH? fe e) (fun _ o => o = rawNatLit? E) := by
  obtain ⟨v, hv⟩ := view_some he
  unfold rawNatIdxH?
  refine bind_det (viewE_ok.mpr ⟨hv, rfl⟩) ?_
  split
  · rename_i n
    have h0 := decodeE_of_view hs.wf hv
    rw [he] at h0
    obtain rfl := Option.some.inj h0
    exact Runs.pure' hs rfl
  · rename_i c us
    obtain ⟨C, US, rfl, hC, hUS⟩ := view_const hs.wf hv he
    refine bind_det (levelsNil_run us s₀) ?_
    rw [levelsNil_iff hUS, wkIs, nameIs_iff hs.wf hs.view.wk hC]
    cases US with
    | cons u us' => exact Runs.pure' hs rfl
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      by_cases hz : C = natZeroName
      · rw [ite_eq_left (by simpa [WkN.name] using hz)]
        subst hz
        exact Runs.pure' hs rfl
      · rw [ite_eq_right (by simpa [WkN.name] using hz)]
        refine Runs.pure' hs ?_
        simp only [rawNatLit?, hz, ite_false]
  · rename_i h1 h2
    refine Runs.pure' hs ?_
    cases E with
    | lit l =>
      cases l with
      | natVal n => have hv' := decodeE_natLit_inv he; rw [hv] at hv'; exact absurd (Option.some.inj hv') (h1 n)
      | strVal _ | byteArrayVal _ => rfl
    | const n us =>
      obtain ⟨_, _, hv', -⟩ := decodeE_const_inv he
      rw [hv] at hv'; exact absurd (Option.some.inj hv') (h2 _ _)
    | _ => rfl

theorem byteLitH_runs' (hs : KOKL P env fe s₀) :
    Runs P env fe s₀ (Red.byteLitH fe) (fun _ b => b = byteLitStored env) :=
  fun r s' h => Red.byteLitH_runs hs r s' h

theorem bytesOf_det {t : H} {b : ByteArray} (h : s₀.store.decodeB t = some b) :
    Red.bytesOf t s₀ = .ok (b, s₀) := Red.bytesOf_ok.mpr ⟨h, rfl⟩

/-- **`reduceByteH`** is con-leche's `reduceNat` at a term that none of the `Nat` arms takes. -/
theorem reduceByteH_spec (hk : KnotSpec P env fe eager k) {d : Nat} {e : H} {E : Expr}
    (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E) (hw : Expr.WScoped d E)
    (h1 : ∀ B, E = .app (.const natSuccName []) B → natLitStored env = false)
    (h2 : ∀ (op : NatBinOp) A B, E ≠ .app (.app (.const op.name []) A) B) :
    Step P env fe s₀ (reduceByteH k fe d e) (fun o st =>
      ∃ o', reduceNat (R eager env) env d E = .ok o' ∧ OptSim d st o o') := by
  apply step_of_runs
  have hwf := hs.wf
  obtain ⟨v, hv⟩ := view_some he
  unfold reduceByteH
  refine bind_det (viewE_ok.mpr ⟨hv, rfl⟩) ?_
  split
  · rename_i f₁ b
    obtain ⟨F, B, rfl, hF, hB⟩ := view_app hwf hv he
    obtain ⟨v₂, hv₂⟩ := view_some hF
    refine bind_det (viewE_ok.mpr ⟨hv₂, rfl⟩) ?_
    split
    · rename_i c us
      obtain ⟨C, US, rfl, hC, hUS⟩ := view_const hwf hv₂ hF
      refine bind_det (levelsNil_run us s₀) ?_
      rw [levelsNil_iff hUS]
      cases US with
      | cons u us' => exact Runs.pure' hs ⟨none, rn_const_lv _ _, rfl⟩
      | nil =>
        have hwB : Expr.WScoped d B := (ws_app hw).2
        have hno : ¬ (C = natSuccName ∧ natLitStored env = true) := fun ⟨h, h'⟩ => by
          subst h; rw [h1 B rfl] at h'; cases h'
        simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [wkIs, nameIs_iff hwf hs.view.wk hC]
        by_cases hsz : C = byteArraySizeName
        · rw [ite_eq_left (by simpa [WkN.name] using hsz)]
          refine Runs.bind (hk.whnf_runs hs hB hwB) fun w s₁ _ hs₁ hx₁ ⟨W, hW, hwW, hwhnf⟩ => ?_
          have hwhnf' : (R eager env).whnf d B = .ok W := hwhnf
          have hpure : ∀ o, (match rawByteLit? W with
                | some b => (pure (if byteLitStored env then some (.lit (.natVal b.size)) else none) :
                    CheckM (Option Expr))
                | none => pure none) = .ok o →
              reduceNat (R eager env) env d (.app (.const C []) B) = .ok o := by
            intro o ho
            rw [rn_succ, ite_eq_right hno, ite_eq_left hsz, hwhnf']
            exact ho
          refine Runs.bind (rawByteLitH?_runs hs₁ hW) fun o s₂ _ hs₂ hx₂ ho => ?_
          cases hr : rawByteLit? W with
          | none =>
            cases o with
            | some t => rw [hr] at ho; exact ho.elim
            | none => exact Runs.pure' hs₂ ⟨none, hpure none (by rw [hr]; rfl), rfl⟩
          | some bs =>
            cases o with
            | none => rw [hr] at ho; exact ho.elim
            | some t =>
              rw [hr] at ho
              refine Runs.bind (byteLitH_runs' hs₂) fun fl s₃ _ hs₃ hx₃ hfl => ?_
              subst hfl
              cases hst : byteLitStored env with
              | false => exact Runs.pure' hs₃ ⟨none, hpure none (by rw [hr, hst]; rfl), rfl⟩
              | true =>
                rw [ite_eq_left rfl]
                refine bind_det (bytesOf_det (decodeB_ext hx₃ ho)) ?_
                refine Runs.bind (mkNatLit_runs bs.size hs₃) fun r s₄ _ hs₄ _ hr4 => ?_
                exact Runs.pure' hs₄ ⟨_, hpure (some (.lit (.natVal bs.size))) (by rw [hr, hst]; rfl),
                  ⟨_, hr4, rfl, ws_lit⟩⟩
        · rw [ite_eq_right (by simpa [WkN.name] using hsz)]
          exact Runs.pure' hs ⟨none, by rw [rn_succ, ite_eq_right hno, ite_eq_right hsz]; rfl, rfl⟩
    · rename_i f₂ a
      obtain ⟨F₂, A, rfl, hF₂, hA⟩ := view_app hwf hv₂ hF
      obtain ⟨v₃, hv₃⟩ := view_some hF₂
      refine bind_det (viewE_ok.mpr ⟨hv₃, rfl⟩) ?_
      split
      · rename_i c us
        obtain ⟨C, US, rfl, hC, hUS⟩ := view_const hwf hv₃ hF₂
        refine bind_det (levelsNil_run us s₀) ?_
        rw [levelsNil_iff hUS]
        cases US with
        | cons u us' => exact Runs.pure' hs ⟨none, rn_app2_lv _ _, rfl⟩
        | nil =>
          have hwA : Expr.WScoped d A := (ws_app (ws_app hw).1).2
          have hwB : Expr.WScoped d B := (ws_app hw).2
          have hno := not_disj (C := C) fun op h => h2 op A B (by rw [h])
          simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [wkIs, nameIs_iff hwf hs.view.wk hC]
          by_cases hsz : C = byteArrayGetAsNatName
          · rw [ite_eq_left (by simpa [WkN.name] using hsz)]
            refine Runs.bind (hk.whnf_runs hs hA hwA) fun w₁ s₁ _ hs₁ hx₁ ⟨W₁, hW₁, hwW₁, hwhnf₁⟩ => ?_
            have hwhnf₁' : (R eager env).whnf d A = .ok W₁ := hwhnf₁
            have hpure : ∀ o, (match rawByteLit? W₁ with
                  | some ba => ((R eager env).whnf d B >>= fun w => match rawNatLit? w with
                    | some i => pure (if byteLitStored env then some (.lit (.natVal (byteGetAsNat ba i))) else none)
                    | none => pure none : CheckM (Option Expr))
                  | none => pure none) = .ok o →
                reduceNat (R eager env) env d (.app (.app (.const C []) A) B) = .ok o := by
              intro o ho
              rw [rn_bin, ite_eq_right hno, ite_eq_left hsz, hwhnf₁']
              exact ho
            refine Runs.bind (rawByteLitH?_runs hs₁ hW₁) fun o s₂ _ hs₂ hx₂ ho => ?_
            cases hr : rawByteLit? W₁ with
            | none =>
              cases o with
              | some t => rw [hr] at ho; exact ho.elim
              | none => exact Runs.pure' hs₂ ⟨none, hpure none (by rw [hr]; rfl), rfl⟩
            | some bs =>
              cases o with
              | none => rw [hr] at ho; exact ho.elim
              | some t =>
                rw [hr] at ho
                have hB₂ := decodeE_ext (hx₁.trans hx₂) hB
                refine Runs.bind (hk.whnf_runs hs₂ hB₂ hwB) fun w₂ s₃ _ hs₃ hx₃ ⟨W₂, hW₂, hwW₂, hwhnf₂⟩ => ?_
                have hwhnf₂' : (R eager env).whnf d B = .ok W₂ := hwhnf₂
                refine Runs.bind (rawNatIdxH?_runs hs₃ hW₂) fun oi s₄ _ hs₄ hx₄ hoi => ?_
                subst hoi
                cases hi : rawNatLit? W₂ with
                | none =>
                  exact Runs.pure' hs₄ ⟨none, hpure none (by
                    rw [hr]; simp only [hwhnf₂', bind, Except.bind, hi]; rfl), rfl⟩
                | some i =>
                  refine Runs.bind (byteLitH_runs' hs₄) fun fl s₅ _ hs₅ hx₅ hfl => ?_
                  subst hfl
                  cases hst : byteLitStored env with
                  | false =>
                    exact Runs.pure' hs₅ ⟨none, hpure none (by
                      rw [hr]; simp only [hwhnf₂', bind, Except.bind, hi, hst]; rfl), rfl⟩
                  | true =>
                    rw [ite_eq_left rfl]
                    refine bind_det (bytesOf_det (decodeB_ext (hx₃.trans (hx₄.trans hx₅)) ho)) ?_
                    refine Runs.bind (mkNatLit_runs (byteGetAsNat bs i) hs₅) fun r s₆ _ hs₆ _ hr6 => ?_
                    exact Runs.pure' hs₆ ⟨_, hpure (some (.lit (.natVal (byteGetAsNat bs i)))) (by
                      rw [hr]; simp only [hwhnf₂', bind, Except.bind, hi, hst]; rfl), ⟨_, hr6, rfl, ws_lit⟩⟩
          · rw [ite_eq_right (by simpa [WkN.name] using hsz)]
            exact Runs.pure' hs ⟨none, by rw [rn_bin, ite_eq_right hno, ite_eq_right hsz]; rfl, rfl⟩
      · rename_i hnc
        exact Runs.pure' hs ⟨none, rn_app2_other _ _ (view_not_const hv₃ hF₂ hnc), rfl⟩
    · rename_i hnc hna
      exact Runs.pure' hs ⟨none, rn_app_other _ _ (view_not_app hv₂ hF hna) (view_not_const hv₂ hF hnc), rfl⟩
  · rename_i hna
    exact Runs.pure' hs ⟨none, rn_not_app _ _ (view_not_app hv he hna), rfl⟩

theorem reduceNatH_spec (hk : KnotSpec P env fe eager k) {d : Nat} {e : H} {E : Expr}
    (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E) (hw : Expr.WScoped d E) :
    Step P env fe s₀ (reduceNatH k fe d e) (fun o st =>
      ∃ o', reduceNat (R eager env) env d E = .ok o' ∧ OptSim d st o o') := by
  apply step_of_runs
  have hwf := hs.wf
  obtain ⟨v, hv⟩ := view_some he
  unfold reduceNatH
  refine bind_det (viewE_ok.mpr ⟨hv, rfl⟩) ?_
  split
  · rename_i f₁ b
    obtain ⟨F, B, rfl, hF, hB⟩ := view_app hwf hv he
    obtain ⟨v₂, hv₂⟩ := view_some hF
    refine bind_det (viewE_ok.mpr ⟨hv₂, rfl⟩) ?_
    split
    · rename_i c us
      obtain ⟨C, US, rfl, hC, hUS⟩ := view_const hwf hv₂ hF
      refine bind_det (levelsNil_run us s₀) ?_
      rw [levelsNil_iff hUS]
      cases US with
      | cons u us' =>
        exact Runs.pure' hs ⟨none, rn_const_lv _ _, rfl⟩
      | nil =>
        have hwB : Expr.WScoped d B := (ws_app hw).2
        simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [wkIs, nameIs_iff hwf hs.view.wk hC]
        by_cases hsucc : C = natSuccName
        case neg =>
          rw [ite_eq_right (by simpa [WkN.name] using hsucc)]
          exact runs_of_step (reduceByteH_spec hk hs he hw
            (fun B' h => absurd (Expr.const.inj (Expr.app.inj h).1).1 hsucc) (fun op A' B' h => by cases h))
        rw [ite_eq_left (by simpa [WkN.name] using hsucc)]
        refine bind_det (natLitV_run s₀) ?_
        rw [natLitH_eq hwf hs.view.wk hs.view]
        by_cases hcond : C = natSuccName ∧ natLitStored env = true
        · rw [ite_eq_left hcond.2]
          refine Runs.bind (hk.whnf_runs hs hB hwB) fun w s₁ _ hs₁ hx₁ ⟨W, hW, hwW, hwhnf⟩ => ?_
          refine Runs.bind (runs_of_step (rawNatLitH?_spec hs₁ hW)) fun o s₂ _ hs₂ hx₂ ho => ?_
          have hwhnf' : (R eager env).whnf d B = .ok W := hwhnf
          cases o with
          | none =>
            refine Runs.pure' hs₂ ⟨none, ?_, rfl⟩
            rw [rn_succ, ite_eq_left hcond, hwhnf']
            simp only [bind, Except.bind]
            rw [← rawNatLitC_eq, ← ho]; rfl
          | some n =>
            refine bind_det (maxNat_run s₂) ?_
            split
            · exact failE_bind
            · refine Runs.bind (mkNatLit_runs (n + 1) hs₂) fun r s₃ _ hs₃ hx₃ hr => ?_
              refine Runs.pure' hs₃ ⟨some (.lit (.natVal (n + 1))), ?_, ⟨_, hr, rfl, ws_lit⟩⟩
              rw [rn_succ, ite_eq_left hcond, hwhnf']
              simp only [bind, Except.bind]
              rw [← rawNatLitC_eq, ← ho]; rfl
        · rw [ite_eq_right (fun h => hcond ⟨hsucc, h⟩)]
          exact Runs.pure' hs ⟨none, by
            rw [rn_succ, ite_eq_right hcond, ite_eq_right (by rw [hsucc]; decide)]; rfl, rfl⟩
    · rename_i f₂ a
      obtain ⟨F₂, A, rfl, hF₂, hA⟩ := view_app hwf hv₂ hF
      obtain ⟨v₃, hv₃⟩ := view_some hF₂
      refine bind_det (viewE_ok.mpr ⟨hv₃, rfl⟩) ?_
      split
      · rename_i c us
        obtain ⟨C, US, rfl, hC, hUS⟩ := view_const hwf hv₃ hF₂
        refine bind_det (levelsNil_run us s₀) ?_
        rw [levelsNil_iff hUS]
        cases US with
        | cons u us' =>
          exact Runs.pure' hs ⟨none, rn_app2_lv _ _, rfl⟩
        | nil =>
          have hwA : Expr.WScoped d A := (ws_app (ws_app hw).1).2
          have hwB : Expr.WScoped d B := (ws_app hw).2
          simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [natBinOpOfH_eq hs.toKOK hC]
          split
          · rename_i op hop
            have hCop := ofName_some hop
            subst hCop
            refine Runs.bind (hk.whnf_runs hs hA hwA) fun w₁ s₁ _ hs₁ hx₁ ⟨W₁, hW₁, hwW₁, hwhnf₁⟩ => ?_
            refine Runs.bind (runs_of_step (rawNatLitH?_spec hs₁ hW₁)) fun o₁ s₂ _ hs₂ hx₂ ho₁ => ?_
            have hwhnf₁' : (R eager env).whnf d A = .ok W₁ := hwhnf₁
            cases o₁ with
            | none =>
              refine Runs.pure' hs₂ ⟨none, ?_, rfl⟩
              rw [rn_bin, ite_eq_left (name_disj op), hwhnf₁']
              simp only [bind, Except.bind]
              rw [← rawNatLitC_eq, ← ho₁]; rfl
            | some n₁ =>
              have hB₂ := decodeE_ext (hx₁.trans hx₂) hB
              refine Runs.bind (hk.whnf_runs hs₂ hB₂ hwB) fun w₂ s₃ _ hs₃ hx₃ ⟨W₂, hW₂, hwW₂, hwhnf₂⟩ => ?_
              refine Runs.bind (runs_of_step (rawNatLitH?_spec hs₃ hW₂)) fun o₂ s₄ _ hs₄ hx₄ ho₂ => ?_
              have hwhnf₂' : (R eager env).whnf d B = .ok W₂ := hwhnf₂
              cases o₂ with
              | none =>
                refine Runs.pure' hs₄ ⟨none, ?_, rfl⟩
                rw [rn_bin, ite_eq_left (name_disj op), hwhnf₁']
                simp only [bind, Except.bind]
                rw [← rawNatLitC_eq, ← ho₁]
                simp only
                rw [hwhnf₂']
                simp only
                rw [← rawNatLitC_eq, ← ho₂]; rfl
              | some n₂ =>
                have hpure : reduceNat (R eager env) env d (.app (.app (.const op.name []) A) B) =
                    .ok (some (op.result n₁ n₂)) := by
                  rw [rn_bin, ite_eq_left (name_disj op), hwhnf₁']
                  simp only [bind, Except.bind]
                  rw [← rawNatLitC_eq, ← ho₁]
                  simp only
                  rw [hwhnf₂']
                  simp only
                  rw [← rawNatLitC_eq, ← ho₂]
                  simp only [natOpResult_name]; rfl
                refine bind_det (maxNat_run s₄) ?_
                split
                · exact Runs.failE'
                · split
                  · rename_i x hx
                    split
                    · exact failE_bind
                    · refine Runs.bind (mkNatLit_runs x hs₄) fun r s₅ _ hs₅ hx₅ hr => ?_
                      refine Runs.pure' hs₅ ⟨_, hpure, ⟨_, hr, by rw [nbv_inl hx], ws_lit⟩⟩
                  · rename_i t ht
                    refine Runs.bind (lsNil_runs hs₄) fun l s₅ _ hs₅ hx₅ hl => ?_
                    have hn := hs₅.view.wk (if t then .boolTrueName else .boolFalseName)
                    refine Runs.bind (mkConst_runs hs₅ hn hl) fun r s₆ _ hs₆ hx₆ hr => ?_
                    refine Runs.pure' hs₆ ⟨_, hpure, ⟨_, hr, ?_, ws_const⟩⟩
                    rw [nbv_inr ht]; cases t <;> rfl
          · rename_i hop
            exact runs_of_step (reduceByteH_spec hk hs he hw (fun B' h => by cases h)
              (fun op A' B' h => absurd (Expr.const.inj (Expr.app.inj (Expr.app.inj h).1).1).1 (ofName_none hop op)))
      · rename_i hnc
        exact Runs.pure' hs ⟨none, rn_app2_other _ _ (view_not_const hv₃ hF₂ hnc), rfl⟩
    · rename_i hnc hna
      exact Runs.pure' hs ⟨none, rn_app_other _ _ (view_not_app hv₂ hF hna) (view_not_const hv₂ hF hnc), rfl⟩
  · rename_i hna
    exact Runs.pure' hs ⟨none, rn_not_app _ _ (view_not_app hv he hna), rfl⟩

/-- The loop at every fuel, from every state (the induction of `whnfLoopH_spec`). -/
theorem whnfLoopH_spec_all (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {d : Nat} (n : Nat) :
    ∀ {s₀ : RState} {e : H} {E : Expr}, KOKL P env fe s₀ → s₀.store.decodeE e = some E →
    Expr.WScoped d E →
    Step P env fe s₀ (whnfLoopH k fe d n e) (fun r st => SimE (fun d' x => whnfLoop (R eager env) env d' n x) d E st r) := by
  induction n with
  | zero =>
    intro s₀ e E hs he hw
    exact step_of_runs Runs.throw'
  | succ n ih =>
    intro s₀ e E hs he hw
    apply step_of_runs
    simp only [whnfLoopH]
    refine Runs.bind (triple_iff_run.mp (hk.whnfCore false s₀ d e E hs he hw))
      fun e₁ s₁ _ hs₁ hx₁ ⟨E₁, hE₁, hwE₁, hwc⟩ => ?_
    have hwc' : (R eager env).whnfCore false d E = .ok E₁ := hwc
    refine Runs.bind (runs_of_step (reduceNatH_spec hk hs₁ hE₁ hwE₁))
      fun o s₂ _ hs₂ hx₂ ⟨o', hrn, hos⟩ => ?_
    cases o with
    | some e₂ =>
      obtain ⟨V₂, hV₂, rfl, hwV₂⟩ := hos
      refine Runs.bind (runs_of_step (isLitH_spec hs₂ hV₂)) fun b s₃ _ hs₃ hx₃ hb => ?_
      subst hb
      cases hl : V₂.isLit with
      | true =>
        simp only [ite_true]
        refine Runs.pure' hs₃ ⟨V₂, decodeE_ext hx₃ hV₂, hwV₂, ?_⟩
        show whnfLoop (R eager env) env d (n + 1) E = _; rw [wl_step hwc', hrn]; simp only [bind, Except.bind, hl, ite_true]; rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        refine (runs_of_step (ih hs₃ (decodeE_ext hx₃ hV₂) hwV₂)).mono
          fun st r _ ⟨v, hv, hwv, hl2⟩ => ⟨v, hv, hwv, ?_⟩
        show whnfLoop (R eager env) env d (n + 1) E = _; rw [wl_step hwc', hrn]; simp only [bind, Except.bind, hl, Bool.false_eq_true, ite_false]; exact hl2
    | none =>
      cases hos
      refine Runs.bind (runs_of_step (unfoldDefinitionH_spec henv hs₂ (decodeE_ext hx₂ hE₁) hwE₁))
        fun o₂ s₃ _ hs₃ hx₃ hou => ?_
      cases o₂ with
      | some e₂ =>
        obtain ⟨V₂, hV₂, hu, hwV₂⟩ := hou
        refine (runs_of_step (ih hs₃ hV₂ hwV₂)).mono
          fun st r _ ⟨v, hv, hwv, hl2⟩ => ⟨v, hv, hwv, ?_⟩
        show whnfLoop (R eager env) env d (n + 1) E = _; rw [wl_step hwc', hrn]; simp only [bind, Except.bind, hu]; exact hl2
      | none =>
        refine Runs.pure' hs₃ ⟨E₁, decodeE_ext (hx₂.trans hx₃) hE₁, hwE₁, ?_⟩
        show whnfLoop (R eager env) env d (n + 1) E = _; rw [wl_step hwc', hrn]
        simp only [bind, Except.bind, show unfoldDefinition env E₁ = none from hou]; rfl

theorem whnfLoopH_spec (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {d : Nat} (n : Nat)
    {e : H} {E : Expr} (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E)
    (hw : Expr.WScoped d E) :
    Step P env fe s₀ (whnfLoopH k fe d n e) (fun r st => SimE (fun d' x => whnfLoop (R eager env) env d' n x) d E st r) :=
  whnfLoopH_spec_all hk henv n hs he hw

/-- **M3c's whnf body meets its L-RED triple**. -/
theorem whnfBodyH_spec (henv : EnvWF env) :
    ∀ eager k, KnotSpec P env fe eager k →
      BodySpecS P env fe eager .whnf (whnfBodyH fe eager k) := by
  intro eager k hk s₀ d i e hs hd hw
  have h := whnfLoopH_spec hk henv RoundBudget.ownRounds hs hd hw
  refine triple_iff_run.mpr fun r s' hr => ?_
  obtain ⟨h1, h2, v, hv, hwv, hl⟩ := step_iff_run.mp h r s' hr
  obtain ⟨hv', hc⟩ := whnf_of_own (P := P) (st := s'.store) henv hw (Nat.le_refl _) hl
  exact ⟨h1, h2, ⟨v, hv, hwv, hv'⟩, hc⟩

end ConLecheX86.Link.M3c
