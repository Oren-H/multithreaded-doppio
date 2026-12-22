module

public import ConLecheX86.M2.Mark

public section

namespace ConLecheX86.Link.Kept

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Link

/-- A sequenced walk is sound when its first part is sound and the rest is sound under the first's answer. -/
theorem seqWS {σ : Type} {Inv : σ → Prop} {r : Option (Bool × σ)} {k : σ → Option (Bool × σ)}
    {P R : Prop} {b : Bool} {s' : σ}
    (hr : ∀ b s, r = some (b, s) → (b = true → P) ∧ Inv s)
    (hk : ∀ s, Inv s → P → ∀ b s', k s = some (b, s') → (b = true → R) ∧ Inv s')
    (h : seqW r k = some (b, s')) : (b = true → R) ∧ Inv s' := by
  cases r with
  | none => simp [seqW] at h
  | some p =>
    obtain ⟨b1, s1⟩ := p
    cases b1 with
    | true =>
      simp only [seqW] at h
      exact hk s1 (hr true s1 rfl).2 ((hr true s1 rfl).1 rfl) b s' h
    | false =>
      simp only [seqW, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun h => absurd h (by simp), (hr false s1 rfl).2⟩

theorem fin_some {σ : Type} {Inv : σ → Prop} {R : Prop} {x s' : σ} {b : Bool} (hR : R) (hI : Inv x)
    (h : some (true, x) = some (b, s')) : (b = true → R) ∧ Inv s' := by
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨fun _ => hR, hI⟩

/-- **The constants walk is sound with literal flags that only imply the environment's.** -/
theorem crGo_sound {st : Store} {V : EnvV} {env : Env} {litNat : Bool} {litStr : Bool × Bool}
    (hok : EnvOKV st V env) (hN : litNat = true → natLitStored env = true)
    (hS : (litStr.1 = true → strLitKept env = true) ∧ (litStr.2 = true → byteLitStored env = true))
    {base : HSet} (hbase : VisE (fun e => resolves env e) st base) (vis₀ : HSet) :
    ∀ (h : Handle) (vis vis' : HSet) (b : Bool) (e : Expr), CrInv st env vis₀ vis →
      crGo st V litNat litStr base h vis = some (b, vis') → st.decodeE h = some e →
      (b = true → resolves env e = true) ∧ CrInv st env vis₀ vis' := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro vis vis' b e hvis hrun hd
  rw [crGo] at hrun
  by_cases hc : (base.contains h || vis.contains h) = true
  · simp only [hc, ite_true, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    rcases Bool.or_eq_true_iff.mp hc with hc | hc
    · exact ⟨fun _ => hbase.hit hc hd, hvis⟩
    · exact ⟨fun _ => hvis.1.hit hc hd, hvis⟩
  simp only [hc, Bool.false_eq_true, ite_false] at hrun
  obtain ⟨v, hv⟩ := dE_view hd
  rw [hv] at hrun
  cases v with
  | bvar i =>
    obtain rfl := dE_bvar hv hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    have hp : resolves env (Expr.bvar i) = true := by simp [resolves]
    exact ⟨fun _ => hp, hvis.insert hd hp⟩
  | sort u =>
    obtain ⟨U, _, rfl⟩ := dE_sort hv hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    have hp : resolves env (Expr.sort U) = true := by simp [resolves]
    exact ⟨fun _ => hp, hvis.insert hd hp⟩
  | natLit n =>
    obtain rfl := dE_natLit hv hd
    have hval : resolves env (Expr.lit (.natVal n)) = natLitStored env := by
      simp [resolves, natLitStored]
    cases hl : litNat with
    | true =>
      simp only [hl, ite_true, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      have hp : resolves env (Expr.lit (.natVal n)) = true := by rw [hval]; exact hN hl
      exact ⟨fun _ => hp, hvis.insert hd hp⟩
    | false =>
      simp only [hl, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨fun h => absurd h (by simp), hvis⟩
  | strLit x =>
    have hval := dE_strLit_res env hv hd
    have hS' : litFlagAt litStr x = true → litFlagAt (strLitKept env, byteLitStored env) x = true := by
      unfold litFlagAt; split
      · exact hS.1
      · exact hS.2
    cases hl : litFlagAt litStr x with
    | true =>
      simp only [hl, ite_true, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      have hp : resolves env e = true := by rw [hval]; exact hS' hl
      exact ⟨fun _ => hp, hvis.insert hd hp⟩
    | false =>
      simp only [hl, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨fun h => absurd h (by simp), hvis⟩
  | const n us =>
    obtain ⟨N, Us, hN', _, rfl⟩ := dE_const hv hd
    have hval : resolves env (Expr.const N Us) = (V.findV st n).isSome := by
      simp only [resolves, findV_isSome hok hN']
    by_cases hf : (V.findV st n).isSome = true
    · simp only [hf, ite_true, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      have hp : resolves env (Expr.const N Us) = true := by rw [hval, hf]
      exact ⟨fun _ => hp, hvis.insert hd hp⟩
    · simp only [hf, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨fun h => absurd h (by simp), hvis⟩
  | fvar i ty =>
    obtain ⟨hty, t, hdt, rfl⟩ := dE_fvar hv hd
    simp only [hty, dite_true] at hrun
    exact seqWS (fun b s hr => ih ty hty vis s b t hvis hr hdt)
      (fun s hs hp b s' hk => fin_some (by simp [resolves, hp]) (hs.insert hd
        (by simp [resolves, hp])) hk) hrun
  | app f a =>
    obtain ⟨hf, ha, ef, ea, hdf, hda, rfl⟩ := dE_app hv hd
    simp only [hf, ha, dite_true] at hrun
    exact seqWS (fun b s hr => ih f hf vis s b ef hvis hr hdf)
      (fun s hs hp b s' hk => seqWS (fun b s2 hr => ih a ha s s2 b ea hs hr hda)
        (fun s2 hs2 hq b s2' hk2 => fin_some (by simp [resolves, hp, hq])
          (hs2.insert hd (by simp [resolves, hp, hq])) hk2) hk) hrun
  | lam ty bd =>
    obtain ⟨hf, ha, ef, ea, hdf, hda, rfl⟩ := dE_lam hv hd
    simp only [hf, ha, dite_true] at hrun
    exact seqWS (fun b s hr => ih ty hf vis s b ef hvis hr hdf)
      (fun s hs hp b s' hk => seqWS (fun b s2 hr => ih bd ha s s2 b ea hs hr hda)
        (fun s2 hs2 hq b s2' hk2 => fin_some (by simp [resolves, hp, hq])
          (hs2.insert hd (by simp [resolves, hp, hq])) hk2) hk) hrun
  | forallE ty bd =>
    obtain ⟨hf, ha, ef, ea, hdf, hda, rfl⟩ := dE_forallE hv hd
    simp only [hf, ha, dite_true] at hrun
    exact seqWS (fun b s hr => ih ty hf vis s b ef hvis hr hdf)
      (fun s hs hp b s' hk => seqWS (fun b s2 hr => ih bd ha s s2 b ea hs hr hda)
        (fun s2 hs2 hq b s2' hk2 => fin_some (by simp [resolves, hp, hq])
          (hs2.insert hd (by simp [resolves, hp, hq])) hk2) hk) hrun
  | letE ty w bd =>
    obtain ⟨h1, h2, h3, et, ew, eb, hd1, hd2, hd3, rfl⟩ := dE_letE hv hd
    simp only [h1, h2, h3, dite_true] at hrun
    exact seqWS (fun b s hr => ih ty h1 vis s b et hvis hr hd1)
      (fun s hs hp b s' hk => seqWS (fun b s2 hr => ih w h2 s s2 b ew hs hr hd2)
        (fun s2 hs2 hq b s2' hk2 => seqWS (fun b s3 hr => ih bd h3 s2 s3 b eb hs2 hr hd3)
          (fun s3 hs3 ht b s3' hk3 => fin_some (by simp [resolves, hp, hq, ht])
            (hs3.insert hd (by simp [resolves, hp, hq, ht])) hk3) hk2) hk) hrun
  | proj sn i x =>
    obtain ⟨hx, N, ex, hN', hdx, rfl⟩ := dE_proj hv hd
    have hfind := findV_isSome hok hN'
    by_cases hf : (V.findV st sn).isSome = true
    · simp only [hf, ite_true, hx, dite_true] at hrun
      exact seqWS (fun b s hr => ih x hx vis s b ex hvis hr hdx)
        (fun s hs hp b s' hk => fin_some (by simp [resolves, ← hfind, hf, hp])
          (hs.insert hd (by simp [resolves, ← hfind, hf, hp])) hk) hrun
    · simp only [hf, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨fun h => absurd h (by simp), hvis⟩

/-- **The marking walk with literal flags that only imply the environment's**: only R bits change, every
bit it leaves set resolves in the view's environment (at a view with an empty overlay). -/
theorem resMarkH_sound {st : Store} {V : EnvV} {env : Env} {litNat : Bool} {litStr : Bool × Bool} (hwf : st.WF)
    (hok : EnvOKV st V env) (hR : V.ovl = [] → ResOK env st)
    (hN : litNat = true → natLitStored env = true) (hS : (litStr.1 = true → strLitKept env = true) ∧ (litStr.2 = true → byteLitStored env = true))
    {h : Handle} {e : Expr} (hd : st.decodeE h = some e) {b : Bool} {st' : Store}
    (hrun : resMarkH st V litNat litStr h = some (b, st')) :
    st' = { st with res := st'.res } ∧ (V.ovl = [] → ResOK env st') ∧ st'.WF ∧ EnvOKV st' V env ∧
      Store.Ext st st' := by
  unfold resMarkH at hrun
  by_cases ho : V.ovl.isEmpty = true
  · simp only [ho, ite_true, Option.map_eq_some_iff] at hrun
    obtain ⟨⟨b', r⟩, hr, heq⟩ := hrun
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have hR0 : ResOK env st := hR (List.isEmpty_iff.mp ho)
    have hok0 := EnvOKV_res st {} hok
    have hd0 : ({ st with res := {} } : Store).decodeE h = some e := by rw [decodeE_res]; exact hd
    have hI : CrInv ({ st with res := {} } : Store) env st.res st.res :=
      ⟨fun x hx => by
        obtain ⟨e', hd', hp⟩ := hR0 x hx
        exact ⟨e', by rw [decodeE_res]; exact hd', hp⟩, fun x hx => hx⟩
    obtain ⟨-, hvis, -⟩ := crGo_sound hok0 hN hS (VisE.empty _ _) st.res h st.res r b' e hI hr hd0
    refine ⟨rfl, fun _ x hx => ?_, WF_res st r hwf, EnvOKV_res st r hok, Ext_res st r⟩
    obtain ⟨e', hd', hp⟩ := hvis x hx
    rw [decodeE_res] at hd'
    exact ⟨e', by rw [decodeE_res]; exact hd', hp⟩
  · simp only [ho, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at hrun
    obtain ⟨b', -, heq⟩ := hrun
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨rfl, fun h0 => absurd (List.isEmpty_iff.mpr h0) ho, hwf, hok, Store.Ext.refl st⟩

/-- **THE REFRESH STEP, the model's form**: at a view with an empty overlay, `resMarkH`
with the STORE's literal flags keeps `KOK` on the marked store. -/
theorem KOK.resMarkS {P env : Env} {fe : EnvV} {s : RState} {k : Handle} {e : Expr} {b : Bool}
    {st' : Store} (h : KOK P env fe s) (hV : fe.ovl = []) (hd : s.store.decodeE k = some e)
    (hrun : resMarkH s.store fe s.store.natRes s.store.strRes k = some (b, st')) :
    KOK P env fe { s with store := st' } := by
  have hP : env = P := view_env_of_nil hV h.base h.view
  subst hP
  obtain ⟨hm, hR, hwf', hv', hx⟩ :=
    resMarkH_sound h.wf h.view (fun _ => h.res) h.base.natRes h.base.strRes hd hrun
  have hdecl : st'.decl = s.store.decl := by have := congrArg Store.decl hm; exact this
  have hnat : st'.natRes = s.store.natRes := by have := congrArg Store.natRes hm; exact this
  have hstr : st'.strRes = s.store.strRes := by have := congrArg Store.strRes hm; exact this
  exact KOK.withStore h hwf' hx (hR hV) (EnvOK.grow h.base hwf' hx hdecl hnat hstr) hv'

/-- The same at a view with an overlay: `resMarkH` changes nothing there. -/
theorem resMarkH_ovl {st : Store} {V : EnvV} {litNat : Bool} {litStr : Bool × Bool} {h : Handle} {b : Bool} {st' : Store}
    (hV : V.ovl ≠ []) (hrun : resMarkH st V litNat litStr h = some (b, st')) : st' = st := by
  unfold resMarkH at hrun
  have ho : V.ovl.isEmpty = false := by
    cases hl : V.ovl with
    | nil => exact absurd hl hV
    | cons _ _ => rfl
  simp only [ho, Bool.false_eq_true, ite_false, Option.map_eq_some_iff, Prod.mk.injEq] at hrun
  obtain ⟨_, -, -, rfl⟩ := hrun
  rfl

end ConLecheX86.Link.Kept
