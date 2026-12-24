module

public import ConLecheX86.M2.Flush

public section

namespace ConLecheX86.Link.Kept

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

/-! ## The handle fields of a record and their renaming -/

/-- The handle fields of a constant value. -/
@[expose] def _root_.ConLecheX86.Model.CValH.hs (cv : CValH) : List Handle := cv.name :: cv.type :: cv.lps
@[expose] def _root_.ConLecheX86.Model.CValH.mapH (ρ : Handle → Handle) (cv : CValH) : CValH :=
  ⟨ρ cv.name, cv.lps.map ρ, ρ cv.type⟩

/-- The handle fields of a rule's fire. -/
@[expose] def _root_.ConLecheX86.Model.RecRuleFireH.hs : RecRuleFireH → List Handle
  | .plain => []
  | .nested lv ps => lv ++ ps
  | .levels lv => lv
@[expose] def _root_.ConLecheX86.Model.RecRuleFireH.mapH (ρ : Handle → Handle) : RecRuleFireH → RecRuleFireH
  | .plain => .plain
  | .nested lv ps => .nested (lv.map ρ) (ps.map ρ)
  | .levels lv => .levels (lv.map ρ)

/-- The handle fields of a rule. -/
@[expose] def _root_.ConLecheX86.Model.RecRuleH.hs (r : RecRuleH) : List Handle := r.ctor :: r.rhs :: r.fire.hs
@[expose] def _root_.ConLecheX86.Model.RecRuleH.mapH (ρ : Handle → Handle) (r : RecRuleH) : RecRuleH :=
  ⟨ρ r.ctor, r.nfields, r.fire.mapH ρ, ρ r.rhs⟩

/-- The handle fields of an inductive's capabilities. -/
@[expose] def _root_.ConLecheX86.Model.IndCapsH.hs (c : IndCapsH) : List Handle := c.all ++ c.ctors
@[expose] def _root_.ConLecheX86.Model.IndCapsH.mapH (ρ : Handle → Handle) (c : IndCapsH) : IndCapsH :=
  { c with all := c.all.map ρ, ctors := c.ctors.map ρ }

/-- The handle fields of a constant record. -/
@[expose] def _root_.ConLecheX86.Model.CInfoH.hs : CInfoH → List Handle
  | .axiomInfo v => v.hs
  | .defnInfo v x _ => x :: v.hs
  | .thmInfo v => v.hs
  | .indInfo v c => v.hs ++ c.hs
  | .ctorInfo v _ _ T => T :: v.hs
  | .recInfo v _ _ _ rs => v.hs ++ rs.flatMap RecRuleH.hs
@[expose] def _root_.ConLecheX86.Model.CInfoH.mapH (ρ : Handle → Handle) : CInfoH → CInfoH
  | .axiomInfo v => .axiomInfo (v.mapH ρ)
  | .defnInfo v x h => .defnInfo (v.mapH ρ) (ρ x) h
  | .thmInfo v => .thmInfo (v.mapH ρ)
  | .indInfo v c => .indInfo (v.mapH ρ) (c.mapH ρ)
  | .ctorInfo v nP nF T => .ctorInfo (v.mapH ρ) nP nF (ρ T)
  | .recInfo v mI rP isK rs => .recInfo (v.mapH ρ) mI rP isK (rs.map (RecRuleH.mapH ρ))

/-- The handle fields of a projection table. -/
@[expose] def _root_.ConLecheX86.Model.ProjTableH.hs (t : ProjTableH) : List Handle :=
  t.structName :: t.ctor :: (t.levelParams ++ t.bodies.toList)
@[expose] def _root_.ConLecheX86.Model.ProjTableH.mapH (ρ : Handle → Handle) (t : ProjTableH) : ProjTableH :=
  { t with structName := ρ t.structName, levelParams := t.levelParams.map ρ, ctor := ρ t.ctor,
           bodies := t.bodies.map ρ }

@[expose] def _root_.ConLecheX86.Model.EnvT.mapH (ρ : Handle → Handle) (E : EnvT) : EnvT :=
  ⟨E.consts.map (CInfoH.mapH ρ), E.tables.map (ProjTableH.mapH ρ)⟩

/-! ## Renaming with equal decodes -/

structure RenAt (st st' : Store) (ρ : Handle → Handle) (h : Handle) : Prop where
  e : ∀ x, st.decodeE h = some x → st'.decodeE (ρ h) = some x
  n : ∀ x, st.decodeN h = some x → st'.decodeN (ρ h) = some x
  l : ∀ x, st.decodeL h = some x → st'.decodeL (ρ h) = some x

theorem RenAt.of_kept {st st' : Store} {K : Handle → Bool} {ρ : Handle → Handle} {h : Handle}
    (hk : DecKept st st' K) (hK : K h = true) (hρ : ρ h = h) : RenAt st st' ρ h :=
  ⟨fun x hx => by rw [hρ]; exact hk.e h x hK hx, fun x hx => by rw [hρ]; exact hk.n h x hK hx,
   fun x hx => by rw [hρ]; exact hk.l h x hK hx⟩

theorem mapM_ren {α γ : Type} {f g : α → Option γ} {m : α → α} :
    ∀ {l : List α} {ys : List γ}, (∀ x ∈ l, ∀ y, f x = some y → g (m x) = some y) →
      l.mapM f = some ys → (l.map m).mapM g = some ys
  | [], ys, _, h => by simpa using h
  | x :: l, ys, H, h => by
    have ih : ∀ {ys : List γ}, l.mapM f = some ys → (l.map m).mapM g = some ys :=
      fun h' => mapM_ren (fun y hy => H y (List.mem_cons_of_mem _ hy)) h'
    rw [List.mapM_cons] at h
    rw [List.map_cons, List.mapM_cons]
    cases hx : f x with
    | none => simp [hx] at h
    | some a =>
      cases hr : l.mapM f with
      | none => simp [hx, hr] at h
      | some as =>
        simp only [hx, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
        cases h
        have h1 := H x List.mem_cons_self a hx
        have h2 := ih hr
        simp [h1, h2]

/-- A pointwise decode of a list that succeeds succeeds at every element. -/
theorem mapM_some_mem {α γ : Type} {f : α → Option γ} :
    ∀ {l : List α} {ys : List γ}, l.mapM f = some ys → ∀ x ∈ l, ∃ y, f x = some y
  | [], _, _, x, hx => by simp at hx
  | a :: l, ys, h, x, hx => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hr : l.mapM f with
      | none => simp [ha, hr] at h
      | some bs =>
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨b, ha⟩
        · exact mapM_some_mem hr x hx'

theorem decCV_ren {st st' : Store} {ρ : Handle → Handle} {cv : CValH} {v : ConstantVal}
    (H : ∀ h ∈ cv.hs, RenAt st st' ρ h) (hd : st.decCV cv = some v) : st'.decCV (cv.mapH ρ) = some v := by
  unfold Store.decCV at hd ⊢
  unfold Store.decNs at hd ⊢
  cases h1 : st.decodeN cv.name with
  | none => simp [h1] at hd
  | some a =>
    cases h2 : cv.lps.mapM st.decodeN with
    | none => simp [h1, h2] at hd
    | some b =>
      cases h3 : st.decodeE cv.type with
      | none => simp [h1, h2, h3] at hd
      | some c =>
        simp only [h1, h2, h3, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hd
        cases hd
        have e1 := (H cv.name (by simp [CValH.hs])).n a h1
        have e2 : (cv.lps.map ρ).mapM st'.decodeN = some b :=
          mapM_ren (fun x hx y hy => (H x (by simp [CValH.hs, hx])).n y hy) h2
        have e3 := (H cv.type (by simp [CValH.hs])).e c h3
        simp [CValH.mapH, e1, e2, e3]

theorem decFire_ren {st st' : Store} {ρ : Handle → Handle} {f : RecRuleFireH} {v : RecRuleFire}
    (H : ∀ h ∈ f.hs, RenAt st st' ρ h) (hd : st.decFire f = some v) :
    st'.decFire (f.mapH ρ) = some v := by
  cases f with
  | plain => simpa [RecRuleFireH.mapH, Store.decFire] using hd
  | nested lv ps =>
    simp only [Store.decFire, Store.decLs, Store.decEs] at hd
    cases h1 : lv.mapM st.decodeL with
    | none => simp [h1] at hd
    | some a =>
      cases h2 : ps.mapM st.decodeE with
      | none => simp [h1, h2] at hd
      | some b =>
        simp only [h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hd
        cases hd
        have e1 : (lv.map ρ).mapM st'.decodeL = some a :=
          mapM_ren (fun x hx y hy => (H x (by simp [RecRuleFireH.hs, hx])).l y hy) h1
        have e2 : (ps.map ρ).mapM st'.decodeE = some b :=
          mapM_ren (fun x hx y hy => (H x (by simp [RecRuleFireH.hs, hx])).e y hy) h2
        simp [RecRuleFireH.mapH, Store.decFire, Store.decLs, Store.decEs, e1, e2]
  | levels lv =>
    simp only [Store.decFire, Store.decLs] at hd
    cases h1 : lv.mapM st.decodeL with
    | none => simp [h1] at hd
    | some a =>
      simp only [h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hd
      cases hd
      have e1 : (lv.map ρ).mapM st'.decodeL = some a :=
        mapM_ren (fun x hx y hy => (H x (by simp [RecRuleFireH.hs, hx])).l y hy) h1
      simp [RecRuleFireH.mapH, Store.decFire, Store.decLs, e1]

theorem decRule_ren {st st' : Store} {ρ : Handle → Handle} {r : RecRuleH} {v : RecRule}
    (H : ∀ h ∈ r.hs, RenAt st st' ρ h) (hd : st.decRule r = some v) :
    st'.decRule (r.mapH ρ) = some v := by
  unfold Store.decRule at hd ⊢
  cases h1 : st.decodeN r.ctor with
  | none => simp [h1] at hd
  | some a =>
    cases h2 : st.decFire r.fire with
    | none => simp [h1, h2] at hd
    | some b =>
      cases h3 : st.decodeE r.rhs with
      | none => simp [h1, h2, h3] at hd
      | some c =>
        simp only [h1, h2, h3, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hd
        cases hd
        have e1 := (H r.ctor (by simp [RecRuleH.hs])).n a h1
        have e2 := decFire_ren (fun x hx => H x (by simp [RecRuleH.hs, hx])) h2
        have e3 := (H r.rhs (by simp [RecRuleH.hs])).e c h3
        simp [RecRuleH.mapH, e1, e2, e3]

theorem decCaps_ren {st st' : Store} {ρ : Handle → Handle} {c : IndCapsH} {v : IndCaps}
    (H : ∀ h ∈ c.hs, RenAt st st' ρ h) (hd : st.decCaps c = some v) :
    st'.decCaps (c.mapH ρ) = some v := by
  unfold Store.decCaps at hd ⊢
  unfold Store.decNs at hd ⊢
  cases h1 : c.all.mapM st.decodeN with
  | none => simp [h1] at hd
  | some a =>
    cases h2 : c.ctors.mapM st.decodeN with
    | none => simp [h1, h2] at hd
    | some b =>
      simp only [h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hd
      cases hd
      have e1 : (c.all.map ρ).mapM st'.decodeN = some a :=
        mapM_ren (fun x hx y hy => (H x (by simp [IndCapsH.hs, hx])).n y hy) h1
      have e2 : (c.ctors.map ρ).mapM st'.decodeN = some b :=
        mapM_ren (fun x hx y hy => (H x (by simp [IndCapsH.hs, hx])).n y hy) h2
      simp [IndCapsH.mapH, e1, e2]

theorem decCI_ren {st st' : Store} {ρ : Handle → Handle} {c : CInfoH} {v : ConstantInfo}
    (H : ∀ h ∈ c.hs, RenAt st st' ρ h) (hd : st.decCI c = some v) : st'.decCI (c.mapH ρ) = some v := by
  cases c with
  | axiomInfo cv =>
    simp only [Store.decCI] at hd
    cases h1 : st.decCV cv with
    | none => simp [h1] at hd
    | some a =>
      simp only [h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hd
      cases hd
      have e1 := decCV_ren (fun x hx => H x (by simpa [CInfoH.hs] using hx)) h1
      simp [CInfoH.mapH, Store.decCI, e1]
  | defnInfo cv x hint =>
    simp only [Store.decCI] at hd
    cases h1 : st.decCV cv with
    | none => simp [h1] at hd
    | some a =>
      cases h2 : st.decodeE x with
      | none => simp [h1, h2] at hd
      | some b =>
        simp only [h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hd
        cases hd
        have e1 := decCV_ren (fun y hy => H y (by simp [CInfoH.hs, hy])) h1
        have e2 := (H x (by simp [CInfoH.hs])).e b h2
        simp [CInfoH.mapH, Store.decCI, e1, e2]
  | thmInfo cv =>
    simp only [Store.decCI] at hd
    cases h1 : st.decCV cv with
    | none => simp [h1] at hd
    | some a =>
      simp only [h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hd
      cases hd
      have e1 := decCV_ren (fun x hx => H x (by simpa [CInfoH.hs] using hx)) h1
      simp [CInfoH.mapH, Store.decCI, e1]
  | indInfo cv caps =>
    simp only [Store.decCI] at hd
    cases h1 : st.decCV cv with
    | none => simp [h1] at hd
    | some a =>
      cases h2 : st.decCaps caps with
      | none => simp [h1, h2] at hd
      | some b =>
        simp only [h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hd
        cases hd
        have e1 := decCV_ren (fun y hy => H y (by simp [CInfoH.hs, hy])) h1
        have e2 := decCaps_ren (fun y hy => H y (by simp [CInfoH.hs, hy])) h2
        simp [CInfoH.mapH, Store.decCI, e1, e2]
  | ctorInfo cv nP nF T =>
    simp only [Store.decCI] at hd
    cases h1 : st.decCV cv with
    | none => simp [h1] at hd
    | some a =>
      cases h2 : st.decodeN T with
      | none => simp [h1, h2] at hd
      | some b =>
        simp only [h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hd
        cases hd
        have e1 := decCV_ren (fun y hy => H y (by simp [CInfoH.hs, hy])) h1
        have e2 := (H T (by simp [CInfoH.hs])).n b h2
        simp [CInfoH.mapH, Store.decCI, e1, e2]
  | recInfo cv mI rP isK rs =>
    simp only [Store.decCI] at hd
    cases h1 : st.decCV cv with
    | none => simp [h1] at hd
    | some a =>
      cases h2 : rs.mapM st.decRule with
      | none => simp [h1, h2] at hd
      | some b =>
        simp only [h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hd
        cases hd
        have e1 := decCV_ren (fun y hy => H y (by simp [CInfoH.hs, hy])) h1
        have e2 : (rs.map (RecRuleH.mapH ρ)).mapM st'.decRule = some b :=
          mapM_ren (fun r hr y hy => decRule_ren (fun z hz => H z (by
            simp only [CInfoH.hs, List.mem_append, List.mem_flatMap]
            exact Or.inr ⟨r, hr, hz⟩)) hy) h2
        simp [CInfoH.mapH, Store.decCI, e1, e2]

theorem decPT_ren {st st' : Store} {ρ : Handle → Handle} {t : ProjTableH} {v : ProjTable}
    (H : ∀ h ∈ t.hs, RenAt st st' ρ h) (hd : st.decPT t = some v) : st'.decPT (t.mapH ρ) = some v := by
  unfold Store.decPT at hd ⊢
  unfold Store.decNs at hd ⊢
  cases h1 : st.decodeN t.structName with
  | none => simp [h1] at hd
  | some a =>
    cases h2 : t.levelParams.mapM st.decodeN with
    | none => simp [h1, h2] at hd
    | some b =>
      cases h3 : st.decodeN t.ctor with
      | none => simp [h1, h2, h3] at hd
      | some c =>
        cases h4 : t.bodies.toList.mapM st.decodeE with
        | none => simp [h1, h2, h3, h4] at hd
        | some d =>
          simp only [h1, h2, h3, h4, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hd
          cases hd
          have e1 := (H t.structName (by simp [ProjTableH.hs])).n a h1
          have e2 : (t.levelParams.map ρ).mapM st'.decodeN = some b :=
            mapM_ren (fun x hx y hy => (H x (by simp [ProjTableH.hs, hx])).n y hy) h2
          have e3 := (H t.ctor (by simp [ProjTableH.hs])).n c h3
          have e4 : (t.bodies.toList.map ρ).mapM st'.decodeE = some d :=
            mapM_ren (fun x hx y hy => (H x (by simp [ProjTableH.hs, hx])).e y hy) h4
          simp [ProjTableH.mapH, Array.toList_map, e1, e2, e3, e4]

/-! ## The environment table after the flush -/

theorem findH_mapH {st st' : Store} {E : EnvT} {ρ : Handle → Handle} {n : Handle}
    (hd : st'.declOf n = st.declOf n) : (E.mapH ρ).findH st' n = (E.findH st n).map (CInfoH.mapH ρ) := by
  unfold EnvT.findH
  rw [hd]
  cases st.declOf n with
  | zero => rfl
  | succ i => simp [EnvT.mapH, Array.getElem?_map]

/-- A record the lookup finds is a record of the table. -/
theorem findH_mem {st : Store} {E : EnvT} {n : Handle} {c : CInfoH} (h : E.findH st n = some c) :
    c ∈ E.consts.toList := by
  unfold EnvT.findH at h
  split at h
  · exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? h)
  · cases h

theorem EnvT.decode_ren {st st' : Store} {E : EnvT} {ρ : Handle → Handle} {env : Env}
    (hρ : ∀ c ∈ E.consts.toList, ∀ x ∈ c.hs, RenAt st st' ρ x)
    (hρt : ∀ t ∈ E.tables.toList, ∀ x ∈ t.hs, RenAt st st' ρ x)
    (hd : E.decode st = some env) : (E.mapH ρ).decode st' = some env := by
  unfold EnvT.decode at hd ⊢
  cases h1 : E.consts.toList.mapM st.decCI with
  | none => simp [h1] at hd
  | some cs =>
    cases h2 : E.tables.toList.mapM st.decPT with
    | none => simp [h1, h2] at hd
    | some ts =>
      simp only [h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hd
      cases hd
      have e1 : (E.consts.toList.map (CInfoH.mapH ρ)).mapM st'.decCI = some cs :=
        mapM_ren (fun c hc y hy => decCI_ren (hρ c hc) hy) h1
      have e2 : (E.tables.toList.map (ProjTableH.mapH ρ)).mapM st'.decPT = some ts :=
        mapM_ren (fun t ht y hy => decPT_ren (hρt t ht) hy) h2
      simp [EnvT.mapH, Array.toList_map, e1, e2]

theorem EnvOK.ren {st st' : Store} {E : EnvT} {env : Env} {K : Handle → Bool} {ρ : Handle → Handle}
    (h : EnvOK st E env) (hk : DecKept st st' K)
    (hdecl : ∀ n, st'.declOf n = if K n = true then st.declOf n else 0)
    (hnames : ∀ n N, st'.decodeN n = some N → K n = true ∧ st.decodeN n = some N)
    (hnat : st'.natRes = st.natRes) (hstr : st'.strRes = st.strRes)
    (hρ : ∀ c ∈ E.consts.toList, ∀ x ∈ c.hs, RenAt st st' ρ x)
    (hρt : ∀ t ∈ E.tables.toList, ∀ x ∈ t.hs, RenAt st st' ρ x) : EnvOK st' (E.mapH ρ) env := by
  have hall : ∀ c ∈ E.consts.toList, ∃ v, st.decCI c = some v := by
    have hd := h.decode
    unfold EnvT.decode at hd
    cases h1 : E.consts.toList.mapM st.decCI with
    | none => simp [h1] at hd
    | some cs => exact mapM_some_mem h1
  refine ⟨EnvT.decode_ren hρ hρt h.decode, fun n N hN => ?_, fun n hn => ?_, ?_, ?_⟩
  · obtain ⟨hK, hN0⟩ := hnames n N hN
    have hd : st'.declOf n = st.declOf n := by rw [hdecl]; simp [hK]
    rw [findH_mapH hd]
    have hf := h.find n N hN0
    cases hc : E.findH st n with
    | none => simpa [hc] using hf
    | some c =>
      rw [hc] at hf
      obtain ⟨v, hv⟩ := hall c (findH_mem hc)
      simp only [Option.map_some, Option.bind_some] at hf ⊢
      rw [decCI_ren (hρ c (findH_mem hc)) hv, ← hf, hv]
  · have hK : K n = true := by
      cases hKn : K n with
      | true => rfl
      | false =>
        rw [hdecl] at hn
        simp [hKn] at hn
    have hd : st'.declOf n = st.declOf n := by rw [hdecl]; simp [hK]
    obtain ⟨N, c, h1, h2, h3⟩ := h.word n (by rwa [← hd])
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h3
    refine ⟨N, c.mapH ρ, hk.n n N hK h1, by rw [findH_mapH hd, h2]; rfl, ?_⟩
    rw [decCI_ren (hρ c (findH_mem h2)) hv]
    rfl
  · intro hb; rw [hnat] at hb; exact h.natRes hb
  · rw [hstr]; exact h.strRes

/-- **The boundary view after the flush** (no overlay), with the well-known handles in `K`. -/
theorem EnvOKV.ren {st st' : Store} {E : EnvT} {wk : Wk} {env : Env} {K : Handle → Bool}
    {ρ : Handle → Handle} (hE : EnvOK st' (E.mapH ρ) env) (hw : WkOK st wk) (hk : DecKept st st' K)
    (hwk : ∀ k : WkN, K (wk.get k) = true) : EnvOKV st' ⟨E.mapH ρ, [], wk⟩ env := by
  refine ⟨?_, fun n N hN => ?_, fun k => hk.n _ _ (hwk k) (hw k)⟩
  · have hd := hE.decode
    simp only [EnvV.decode, List.mapM_nil]
    rw [hd]
    rfl
  · simp only [EnvV.findV, List.find?_nil]
    exact hE.find n N hN

theorem KOK.flush {P : Env} {fe : EnvV} {s : RState} {K : Handle → Bool} {ρ : Handle → Handle}
    {st' : Store} (h : KOK P P fe s)
    (hk : DecKept s.store st' K) (hwf : st'.WF)
    (hdecl : ∀ n, st'.declOf n = if K n = true then s.store.declOf n else 0)
    (hnames : ∀ n N, st'.decodeN n = some N → K n = true ∧ s.store.decodeN n = some N)
    (hnat : st'.natRes = s.store.natRes) (hstr : st'.strRes = s.store.strRes)
    (hρ : ∀ c ∈ fe.base.consts.toList, ∀ x ∈ c.hs, RenAt s.store st' ρ x)
    (hρt : ∀ t ∈ fe.base.tables.toList, ∀ x ∈ t.hs, RenAt s.store st' ρ x)
    (hwk : ∀ k : WkN, K (fe.wk.get k) = true)
    (hbits : ∀ g, st'.resBit g = true → s.store.resBit g = true ∧ K g = true) (hctx : st'.ctx = []) :
    KOK P P ⟨fe.base.mapH ρ, [], fe.wk⟩ (s.flushT K st') := by
  have hb : EnvOK st' (fe.base.mapH ρ) P := EnvOK.ren h.base hk hdecl hnames hnat hstr hρ hρt
  exact KOK.flushT_bits h hk hwf hb (EnvOKV.ren hb h.view.wk hk hwk) hbits hctx

end ConLecheX86.Link.Kept
