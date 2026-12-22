import ConLecheX86.Prove.F9.PinsC.InternHit

namespace ConLecheX86.Prove.F9.PinsC

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.NatPins ConLecheX86.Link
  ConLecheX86.Link.NatPins

/-! ## The memo-free walk -/

/-- **`Expr.substConstAll` on handles without a memo**: `substConstAllGo`'s clauses, child by child, in its order,
with its makers. -/
def substAllF (n r : Handle) (st : Store) (e : Handle) : Option (Handle × Store) :=
  match st.viewE? e with
  | some (.const c us) => some (if c == n && isNilLs st us then r else e, st)
  | some (.app f a) =>
    if _hf : f < e then
      if _ha : a < e then
        match substAllF n r st f with
        | some (f', st₁) =>
          match substAllF n r st₁ a with
          | some (a', st₂) => if f' == f && a' == a then some (e, st₂) else st₂.mkApp f' a'
          | none => none
        | none => none
      else none
    else none
  | some (.lam ty b) =>
    if _hf : ty < e then
      if _ha : b < e then
        match substAllF n r st ty with
        | some (ty', st₁) =>
          match substAllF n r st₁ b with
          | some (b', st₂) => if ty' == ty && b' == b then some (e, st₂) else st₂.mkLam ty' b'
          | none => none
        | none => none
      else none
    else none
  | some (.forallE ty b) =>
    if _hf : ty < e then
      if _ha : b < e then
        match substAllF n r st ty with
        | some (ty', st₁) =>
          match substAllF n r st₁ b with
          | some (b', st₂) => if ty' == ty && b' == b then some (e, st₂) else st₂.mkForallE ty' b'
          | none => none
        | none => none
      else none
    else none
  | some (.letE ty v b) =>
    if _hf : ty < e then
      if _hv : v < e then
        if _ha : b < e then
          match substAllF n r st ty with
          | some (ty', st₁) =>
            match substAllF n r st₁ v with
            | some (v', st₂) =>
              match substAllF n r st₂ b with
              | some (b', st₃) =>
                if ty' == ty && v' == v && b' == b then some (e, st₃) else st₃.mkLetE ty' v' b'
              | none => none
            | none => none
          | none => none
        else none
      else none
    else none
  | some (.proj sn i x) =>
    if _hx : x < e then
      match substAllF n r st x with
      | some (x', st₁) => if x' == x then some (e, st₁) else st₁.mkProj sn i x'
      | none => none
    else none
  | _ => some (e, st)
termination_by e

/-- The memo-free walk over a list (each element's walk on the store the previous one left). -/
def substAllFList (n r : Handle) : List Handle → Store → Option (List Handle × Store)
  | [], st => some ([], st)
  | e :: es, st =>
    match substAllF n r st e with
    | some (e', st₁) =>
      match substAllFList n r es st₁ with
      | some (es', st₂) => some (e' :: es', st₂)
      | none => none
    | none => none

/-- The projection that forgets the memo. -/
abbrev dropM (p : Handle × Store × HMemo) : Handle × Store := (p.1, p.2.1)

/-- The projection that forgets the memo (lists). -/
abbrev dropML (p : List Handle × Store × HMemo) : List Handle × Store := (p.1, p.2.1)

/-! ## A walk whose image is in the store is a pure find -/

section Find

variable {n r : Handle} {N : Name} {R : Expr} {st : Store}

theorem subst_self_of {E : Expr} {e : Handle} (he : st.decodeE e = some E)
    (hs : st.decodeE e = some (Expr.substConstAll N R E)) : Expr.substConstAll N R E = E := by
  rw [he] at hs; exact (Option.some.inj hs).symm

/-- **The pure find**: under `WF`, if some handle `v` decodes to `Expr.substConstAll N R E` (`E` the decode of
`e`), the memo-free walk of `e` returns `v` and leaves the store as it is. -/
theorem substAllF_find (hwf : st.WF) (hn : st.decodeN n = some N) (hr : st.decodeE r = some R) :
    ∀ (e : Handle) {E : Expr} {v : Handle}, st.decodeE e = some E →
      st.decodeE v = some (Expr.substConstAll N R E) → substAllF n r st e = some (v, st) := by
  intro e
  induction e using Nat.strongRecOn with
  | _ e ih =>
  intro E v he hvd
  cases E with
  | const N' us' =>
    obtain ⟨c, us, hv, -, -, hc, hus⟩ := decodeE_const_inv he
    rw [substAllF, hv]
    have ht := constTest_iff hwf hn hc hus
    simp only [Expr.substConstAll] at hvd
    by_cases hcnd : N' = N ∧ us' = []
    · rw [ite_eq_left hcnd] at hvd
      simp only [ite_eq_left (ht.mpr hcnd), decodeE_inj hwf hvd hr]
    · rw [ite_eq_right hcnd] at hvd
      simp only [ite_eq_right (fun h => hcnd (ht.mp h)), decodeE_inj hwf hvd he]
  | app F A =>
    obtain ⟨f, a, hv, hf, ha, hdf, hda⟩ := decodeE_app_inv he
    simp only [Expr.substConstAll] at hvd
    obtain ⟨f', a', hv', -, -, hdf', hda'⟩ := decodeE_app_inv hvd
    rw [substAllF, hv]
    simp only [dite_eq_left hf, dite_eq_left ha, ih f hf hdf hdf', ih a ha hda hda']
    by_cases hc : (f' == f && a' == a) = true
    · rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      rw [subst_self_of hdf hdf', subst_self_of hda hda'] at hvd
      rw [decodeE_inj hwf hvd he]
    · rw [ite_eq_right hc]
      exact intern_hitN hwf (node?_of_viewE hv')
  | lam T B =>
    obtain ⟨f, a, hv, hf, ha, hdf, hda⟩ := decodeE_lam_inv he
    simp only [Expr.substConstAll] at hvd
    obtain ⟨f', a', hv', -, -, hdf', hda'⟩ := decodeE_lam_inv hvd
    rw [substAllF, hv]
    simp only [dite_eq_left hf, dite_eq_left ha, ih f hf hdf hdf', ih a ha hda hda']
    by_cases hc : (f' == f && a' == a) = true
    · rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      rw [subst_self_of hdf hdf', subst_self_of hda hda'] at hvd
      rw [decodeE_inj hwf hvd he]
    · rw [ite_eq_right hc]
      exact intern_hitN hwf (node?_of_viewE hv')
  | forallE T B =>
    obtain ⟨f, a, hv, hf, ha, hdf, hda⟩ := decodeE_forallE_inv he
    simp only [Expr.substConstAll] at hvd
    obtain ⟨f', a', hv', -, -, hdf', hda'⟩ := decodeE_forallE_inv hvd
    rw [substAllF, hv]
    simp only [dite_eq_left hf, dite_eq_left ha, ih f hf hdf hdf', ih a ha hda hda']
    by_cases hc : (f' == f && a' == a) = true
    · rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      rw [subst_self_of hdf hdf', subst_self_of hda hda'] at hvd
      rw [decodeE_inj hwf hvd he]
    · rw [ite_eq_right hc]
      exact intern_hitN hwf (node?_of_viewE hv')
  | letE T V B =>
    obtain ⟨t, w, b, hv, ht, hw, hb, hdt, hdw, hdb⟩ := decodeE_letE_inv he
    simp only [Expr.substConstAll] at hvd
    obtain ⟨t', w', b', hv', -, -, -, hdt', hdw', hdb'⟩ := decodeE_letE_inv hvd
    rw [substAllF, hv]
    simp only [dite_eq_left ht, dite_eq_left hw, dite_eq_left hb, ih t ht hdt hdt', ih w hw hdw hdw', ih b hb hdb hdb']
    by_cases hc : (t' == t && w' == w && b' == b) = true
    · rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
      rw [subst_self_of hdt hdt', subst_self_of hdw hdw', subst_self_of hdb hdb'] at hvd
      rw [decodeE_inj hwf hvd he]
    · rw [ite_eq_right hc]
      exact intern_hitN hwf (node?_of_viewE hv')
  | proj S i X =>
    obtain ⟨sh, xh, hv, -, hx, hds, hdx⟩ := decodeE_proj_inv he
    simp only [Expr.substConstAll] at hvd
    obtain ⟨sh', xh', hv', -, -, hds', hdx'⟩ := decodeE_proj_inv hvd
    have hss : sh' = sh := decodeN_inj hwf hds' hds
    subst hss
    rw [substAllF, hv]
    simp only [dite_eq_left hx, ih xh hx hdx hdx']
    by_cases hc : (xh' == xh) = true
    · rw [ite_eq_left hc]
      simp only [beq_iff_eq] at hc
      subst hc
      rw [subst_self_of hdx hdx'] at hvd
      rw [decodeE_inj hwf hvd he]
    · rw [ite_eq_right hc]
      exact intern_hitN hwf (node?_of_viewE hv')
  | bvar i =>
    rw [substAllF, decodeE_bvar_inv he]
    simp only [Expr.substConstAll] at hvd
    simp only [decodeE_inj hwf hvd he]
  | fvar idx T =>
    obtain ⟨ty, hv, -⟩ := decodeE_fvar_inv he
    rw [substAllF, hv]
    simp only [Expr.substConstAll] at hvd
    simp only [decodeE_inj hwf hvd he]
  | sort u =>
    obtain ⟨uh, hv, -⟩ := decodeE_sort_inv he
    rw [substAllF, hv]
    simp only [Expr.substConstAll] at hvd
    simp only [decodeE_inj hwf hvd he]
  | lit l =>
    cases l with
    | natVal k =>
      rw [substAllF, decodeE_natLit_inv he]
      simp only [Expr.substConstAll] at hvd
      simp only [decodeE_inj hwf hvd he]
    | strVal x =>
      obtain ⟨sh, hv, -⟩ := decodeE_strLit_inv he
      rw [substAllF, hv]
      simp only [Expr.substConstAll] at hvd
      simp only [decodeE_inj hwf hvd he]
    | byteArrayVal x =>
      obtain ⟨sh, hv, -⟩ := decodeE_byteLit_inv he
      rw [substAllF, hv]
      simp only [Expr.substConstAll] at hvd
      simp only [decodeE_inj hwf hvd he]

end Find

/-! ## Any sound memo gives the memo-free walk -/

section Policy

variable {n r : Handle} {N : Name} {R : Expr}

/-- The inductive form of `substConstAllGo_map_eq` (a decoding `e`). -/
theorem substConstAllGo_map_eq_dec :
    ∀ (e : Handle) {st : Store} {m : HMemo} {E : Expr}, st.WF → st.decodeN n = some N →
      st.decodeE r = some R → HMemoOK N R st m → st.decodeE e = some E →
      (substConstAllGo n r st m e).map dropM = substAllF n r st e := by
  intro e
  induction e using Nat.strongRecOn with
  | _ e ih =>
  intro st m E hwf hn hr hm he
  cases E with
  | const N' us' =>
    obtain ⟨c, us, hv, -⟩ := decodeE_const_inv he
    rw [substConstAllGo, substAllF, hv]
    rfl
  | app F A =>
    obtain ⟨f, a, hv, hf, ha, hdf, hda⟩ := decodeE_app_inv he
    cases hh : m[e]? with
    | some e₀ =>
      rw [substAllF_find hwf hn hr e he (hm.hit he hh), substConstAllGo, hv]
      simp only [hh, Option.map_some]
    | none =>
      rw [substConstAllGo, substAllF, hv]
      simp only [hh, dite_eq_left hf, dite_eq_left ha]
      rw [← ih f hf hwf hn hr hm hdf]
      cases hGf : substConstAllGo n r st m f with
      | none => rfl
      | some p =>
        obtain ⟨f', st₁, m₁⟩ := p
        obtain ⟨g₁, hm₁, -⟩ := substConstAllGo_spec f hwf hn hr hm hdf hGf
        obtain ⟨w₁, x₁⟩ := g₁.wf_ext hwf
        simp only [Option.map_some]
        rw [← ih a ha w₁ (decodeN_ext x₁ hn) (decodeE_ext x₁ hr) hm₁ (decodeE_ext x₁ hda)]
        cases substConstAllGo n r st₁ m₁ a with
        | none => rfl
        | some q =>
          obtain ⟨a', st₂, m₂⟩ := q
          simp only [Option.map_some]
          split
          · rfl
          · cases st₂.mkApp f' a' <;> rfl
  | lam T B =>
    obtain ⟨f, a, hv, hf, ha, hdf, hda⟩ := decodeE_lam_inv he
    cases hh : m[e]? with
    | some e₀ =>
      rw [substAllF_find hwf hn hr e he (hm.hit he hh), substConstAllGo, hv]
      simp only [hh, Option.map_some]
    | none =>
      rw [substConstAllGo, substAllF, hv]
      simp only [hh, dite_eq_left hf, dite_eq_left ha]
      rw [← ih f hf hwf hn hr hm hdf]
      cases hGf : substConstAllGo n r st m f with
      | none => rfl
      | some p =>
        obtain ⟨f', st₁, m₁⟩ := p
        obtain ⟨g₁, hm₁, -⟩ := substConstAllGo_spec f hwf hn hr hm hdf hGf
        obtain ⟨w₁, x₁⟩ := g₁.wf_ext hwf
        simp only [Option.map_some]
        rw [← ih a ha w₁ (decodeN_ext x₁ hn) (decodeE_ext x₁ hr) hm₁ (decodeE_ext x₁ hda)]
        cases substConstAllGo n r st₁ m₁ a with
        | none => rfl
        | some q =>
          obtain ⟨a', st₂, m₂⟩ := q
          simp only [Option.map_some]
          split
          · rfl
          · cases st₂.mkLam f' a' <;> rfl
  | forallE T B =>
    obtain ⟨f, a, hv, hf, ha, hdf, hda⟩ := decodeE_forallE_inv he
    cases hh : m[e]? with
    | some e₀ =>
      rw [substAllF_find hwf hn hr e he (hm.hit he hh), substConstAllGo, hv]
      simp only [hh, Option.map_some]
    | none =>
      rw [substConstAllGo, substAllF, hv]
      simp only [hh, dite_eq_left hf, dite_eq_left ha]
      rw [← ih f hf hwf hn hr hm hdf]
      cases hGf : substConstAllGo n r st m f with
      | none => rfl
      | some p =>
        obtain ⟨f', st₁, m₁⟩ := p
        obtain ⟨g₁, hm₁, -⟩ := substConstAllGo_spec f hwf hn hr hm hdf hGf
        obtain ⟨w₁, x₁⟩ := g₁.wf_ext hwf
        simp only [Option.map_some]
        rw [← ih a ha w₁ (decodeN_ext x₁ hn) (decodeE_ext x₁ hr) hm₁ (decodeE_ext x₁ hda)]
        cases substConstAllGo n r st₁ m₁ a with
        | none => rfl
        | some q =>
          obtain ⟨a', st₂, m₂⟩ := q
          simp only [Option.map_some]
          split
          · rfl
          · cases st₂.mkForallE f' a' <;> rfl
  | letE T V B =>
    obtain ⟨t, w, b, hv, ht, hw, hb, hdt, hdw, hdb⟩ := decodeE_letE_inv he
    cases hh : m[e]? with
    | some e₀ =>
      rw [substAllF_find hwf hn hr e he (hm.hit he hh), substConstAllGo, hv]
      simp only [hh, Option.map_some]
    | none =>
      rw [substConstAllGo, substAllF, hv]
      simp only [hh, dite_eq_left ht, dite_eq_left hw, dite_eq_left hb]
      rw [← ih t ht hwf hn hr hm hdt]
      cases hGt : substConstAllGo n r st m t with
      | none => rfl
      | some p =>
        obtain ⟨t', st₁, m₁⟩ := p
        obtain ⟨g₁, hm₁, -⟩ := substConstAllGo_spec t hwf hn hr hm hdt hGt
        obtain ⟨w₁, x₁⟩ := g₁.wf_ext hwf
        simp only [Option.map_some]
        rw [← ih w hw w₁ (decodeN_ext x₁ hn) (decodeE_ext x₁ hr) hm₁ (decodeE_ext x₁ hdw)]
        cases hGw : substConstAllGo n r st₁ m₁ w with
        | none => rfl
        | some q =>
          obtain ⟨w', st₂, m₂⟩ := q
          obtain ⟨g₂, hm₂, -⟩ := substConstAllGo_spec w w₁ (decodeN_ext x₁ hn) (decodeE_ext x₁ hr) hm₁
            (decodeE_ext x₁ hdw) hGw
          obtain ⟨w₂, x₂⟩ := g₂.wf_ext w₁
          simp only [Option.map_some]
          rw [← ih b hb w₂ (decodeN_ext (Ext.trans x₁ x₂) hn) (decodeE_ext (Ext.trans x₁ x₂) hr) hm₂
            (decodeE_ext (Ext.trans x₁ x₂) hdb)]
          cases substConstAllGo n r st₂ m₂ b with
          | none => rfl
          | some q' =>
            obtain ⟨b', st₃, m₃⟩ := q'
            simp only [Option.map_some]
            split
            · rfl
            · cases st₃.mkLetE t' w' b' <;> rfl
  | proj S i X =>
    obtain ⟨sh, xh, hv, -, hx, -, hdx⟩ := decodeE_proj_inv he
    cases hh : m[e]? with
    | some e₀ =>
      rw [substAllF_find hwf hn hr e he (hm.hit he hh), substConstAllGo, hv]
      simp only [hh, Option.map_some]
    | none =>
      rw [substConstAllGo, substAllF, hv]
      simp only [hh, dite_eq_left hx]
      rw [← ih xh hx hwf hn hr hm hdx]
      cases substConstAllGo n r st m xh with
      | none => rfl
      | some p =>
        obtain ⟨x', st₁, m₁⟩ := p
        simp only [Option.map_some]
        split
        · rfl
        · cases st₁.mkProj sh i x' <;> rfl
  | bvar i =>
    rw [substConstAllGo, substAllF, decodeE_bvar_inv he]
    rfl
  | fvar idx T =>
    obtain ⟨ty, hv, -⟩ := decodeE_fvar_inv he
    rw [substConstAllGo, substAllF, hv]
    rfl
  | sort u =>
    obtain ⟨uh, hv, -⟩ := decodeE_sort_inv he
    rw [substConstAllGo, substAllF, hv]
    rfl
  | lit l =>
    cases l with
    | natVal k =>
      rw [substConstAllGo, substAllF, decodeE_natLit_inv he]
      rfl
    | strVal x =>
      obtain ⟨sh, hv, -⟩ := decodeE_strLit_inv he
      rw [substConstAllGo, substAllF, hv]
      rfl
    | byteArrayVal x =>
      obtain ⟨sh, hv, -⟩ := decodeE_byteLit_inv he
      rw [substConstAllGo, substAllF, hv]
      rfl

variable {st : Store}

/-- **THE MEMO POLICY**: under `WF`, with a sound memo (`HMemoOK`), `substConstAllGo` gives the handle and the
store of the memo-free walk `substAllF`, at every handle `e`. -/
theorem substConstAllGo_map_eq {m : HMemo} (hwf : st.WF) (hn : st.decodeN n = some N)
    (hr : st.decodeE r = some R) (hm : HMemoOK N R st m) (e : Handle) :
    (substConstAllGo n r st m e).map dropM = substAllF n r st e := by
  cases hve : st.viewE? e with
  | none => rw [substConstAllGo, substAllF, hve]; rfl
  | some w =>
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (decodeE_isSome_of_view hwf hve)
    exact substConstAllGo_map_eq_dec e hwf hn hr hm hE

theorem substConstAllGo_sound {m m' : HMemo} {st' : Store} {e e' : Handle} (hwf : st.WF)
    (hn : st.decodeN n = some N) (hr : st.decodeE r = some R) (hm : HMemoOK N R st m)
    (hG : substConstAllGo n r st m e = some (e', st', m')) :
    substAllF n r st e = some (e', st') ∧ HMemoOK N R st' m' ∧ Grows st st' := by
  have h := substConstAllGo_map_eq hwf hn hr hm e
  rw [hG] at h
  refine ⟨h.symm, ?_⟩
  cases hve : st.viewE? e with
  | none =>
    rw [substConstAllGo, hve] at hG
    simp only [Option.some.injEq, Prod.mk.injEq] at hG
    obtain ⟨rfl, rfl, rfl⟩ := hG
    exact ⟨hm, .refl _⟩
  | some w =>
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (decodeE_isSome_of_view hwf hve)
    obtain ⟨g, hm', -⟩ := substConstAllGo_spec e hwf hn hr hm hE hG
    exact ⟨hm', g⟩

/-- **Two sound memos give the same handle and the same store.** -/
theorem substConstAllGo_memo_indep {m₁ m₂ : HMemo} (hwf : st.WF) (hn : st.decodeN n = some N)
    (hr : st.decodeE r = some R) (h₁ : HMemoOK N R st m₁) (h₂ : HMemoOK N R st m₂) (e : Handle) :
    (substConstAllGo n r st m₁ e).map dropM = (substConstAllGo n r st m₂ e).map dropM := by
  rw [substConstAllGo_map_eq hwf hn hr h₁, substConstAllGo_map_eq hwf hn hr h₂]

/-- The memo-free walk only grows the store. -/
theorem substAllF_grows {st' : Store} {e e' : Handle} (hwf : st.WF) (hn : st.decodeN n = some N)
    (hr : st.decodeE r = some R) (hF : substAllF n r st e = some (e', st')) : Grows st st' := by
  rw [← substConstAllGo_map_eq hwf hn hr (HMemoOK.empty N R st) e] at hF
  cases hG : substConstAllGo n r st {} e with
  | none => rw [hG] at hF; cases hF
  | some p =>
    obtain ⟨a, b, c⟩ := p
    rw [hG] at hF
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hF
    obtain ⟨rfl, rfl⟩ := hF
    exact (substConstAllGo_sound hwf hn hr (HMemoOK.empty N R st) hG).2.2

/-- **The memo-free walk is `Expr.substConstAll`** (on a decoding `e`). -/
theorem substAllF_spec {st' : Store} {e e' : Handle} {E : Expr} (hwf : st.WF) (hn : st.decodeN n = some N)
    (hr : st.decodeE r = some R) (he : st.decodeE e = some E) (hF : substAllF n r st e = some (e', st')) :
    Grows st st' ∧ st'.decodeE e' = some (Expr.substConstAll N R E) := by
  rw [← substConstAllGo_map_eq hwf hn hr (HMemoOK.empty N R st) e] at hF
  cases hG : substConstAllGo n r st {} e with
  | none => rw [hG] at hF; cases hF
  | some p =>
    obtain ⟨a, b, c⟩ := p
    rw [hG] at hF
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hF
    obtain ⟨rfl, rfl⟩ := hF
    obtain ⟨g, -, d⟩ := substConstAllGo_spec e hwf hn hr (HMemoOK.empty N R st) he hG
    exact ⟨g, d⟩

/-- **A sound memo's hit is the memo-free walk's answer** (the store unchanged). -/
theorem substAllF_hit {m : HMemo} {e v : Handle} (hwf : st.WF) (hn : st.decodeN n = some N)
    (hr : st.decodeE r = some R) (hm : HMemoOK N R st m) (hk : m[e]? = some v) :
    substAllF n r st e = some (v, st) := by
  obtain ⟨K, h₁, h₂⟩ := hm e v hk
  exact substAllF_find hwf hn hr e h₁ h₂

/-- A memo that LOST entries (every entry of `m₂` is one of `m₁`) is sound if `m₁` is. -/
theorem HMemoOK.of_sub {m₁ m₂ : HMemo} (hsub : ∀ (k v : Handle), m₂[k]? = some v → m₁[k]? = some v)
    (hm : HMemoOK N R st m₁) : HMemoOK N R st m₂ :=
  fun k v hk => hm k v (hsub k v hk)

/-! ### The model's top calls (a fresh memo) -/

theorem substConstAllH_eq_map (e : Handle) (st : Store) :
    substConstAllH n r e st = (substConstAllGo n r st {} e).map dropM := by
  unfold substConstAllH
  cases substConstAllGo n r st {} e with
  | none => rfl
  | some p => obtain ⟨a, b, c⟩ := p; rfl

/-- **`substConstAllH` is the memo-free walk.** -/
theorem substConstAllH_eq_F (hwf : st.WF) (hn : st.decodeN n = some N) (hr : st.decodeE r = some R)
    (e : Handle) : substConstAllH n r e st = substAllF n r st e := by
  rw [substConstAllH_eq_map, substConstAllGo_map_eq hwf hn hr (HMemoOK.empty N R st)]

/-- **The walk with any sound memo is the model's top call `substConstAllH`.** -/
theorem substConstAllGo_eq_H {m : HMemo} (hwf : st.WF) (hn : st.decodeN n = some N)
    (hr : st.decodeE r = some R) (hm : HMemoOK N R st m) (e : Handle) :
    (substConstAllGo n r st m e).map dropM = substConstAllH n r e st := by
  rw [substConstAllGo_map_eq hwf hn hr hm, substConstAllH_eq_F hwf hn hr]

/-- **The list walk with a sound memo is the memo-free list walk.** -/
theorem substConstAllListGo_map_eq : ∀ (es : List Handle) {st : Store} {m : HMemo}, st.WF →
    st.decodeN n = some N → st.decodeE r = some R → HMemoOK N R st m →
    (substConstAllListGo n r es st m).map dropML = substAllFList n r es st
  | [], st, m, _, _, _, _ => rfl
  | e :: es, st, m, hwf, hn, hr, hm => by
    simp only [substConstAllListGo, substAllFList]
    rw [← substConstAllGo_map_eq hwf hn hr hm e]
    cases hG : substConstAllGo n r st m e with
    | none => rfl
    | some p =>
      obtain ⟨e', st₁, m₁⟩ := p
      obtain ⟨-, hm₁, g₁⟩ := substConstAllGo_sound hwf hn hr hm hG
      obtain ⟨w₁, x₁⟩ := g₁.wf_ext hwf
      simp only [Option.map_some]
      rw [← substConstAllListGo_map_eq es w₁ (decodeN_ext x₁ hn) (decodeE_ext x₁ hr) hm₁]
      cases substConstAllListGo n r es st₁ m₁ with
      | none => rfl
      | some q => obtain ⟨a, b, c⟩ := q; rfl

theorem substConstAllListH_eq_map (es : List Handle) (st : Store) :
    substConstAllListH n r es st = (substConstAllListGo n r es st {}).map dropML := by
  unfold substConstAllListH
  cases substConstAllListGo n r es st {} with
  | none => rfl
  | some p => obtain ⟨a, b, c⟩ := p; rfl

/-- **`substConstAllListH` (the model's per-variant call, a fresh memo) is the memo-free list walk.** -/
theorem substConstAllListH_eq_F (hwf : st.WF) (hn : st.decodeN n = some N) (hr : st.decodeE r = some R)
    (es : List Handle) : substConstAllListH n r es st = substAllFList n r es st := by
  rw [substConstAllListH_eq_map, substConstAllListGo_map_eq es hwf hn hr (HMemoOK.empty N R st)]

/-- **The list walk with any sound memo is the model's `substConstAllListH`.** -/
theorem substConstAllListGo_eq_H {m : HMemo} (hwf : st.WF) (hn : st.decodeN n = some N)
    (hr : st.decodeE r = some R) (hm : HMemoOK N R st m) (es : List Handle) :
    (substConstAllListGo n r es st m).map dropML = substConstAllListH n r es st := by
  rw [substConstAllListGo_map_eq es hwf hn hr hm, substConstAllListH_eq_F hwf hn hr]

/-! ### The walk form of soundness -/

/-- **A memo sound in the walk form**: every entry `k ↦ v` is at a decoding `k` whose memo-free walk at `st`
returns `v` and leaves `st` as it is. -/
def SoundM (n r : Handle) (st : Store) (m : HMemo) : Prop :=
  ∀ k v, m[k]? = some v → (st.decodeE k).isSome = true ∧ substAllF n r st k = some (v, st)

/-- Under `WF`, the walk form is M4a's `HMemoOK`. -/
theorem soundM_iff {m : HMemo} (hwf : st.WF) (hn : st.decodeN n = some N) (hr : st.decodeE r = some R) :
    SoundM n r st m ↔ HMemoOK N R st m := by
  constructor
  · intro hs k v hk
    obtain ⟨hdk, hF⟩ := hs k v hk
    obtain ⟨K, hK⟩ := Option.isSome_iff_exists.mp hdk
    exact ⟨K, hK, (substAllF_spec hwf hn hr hK hF).2⟩
  · intro hm k v hk
    obtain ⟨K, h₁, h₂⟩ := hm k v hk
    exact ⟨by rw [h₁]; rfl, substAllF_find hwf hn hr k h₁ h₂⟩

end Policy

def ScaP' (n r : Nat) (st : Store) (key : BitVec 64) (res : BitVec 32) : Prop :=
  ∃ m', ConLecheX86.Model.NatPins.substConstAllGo n r st ∅ key.toNat = some (res.toNat, st, m')

def scaM' (n r : Nat) (st : Store) (e : Nat) : Option (Handle × Store) :=
  (ConLecheX86.Model.NatPins.substConstAllGo n r st ∅ e).map (fun p => (p.1, p.2.1))

section Machine

variable {n r : Handle} {N : Name} {R : Expr} {st : Store}

/-- The empty-memo walk is the memo-free walk. -/
theorem scaM'_eq_F (hwf : st.WF) (hn : st.decodeN n = some N) (hr : st.decodeE r = some R) (e : Handle) :
    scaM' n r st e = substAllF n r st e :=
  substConstAllGo_map_eq hwf hn hr (HMemoOK.empty N R st) e

/-- `ScaP'` is `scaM'` returning the slot's result with the store unchanged. -/
theorem ScaP'_iff {k : BitVec 64} {v : BitVec 32} :
    ScaP' n r st k v ↔ scaM' n r st k.toNat = some (v.toNat, st) := by
  unfold ScaP' scaM'
  constructor
  · rintro ⟨m', h⟩; rw [h]; rfl
  · intro h
    cases hG : substConstAllGo n r st ∅ k.toNat with
    | none => rw [hG] at h; cases h
    | some p =>
      obtain ⟨a, b, c⟩ := p
      rw [hG] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨c, rfl⟩

theorem scaM_const {e c us : Handle} (hv : st.viewE? e = some (.const c us)) :
    scaM' n r st e = some (if c == n && isNilLs st us then r else e, st) := by
  unfold scaM'; rw [substConstAllGo, hv]; rfl

theorem scaM_none {e : Handle} (hv : st.viewE? e = none) : scaM' n r st e = some (e, st) := by
  unfold scaM'; rw [substConstAllGo, hv]; rfl

theorem scaM_bvar {e : Handle} {i : Nat} (hv : st.viewE? e = some (.bvar i)) : scaM' n r st e = some (e, st) := by
  unfold scaM'; rw [substConstAllGo, hv]; rfl

theorem scaM_fvar {e : Handle} {idx : Nat} {ty : Handle} (hv : st.viewE? e = some (.fvar idx ty)) :
    scaM' n r st e = some (e, st) := by
  unfold scaM'; rw [substConstAllGo, hv]; rfl

theorem scaM_sort {e u : Handle} (hv : st.viewE? e = some (.sort u)) : scaM' n r st e = some (e, st) := by
  unfold scaM'; rw [substConstAllGo, hv]; rfl

theorem scaM_natLit {e : Handle} {k : Nat} (hv : st.viewE? e = some (.natLit k)) :
    scaM' n r st e = some (e, st) := by
  unfold scaM'; rw [substConstAllGo, hv]; rfl

theorem scaM_strLit {e x : Handle} (hv : st.viewE? e = some (.strLit x)) : scaM' n r st e = some (e, st) := by
  unfold scaM'; rw [substConstAllGo, hv]; rfl

theorem kid_lt {e : Handle} {w : NodeE} (hwf : st.WF) (hv : st.viewE? e = some w) {c : Handle}
    (hc : c ∈ (Node.e w).kids) : c < e :=
  hwf.kids_lt (node?_of_viewE hv) c hc

theorem scaM_app (hwf : st.WF) (hn : st.decodeN n = some N) (hr : st.decodeE r = some R) {e f a : Handle}
    (hv : st.viewE? e = some (.app f a)) :
    scaM' n r st e = (match scaM' n r st f with
      | some (f', st1) =>
        match scaM' n r st1 a with
        | some (a', st2) => if f' == f && a' == a then some (e, st2) else st2.mkApp f' a'
        | none => none
      | none => none) := by
  have hf : f < e := kid_lt hwf hv (by simp [Node.kids])
  have ha : a < e := kid_lt hwf hv (by simp [Node.kids])
  rw [scaM'_eq_F hwf hn hr e, scaM'_eq_F hwf hn hr f, substAllF, hv]
  simp only [dite_eq_left hf, dite_eq_left ha]
  cases hF : substAllF n r st f with
  | none => rfl
  | some p =>
    obtain ⟨f', st1⟩ := p
    obtain ⟨w1, x1⟩ := (substAllF_grows hwf hn hr hF).wf_ext hwf
    dsimp only
    rw [scaM'_eq_F w1 (decodeN_ext x1 hn) (decodeE_ext x1 hr) a]

theorem scaM_lam (hwf : st.WF) (hn : st.decodeN n = some N) (hr : st.decodeE r = some R) {e t b : Handle}
    (hv : st.viewE? e = some (.lam t b)) :
    scaM' n r st e = (match scaM' n r st t with
      | some (t', st1) =>
        match scaM' n r st1 b with
        | some (b', st2) => if t' == t && b' == b then some (e, st2) else st2.mkLam t' b'
        | none => none
      | none => none) := by
  have ht : t < e := kid_lt hwf hv (by simp [Node.kids])
  have hb : b < e := kid_lt hwf hv (by simp [Node.kids])
  rw [scaM'_eq_F hwf hn hr e, scaM'_eq_F hwf hn hr t, substAllF, hv]
  simp only [dite_eq_left ht, dite_eq_left hb]
  cases hF : substAllF n r st t with
  | none => rfl
  | some p =>
    obtain ⟨t', st1⟩ := p
    obtain ⟨w1, x1⟩ := (substAllF_grows hwf hn hr hF).wf_ext hwf
    dsimp only
    rw [scaM'_eq_F w1 (decodeN_ext x1 hn) (decodeE_ext x1 hr) b]

theorem scaM_forallE (hwf : st.WF) (hn : st.decodeN n = some N) (hr : st.decodeE r = some R)
    {e t b : Handle} (hv : st.viewE? e = some (.forallE t b)) :
    scaM' n r st e = (match scaM' n r st t with
      | some (t', st1) =>
        match scaM' n r st1 b with
        | some (b', st2) => if t' == t && b' == b then some (e, st2) else st2.mkForallE t' b'
        | none => none
      | none => none) := by
  have ht : t < e := kid_lt hwf hv (by simp [Node.kids])
  have hb : b < e := kid_lt hwf hv (by simp [Node.kids])
  rw [scaM'_eq_F hwf hn hr e, scaM'_eq_F hwf hn hr t, substAllF, hv]
  simp only [dite_eq_left ht, dite_eq_left hb]
  cases hF : substAllF n r st t with
  | none => rfl
  | some p =>
    obtain ⟨t', st1⟩ := p
    obtain ⟨w1, x1⟩ := (substAllF_grows hwf hn hr hF).wf_ext hwf
    dsimp only
    rw [scaM'_eq_F w1 (decodeN_ext x1 hn) (decodeE_ext x1 hr) b]

theorem scaM_letE (hwf : st.WF) (hn : st.decodeN n = some N) (hr : st.decodeE r = some R)
    {e t v b : Handle} (hv : st.viewE? e = some (.letE t v b)) :
    scaM' n r st e = (match scaM' n r st t with
      | some (t', st1) =>
        match scaM' n r st1 v with
        | some (v', st2) =>
          match scaM' n r st2 b with
          | some (b', st3) =>
            if t' == t && v' == v && b' == b then some (e, st3) else st3.mkLetE t' v' b'
          | none => none
        | none => none
      | none => none) := by
  have ht : t < e := kid_lt hwf hv (by simp [Node.kids])
  have hvv : v < e := kid_lt hwf hv (by simp [Node.kids])
  have hb : b < e := kid_lt hwf hv (by simp [Node.kids])
  rw [scaM'_eq_F hwf hn hr e, scaM'_eq_F hwf hn hr t, substAllF, hv]
  simp only [dite_eq_left ht, dite_eq_left hvv, dite_eq_left hb]
  cases hF : substAllF n r st t with
  | none => rfl
  | some p =>
    obtain ⟨t', st1⟩ := p
    obtain ⟨w1, x1⟩ := (substAllF_grows hwf hn hr hF).wf_ext hwf
    dsimp only
    rw [scaM'_eq_F w1 (decodeN_ext x1 hn) (decodeE_ext x1 hr) v]
    cases hF2 : substAllF n r st1 v with
    | none => rfl
    | some q =>
      obtain ⟨v', st2⟩ := q
      obtain ⟨w2, x2⟩ := (substAllF_grows w1 (decodeN_ext x1 hn) (decodeE_ext x1 hr) hF2).wf_ext w1
      dsimp only
      rw [scaM'_eq_F w2 (decodeN_ext (Ext.trans x1 x2) hn) (decodeE_ext (Ext.trans x1 x2) hr) b]

theorem scaM_proj (hwf : st.WF) (hn : st.decodeN n = some N) (hr : st.decodeE r = some R)
    {e sn x : Handle} {i : Nat} (hv : st.viewE? e = some (.proj sn i x)) :
    scaM' n r st e = (match scaM' n r st x with
      | some (x', st1) => if x' == x then some (e, st1) else st1.mkProj sn i x'
      | none => none) := by
  have hx : x < e := kid_lt hwf hv (by simp [Node.kids])
  rw [scaM'_eq_F hwf hn hr e, scaM'_eq_F hwf hn hr x, substAllF, hv]
  simp only [dite_eq_left hx]

/-! ### (b) A find stays a find when the store grows -/

/-- **`ScaP.ext`**: a slot whose key DECODES at `st` (an expression node: under `WF`, every node a walk keys a memo
entry with) and whose result is the key's empty-memo walk as a find at `st` is a find at every grown `st'`.
(Without the key's decode the statement is false: a key `k` that is no node of `st`, e.g. `k = st.top`, has the
walk `(k, st)`, so `ScaP' n r st k k`; once `st'` makes `k` the node `const n us` with `us` the empty list, the walk
at `st'` returns `r`.) -/
theorem ScaP_ext {st' : Store} (hwf : st.WF) (hwf' : st'.WF) (hx : st.Ext st') (hn : st.decodeN n = some N)
    (hr : st.decodeE r = some R) {k : BitVec 64} {v : BitVec 32} (hk : (st.decodeE k.toNat).isSome = true)
    (hp : ScaP' n r st k v) : ScaP' n r st' k v := by
  obtain ⟨K, hK⟩ := Option.isSome_iff_exists.mp hk
  obtain ⟨m', hG⟩ := hp
  obtain ⟨-, -, d⟩ := substConstAllGo_spec k.toNat hwf hn hr (HMemoOK.empty N R st) hK hG
  have hF := substAllF_find hwf' (decodeN_ext hx hn) (decodeE_ext hx hr) k.toNat (decodeE_ext hx hK)
    (decodeE_ext hx d)
  rw [ScaP'_iff, scaM'_eq_F hwf' (decodeN_ext hx hn) (decodeE_ext hx hr)]
  exact hF

/-! ### (c) A walk done once is a find afterwards -/

theorem lt_2_32_of_node {h : Nat} {ent : Entry} (hwf : st.WF) (he : st.nodes[h]? = some ent) :
    h < 2 ^ 32 := by
  have h1 : h + ent.node.words ≤ st.top := (hwf.span h ent he).2
  have h2 := hwf.top_le
  have h3 := hwf.cap_le
  have h4 := Node.words_pos ent.node
  omega

theorem scaM_find {st' : Store} {e e' : Handle} (hwf : st.WF) (hn : st.decodeN n = some N)
    (hr : st.decodeE r = some R) (he : ∃ ent, st.nodes[e]? = some ent)
    (hM : scaM' n r st e = some (e', st')) :
    ScaP' n r st' (BitVec.ofNat 64 e) (BitVec.ofNat 32 e') := by
  obtain ⟨ent, hent⟩ := he
  have he32 : e < 2 ^ 32 := lt_2_32_of_node hwf hent
  have hk : (BitVec.ofNat 64 e).toNat = e := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le he32 (Nat.pow_le_pow_right (by decide) (by decide)))
  cases hve : st.viewE? e with
  | none =>
    rw [scaM_none hve] at hM
    simp only [Option.some.injEq, Prod.mk.injEq] at hM
    obtain ⟨rfl, rfl⟩ := hM
    have hv : (BitVec.ofNat 32 e).toNat = e := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt he32
    rw [ScaP'_iff, hk, hv]
    exact scaM_none hve
  | some w =>
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (decodeE_isSome_of_view hwf hve)
    rw [scaM'_eq_F hwf hn hr] at hM
    obtain ⟨g, d⟩ := substAllF_spec hwf hn hr hE hM
    obtain ⟨w', x'⟩ := g.wf_ext hwf
    obtain ⟨ent', hent'⟩ := Option.isSome_iff_exists.mp (isSome_nodes_of_decodeE (by rw [d]; rfl))
    have hv : (BitVec.ofNat 32 e').toNat = e' := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (lt_2_32_of_node w' hent')
    rw [ScaP'_iff, hk, hv, scaM'_eq_F w' (decodeN_ext x' hn) (decodeE_ext x' hr)]
    exact substAllF_find w' (decodeN_ext x' hn) (decodeE_ext x' hr) e (decodeE_ext x' hE) d

end Machine

end ConLecheX86.Prove.F9.PinsC
