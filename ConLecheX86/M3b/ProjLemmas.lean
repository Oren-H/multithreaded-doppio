-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M3b.Hyp
public import ConLecheX86.M1.LinkHC
public import ConLeche.Verify.EnvWF

@[expose] public section

namespace ConLecheX86.Link.ProjH

open ConLeche ConLecheX86.Model ConLecheX86.Link

/-! ## `mapM` in `Option` -/

theorem mapM_getElem? {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ i : Nat, (l[i]?).bind f = l'[i]?
  | [], l', h, i => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; simp
  | a :: l, l', h, i => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha, bind] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl, bind] at h
      | some bs =>
        simp only [ha, hl, bind, Option.bind_some, pure, Option.some.injEq] at h
        subst h
        cases i with
        | zero => simp [ha]
        | succ i => simpa using mapM_getElem? hl i

theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → l'.length = l.length
  | [], l', h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; rfl
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha, bind] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl, bind] at h
      | some bs =>
        simp only [ha, hl, bind, Option.bind_some, pure, Option.some.injEq] at h
        subst h
        simp [mapM_length hl]

theorem mapM_some_of_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ {x : α}, x ∈ l → ∃ y, f x = some y
  | [], _, _, _, hx => by simp at hx
  | a :: l, l', h, x, hx => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha, bind] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl, bind] at h
      | some bs =>
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨b, ha⟩
        · exact mapM_some_of_mem hl hx'

theorem mapM_append_some {α β : Type} {f : α → Option β} {l₁ l₂ : List α} {m₁ m₂ : List β}
    (h₁ : l₁.mapM f = some m₁) (h₂ : l₂.mapM f = some m₂) : (l₁ ++ l₂).mapM f = some (m₁ ++ m₂) := by
  rw [List.mapM_append, h₁, h₂]; rfl

theorem mapM_reverse_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → l.reverse.mapM f = some l'.reverse
  | [], l', h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; rfl
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha, bind] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl, bind] at h
      | some bs =>
        simp only [ha, hl, bind, Option.bind_some, pure, Option.some.injEq] at h
        subst h
        rw [List.reverse_cons, List.reverse_cons]
        refine mapM_append_some (mapM_reverse_some hl) ?_
        rw [List.mapM_cons, List.mapM_nil, ha]; rfl

/-- A successful `mapM` survives a map that answers at least where the first one did. -/
theorem mapM_mono {α β : Type} {f g : α → Option β} (hfg : ∀ a b, f a = some b → g a = some b) :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → l.mapM g = some l'
  | [], l', h => h
  | a :: l, l', h => by
    rw [List.mapM_cons] at h ⊢
    cases ha : f a with
    | none => simp [ha, bind] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl, bind] at h
      | some bs =>
        simp only [ha, hl, bind, Option.bind_some, pure, Option.some.injEq] at h
        subst h
        rw [hfg a b ha, mapM_mono hfg hl]; rfl

/-- `find?` through a successful `mapM` whose map keeps the predicate. -/
theorem find?_mapM {α β : Type} {f : α → Option β} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ a b, f a = some b → p a = q b) :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ {a : α}, l.find? p = some a →
      ∃ b, l'.find? q = some b ∧ f a = some b
  | [], _, _, _, hf => by simp at hf
  | x :: l, l', h, a, hf => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx, bind] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hx, hl, bind] at h
      | some bs =>
        simp only [hx, hl, bind, Option.bind_some, pure, Option.some.injEq] at h
        subst h
        have hq := hpq x b hx
        rw [List.find?_cons] at hf
        rw [List.find?_cons]
        cases hpx : p x with
        | true =>
          rw [hpx] at hf
          simp only [Option.some.injEq] at hf
          subst hf
          rw [← hq, hpx]
          exact ⟨b, rfl, hx⟩
        | false =>
          rw [hpx] at hf
          rw [← hq, hpx]
          exact find?_mapM hpq hl hf

/-! ## The decodes of M4a's records, read back -/

theorem decNs_ext {st st' : Store} (hx : st.Ext st') {hs : List H} {Ns : List Name}
    (h : st.decNs hs = some Ns) : st'.decNs hs = some Ns :=
  mapM_mono (fun _ _ hb => decodeN_ext hx hb) h

theorem decNs_length {st : Store} {hs : List H} {Ns : List Name} (h : st.decNs hs = some Ns) :
    Ns.length = hs.length :=
  mapM_length h

theorem decCV_inv {st : Store} {cv : CValH} {CV : ConstantVal} (h : st.decCV cv = some CV) :
    st.decodeN cv.name = some CV.name ∧ st.decNs cv.lps = some CV.levelParams ∧
      st.decodeE cv.type = some CV.type := by
  unfold Store.decCV at h
  cases h1 : st.decodeN cv.name <;> cases h2 : st.decNs cv.lps <;> cases h3 : st.decodeE cv.type <;>
    simp [h1, h2, h3, bind, pure] at h
  subst h
  exact ⟨rfl, rfl, rfl⟩

theorem decCaps_inv {st : Store} {c : IndCapsH} {C : IndCaps} (h : st.decCaps c = some C) :
    c.nparams = C.nparams ∧ c.nIdx = C.nIdx := by
  unfold Store.decCaps at h
  cases h1 : st.decNs c.all <;> cases h2 : st.decNs c.ctors <;> simp [h1, h2, bind, pure] at h
  subst h
  exact ⟨rfl, rfl⟩

theorem decCI_cv {st : Store} {c : CInfoH} {C : ConstantInfo} (h : st.decCI c = some C) :
    st.decCV c.cv = some C.toConstantVal := by
  cases c with
  | axiomInfo v =>
    unfold Store.decCI at h
    cases h1 : st.decCV v <;> simp [h1, bind, pure] at h
    subst h; exact h1
  | defnInfo v x hn =>
    unfold Store.decCI at h
    cases h1 : st.decCV v <;> cases h2 : st.decodeE x <;> simp [h1, h2, bind, pure] at h
    subst h; exact h1
  | thmInfo v =>
    unfold Store.decCI at h
    cases h1 : st.decCV v <;> simp [h1, bind, pure] at h
    subst h; exact h1
  | indInfo v cs =>
    unfold Store.decCI at h
    cases h1 : st.decCV v <;> cases h2 : st.decCaps cs <;> simp [h1, h2, bind, pure] at h
    subst h; exact h1
  | ctorInfo v nP nF T =>
    unfold Store.decCI at h
    cases h1 : st.decCV v <;> cases h2 : st.decodeN T <;> simp [h1, h2, bind, pure] at h
    subst h; exact h1
  | recInfo v mI rP isK rs =>
    unfold Store.decCI at h
    cases h1 : st.decCV v <;> cases h2 : rs.mapM st.decRule <;> simp [h1, h2, bind, pure] at h
    subst h; exact h1

theorem decCI_indInfo {st : Store} {cv : CValH} {caps : IndCapsH} {C : ConstantInfo}
    (h : st.decCI (.indInfo cv caps) = some C) :
    ∃ CV CAPS, C = .indInfo CV CAPS ∧ st.decCV cv = some CV ∧ st.decCaps caps = some CAPS := by
  unfold Store.decCI at h
  cases h1 : st.decCV cv <;> cases h2 : st.decCaps caps <;> simp [h1, h2, bind, pure] at h
  subst h
  exact ⟨_, _, rfl, rfl, rfl⟩

/-- A projection table's decode. -/
theorem decPT_inv {st : Store} {t : ProjTableH} {TT : ProjTable} (h : st.decPT t = some TT) :
    st.decodeN t.structName = some TT.structName ∧ st.decNs t.levelParams = some TT.levelParams ∧
      t.numParams = TT.numParams ∧ st.decodeN t.ctor = some TT.ctor ∧ t.numFields = TT.numFields ∧
      t.bodies.toList.mapM st.decodeE = some TT.bodies.toList := by
  unfold Store.decPT at h
  cases h1 : st.decodeN t.structName <;> cases h2 : st.decNs t.levelParams <;>
    cases h3 : st.decodeN t.ctor <;> cases h4 : t.bodies.toList.mapM st.decodeE <;>
    simp [h1, h2, h3, h4, bind, pure] at h
  subst h
  exact ⟨rfl, rfl, rfl, rfl, rfl, by simp⟩

/-! ## The view's environment -/

/-- What `EnvOKV.decode` says, in parts. -/
theorem envOKV_decode_parts {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env) :
    ∃ cs ts os, V.base.consts.toList.mapM st.decCI = some cs ∧
      V.base.tables.toList.mapM st.decPT = some ts ∧ V.ovl.mapM st.decCI = some os ∧
      env = ⟨os ++ cs.reverse, ts.reverse⟩ := by
  have hd := hV.decode
  unfold EnvV.decode EnvT.decode at hd
  cases h1 : V.base.consts.toList.mapM st.decCI <;> cases h2 : V.base.tables.toList.mapM st.decPT <;>
    cases h3 : V.ovl.mapM st.decCI <;> simp [h1, h2, h3, bind, pure] at hd
  exact ⟨_, _, _, rfl, rfl, rfl, hd.symm⟩

/-- Every record the view finds decodes. -/
theorem findV_decCI {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env) {h : H}
    {c : CInfoH} (hf : V.findV st h = some c) : ∃ C, st.decCI c = some C := by
  obtain ⟨cs, ts, os, hcs, -, hos, -⟩ := envOKV_decode_parts hV
  unfold EnvV.findV at hf
  split at hf
  · rename_i c' hc'
    simp only [Option.some.injEq] at hf
    subst hf
    exact mapM_some_of_mem hos (List.mem_of_find?_eq_some hc')
  · unfold EnvT.findH at hf
    split at hf
    · exact mapM_some_of_mem hcs (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hf))
    · simp at hf

/-- **`findV` is `Env.find?` on the decoded name**: a record found by handle decodes to the constant
con-leche finds. -/
theorem findV_spec {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env) {n : H} {N : Name}
    (hn : st.decodeN n = some N) {c : CInfoH} (hf : V.findV st n = some c) :
    ∃ C, st.decCI c = some C ∧ env.find? N = some C := by
  obtain ⟨C, hC⟩ := findV_decCI hV hf
  refine ⟨C, hC, ?_⟩
  rw [← hV.find n N hn, hf, Option.bind_some, hC]

theorem findV_isSome {st : Store} {V : EnvV} {env : Env} (hV : EnvOKV st V env) {n : H} {N : Name}
    (hn : st.decodeN n = some N) (hf : (V.findV st n).isSome = true) : (env.find? N).isSome = true := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hf
  obtain ⟨C, -, hC⟩ := findV_spec hV hn hc
  rw [hC]; rfl

/-- **`findTableV` is `Env.findTable?` on the decoded name** (the scan's name compare is the handle
compare by L-HC). -/
theorem findTableV_spec {st : Store} (hwf : st.WF) {V : EnvV} {env : Env} (hV : EnvOKV st V env)
    {T : H} {TN : Name} (hT : st.decodeN T = some TN) {t : ProjTableH}
    (h : V.findTableV st T = some t) :
    ∃ TT, env.findTable? TN = some TT ∧ st.decPT t = some TT := by
  unfold EnvV.findTableV at h
  split at h
  · rename_i hfv
    obtain ⟨cs, ts, os, -, hts, -, rfl⟩ := envOKV_decode_parts hV
    have hfe := findV_isSome hV hT hfv
    have hpq : ∀ (a : ProjTableH) (b : ProjTable), st.decPT a = some b →
        (a.structName == T) = (b.structName == TN) := fun a b hab =>
      (beq_decodeN hwf (decPT_inv hab).1 hT).symm
    obtain ⟨TT, hfind, hdec⟩ := find?_mapM hpq (mapM_reverse_some hts) h
    refine ⟨TT, ?_, hdec⟩
    unfold Env.findTable?
    have hfe' : ((⟨os ++ cs.reverse, ts.reverse⟩ : Env).find? TN).isSome = true := hfe
    simp only [hfe', ↓reduceIte]
    exact hfind
  · exact absurd h (by simp)

/-! ## The projection entry -/

/-- **A handle entry decodes to a con-leche entry**, field by field. -/
structure ProjEntryD (st : Store) (e : ProjEntryH) (E : ProjEntry) : Prop where
  structName : st.decodeN e.structName = some E.structName
  idx : e.idx = E.idx
  levelParams : st.decNs e.levelParams = some E.levelParams
  numParams : e.numParams = E.numParams
  ctor : st.decodeN e.ctor = some E.ctor
  numFields : e.numFields = E.numFields
  body : st.decodeE e.body = some E.body

theorem ProjEntryD.ext {st st' : Store} (hx : st.Ext st') {e : ProjEntryH} {E : ProjEntry}
    (h : ProjEntryD st e E) : ProjEntryD st' e E where
  structName := decodeN_ext hx h.structName
  idx := h.idx
  levelParams := decNs_ext hx h.levelParams
  numParams := h.numParams
  ctor := decodeN_ext hx h.ctor
  numFields := h.numFields
  body := decodeE_ext hx h.body

/-- **`findProjV` is `Env.findProj?` on the decoded name**, and its entry decodes to con-leche's
(the body at `i < numFields` is a real body: `TableWF`'s `bodies.size = numFields`). -/
theorem findProjV_spec {st : Store} (hwf : st.WF) {V : EnvV} {env : Env} (hV : EnvOKV st V env)
    (henv : EnvWF env) {T : H} {TN : Name} (hT : st.decodeN T = some TN) {i : Nat} {e : ProjEntryH}
    (h : V.findProjV st T i = some e) :
    ∃ E, env.findProj? TN i = some E ∧ ProjEntryD st e E := by
  unfold EnvV.findProjV at h
  split at h
  · rename_i t ht
    obtain ⟨TT, hTT, hdec⟩ := findTableV_spec hwf hV hT ht
    obtain ⟨hsn, hlp, hnp, hct, hnf, hbs⟩ := decPT_inv hdec
    have hsz : TT.bodies.size = TT.numFields := (henv.table hTT).2.1
    split at h
    · rename_i hi
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨TT.entry i, ?_, ?_⟩
      · unfold Env.findProj?
        simp only [hTT, show i < TT.numFields by omega, ↓reduceIte]
      · have hiT : i < TT.bodies.size := by omega
        have hb := mapM_getElem? hbs i
        rw [Array.getElem?_toList, Array.getElem?_toList, Array.getElem?_eq_getElem hiT] at hb
        have hit : i < t.bodies.size := by
          rcases hq : t.bodies[i]? with _ | x
          · rw [hq] at hb; simp at hb
          · exact (Array.getElem?_eq_some_iff.mp hq).1
        rw [Array.getElem?_eq_getElem hit, Option.bind_some] at hb
        exact {
          structName := hsn
          idx := rfl
          levelParams := hlp
          numParams := hnp
          ctor := hct
          numFields := hnf
          body := by
            show st.decodeE (t.bodies.getD i 0) = some (TT.bodies.getD i default)
            rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
              Array.getElem?_eq_getElem hit, Array.getElem?_eq_getElem hiT]
            exact hb }
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-! ## The guard rows' pure function -/

/-- con-leche's `projGuardRows` after its constructor lookup, at the constructor's
level-instantiated type `cty`: the parameters opened, then the field loop. CoreC's cached
`projGuardRowsC nP idx cty` equals it. -/
def projGuardRowsAt (nP idx : Nat) (cty : Expr) : Option (List (Nat × Expr)) :=
  match openPisAtFvars nP cty 0 with
  | some (_, r) => projGuardRowsGo idx nP r
  | none => none

theorem projGuardRows_eq_at (find? : Name → Option ConstantInfo) (entry : ProjEntry)
    (us : List Level) :
    projGuardRows find? entry us = match find? entry.ctor with
      | some ci => projGuardRowsAt entry.numParams entry.idx
          (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us)
      | none => none := by
  unfold projGuardRows projGuardRowsAt
  rfl

/-! ## Decodes of handle lists survive a store extension -/

theorem mapDecE_ext {st st' : Store} (hx : st.Ext st') :
    ∀ {l : List H} {L : List Expr}, l.map st.decodeE = L.map some → l.map st'.decodeE = L.map some
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: _, _ :: _, h => by
    simp only [List.map_cons, List.cons.injEq] at h ⊢
    exact ⟨decodeE_ext hx h.1, mapDecE_ext hx h.2⟩

/-- The rows of a guard, depth and term handle, decode to con-leche's rows. -/
theorem rowsDec_ext {st st' : Store} (hx : st.Ext st') :
    ∀ {l : List (Nat × H)} {L : List (Nat × Expr)},
      l.map (fun p => (p.1, st.decodeE p.2)) = L.map (fun p => (p.1, some p.2)) →
      l.map (fun p => (p.1, st'.decodeE p.2)) = L.map (fun p => (p.1, some p.2))
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: _, _ :: _, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h ⊢
    exact ⟨⟨h.1.1, decodeE_ext hx h.1.2⟩, rowsDec_ext hx h.2⟩

/-! ## Run facts -/

/-- A computation that never succeeds has every post. -/
theorem runs_of_never {P env : Env} {fe : EnvV} {α : Type} {s₀ : RState} {c : RM α}
    {Q : Store → α → Prop} (h : ∀ r s', ¬ c s₀ = .ok (r, s')) : Runs P env fe s₀ c Q :=
  fun r s' hr => absurd hr (h r s')

/-- A bind whose continuation never succeeds never succeeds. -/
theorem never_bind {α β : Type} {s₀ : RState} {x : RM α} {f : α → RM β}
    (h : ∀ a s, ∀ r s', ¬ f a s = .ok (r, s')) : ∀ r s', ¬ (x >>= f) s₀ = .ok (r, s') := by
  intro r s' hr
  obtain ⟨a, s₁, -, h2⟩ := RM.bind_ok.mp hr
  exact h a s₁ r s' h2

/-- `unless c do failE e` followed by the rest `j` (the join point the `do` notation makes): a run succeeds
only where `c` holds, and is then `j`'s. -/
theorem runs_unless {P env : Env} {fe : EnvV} {β : Type} {s₀ : RState} {c : Prop} {inst : Decidable c}
    {e : CheckError} {j : PUnit → RM β} {Q : Store → β → Prop}
    (h : c → Runs P env fe s₀ (j PUnit.unit) Q) :
    Runs P env fe s₀ (@ite _ c inst (j PUnit.unit) (failE e >>= fun r => j r)) Q := by
  intro r s' hr
  split at hr
  · rename_i hc
    exact h hc r s' hr
  · obtain ⟨a, s₁, h1, _⟩ := RM.bind_ok.mp hr
    exact absurd h1 RM.failE_ok

end ConLecheX86.Link.ProjH
