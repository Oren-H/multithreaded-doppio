module

public import ConLecheX86.M6.Builtin
public import ConLecheX86.M6.PinsLink
public import ConLecheX86.M4a.NamesLink
public import ConLecheX86.M1.Link
public import ConLecheX86.M3k.EnvGrow

public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Builtin

/-- The decode of one certificate statement on handles. -/
def decStmt (st : Store) (p : List Handle × Handle) : Option (List Expr × Expr) :=
  opt2 Prod.mk (p.1.mapM st.decodeE) (st.decodeE p.2)

/-! ## Monotone decodes: a decode that succeeds keeps its value when the store grows -/

theorem decStmt_ext {st st' : Store} (hx : Ext st st') {p : List Handle × Handle}
    {s : List Expr × Expr} (hd : decStmt st p = some s) : decStmt st' p = some s := by
  unfold decStmt at hd ⊢
  obtain ⟨a, b, ha, hb, rfl⟩ := opt2_eq_some.1 hd
  exact opt2_eq_some.2 ⟨a, b, EnvGrow.mapM_some_mono (fun _ _ => decodeE_ext hx) ha, decodeE_ext hx hb, rfl⟩

/-- A list of records (`mapM decCI`) keeps its decode. -/
theorem decCIs_ext {st st' : Store} (hx : Ext st st') {cs : List CInfoH} {cis : List ConstantInfo}
    (hd : cs.mapM st.decCI = some cis) : cs.mapM st'.decCI = some cis :=
  EnvGrow.mapM_some_mono (fun _ _ => decCI_ext hx) hd

/-- A list of blocks keeps its decode. -/
theorem decBlocks_ext {st st' : Store} (hx : Ext st st') {bs : List (List CInfoH)}
    {bis : List (List ConstantInfo)} (hd : bs.mapM (·.mapM st.decCI) = some bis) :
    bs.mapM (·.mapM st'.decCI) = some bis :=
  EnvGrow.mapM_some_mono (fun _ _ => decCIs_ext hx) hd

/-- A list of statements keeps its decode. -/
theorem decStmts_ext {st st' : Store} (hx : Ext st st') {ps : List (List Handle × Handle)}
    {ss : List (List Expr × Expr)} (hd : ps.mapM (decStmt st) = some ss) :
    ps.mapM (decStmt st') = some ss :=
  EnvGrow.mapM_some_mono (fun _ _ => decStmt_ext hx) hd

/-- A list of lists of statements keeps its decode. -/
theorem decStmtss_ext {st st' : Store} (hx : Ext st st') {pss : List (List (List Handle × Handle))}
    {sss : List (List (List Expr × Expr))} (hd : pss.mapM (·.mapM (decStmt st)) = some sss) :
    pss.mapM (·.mapM (decStmt st')) = some sss :=
  EnvGrow.mapM_some_mono (fun _ _ => decStmts_ext hx) hd

/-! ## The name test on handles is the name test on names (the core of `nameFlag_spec`) -/

/-- Under `WkOK` and `WF`, the handle compare with a well-known name is the name compare on the decode. -/
theorem wk_get_beq_iff {st : Store} {wk : Wk} (hwf : st.WF) (hwk : WkOK st wk) {h : Handle} {n : Name}
    (hn : st.decodeN h = some n) (k : WkN) : (wk.get k == h) = (k.name == n) :=
  (beq_decodeN hwf (hwk k) hn).symm

/-- `List.find?` of two predicates that agree on every element of the list. -/
theorem find?_congr {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, hpq => by
    have ha := hpq a List.mem_cons_self
    have ih := find?_congr (l := l) (fun b hb => hpq b (List.mem_cons_of_mem a hb))
    simp only [List.find?_cons, ha, ih]

/-- **The well-known name a handle is, found by handle or by name, is the same.** -/
theorem find?_wk_get_eq {st : Store} {wk : Wk} (hwf : st.WF) (hwk : WkOK st wk) {h : Handle} {n : Name}
    (hn : st.decodeN h = some n) (l : List WkN) :
    l.find? (fun k => wk.get k == h) = l.find? (fun k => k.name == n) :=
  find?_congr (fun k _ => wk_get_beq_iff hwf hwk hn k)

/-- **The built-in record is right in a store**: every handle decodes to con-leche's own constant. -/
structure WKOK (st : Store) (wk : WK) : Prop where
  names : WkOK st wk.names
  anon : st.decodeN wk.nAnon = some .anonymous
  lzero : st.decodeL wk.lZero = some .zero
  /-- no variable of the core is open -/
  ctx : st.ctx = []
  basis : wk.basis.mapM (·.mapM st.decCI) = some (basisKinds.map BasisKind.decls)
  quotLifted : wk.quotLifted.mapM st.decCI = some quotLiftedPins
  certs : wk.certs.mapM (·.mapM (decStmt st)) = some (natDivModNames.map divModCertStmts)

/-! ## The encoders' specs (on `encodeN`, `encodeL`, `encodeE` of M1) -/

/-- A well-formed store with no variable of the core open: where the encoders run. -/
def WFC (st : Store) : Prop := st.WF ∧ st.ctx = []

/-- One step of an encoder keeps both. -/
theorem WFC.step {st st' : Store} {A : Prop} (h : WFC st) (hr : st'.WF ∧ Ext st st' ∧ A) : WFC st' ∧ Ext st st' ∧ A :=
  ⟨⟨hr.1, hr.2.1.ctx.trans h.2⟩, hr.2⟩

theorem encodeN_specC {st st' : Store} {n : Name} {h : Handle} (hwf : WFC st) (he : st.encodeN n = some (h, st')) :
    WFC st' ∧ Ext st st' ∧ st'.decodeN h = some n := hwf.step (encodeN_spec hwf.1 he)

theorem encodeL_specC {st st' : Store} {u : Level} {h : Handle} (hwf : WFC st) (he : st.encodeL u = some (h, st')) :
    WFC st' ∧ Ext st st' ∧ st'.decodeL h = some u := hwf.step (encodeL_spec hwf.1 he)

theorem encodeE_specC {st st' : Store} {e : Expr} {h : Handle} (hwf : WFC st) (he : st.encodeE e = some (h, st')) :
    WFC st' ∧ Ext st st' ∧ st'.decodeE h = some e := hwf.step (encodeE_spec hwf.2 hwf.1 he)

/-- **A list encoder** (each element by `f`, results consed in order) keeps `WF`, only grows the store,
and its handles decode (`mapM dec`) to the images of the elements under `g`. -/
theorem encList_spec {α β γ : Type} {enc : Store → List α → Option (List β × Store)}
    {f : Store → α → Option (β × Store)} {dec : Store → β → Option γ} {g : α → γ}
    (hnil : ∀ st, enc st [] = some ([], st))
    (hcons : ∀ st x xs, enc st (x :: xs) = (do
      let (h, st) ← f st x
      let (hs, st) ← enc st xs
      pure (h :: hs, st)))
    (hf : ∀ {st st' : Store} {x : α} {h : β}, WFC st → f st x = some (h, st') →
      WFC st' ∧ Ext st st' ∧ dec st' h = some (g x))
    (hext : ∀ {st st' : Store} {h : β} {y : γ}, Ext st st' → dec st h = some y → dec st' h = some y) :
    ∀ (xs : List α) {st st' : Store} {hs : List β}, WFC st → enc st xs = some (hs, st') →
      WFC st' ∧ Ext st st' ∧ hs.mapM (dec st') = some (xs.map g)
  | [], st, st', hs, hwf, he => by
    rw [hnil] at he
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hwf, Ext.refl _, by simp⟩
  | x :: xs, st, st', hs, hwf, he => by
    rw [hcons] at he
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at he
    obtain ⟨⟨h, st1⟩, h1, ⟨hs', st2⟩, h2, rfl, rfl⟩ := he
    obtain ⟨w1, x1, d1⟩ := hf hwf h1
    obtain ⟨w2, x2, d2⟩ := encList_spec hnil hcons hf hext xs w1 h2
    refine ⟨w2, x1.trans x2, ?_⟩
    simp only [List.mapM_cons, List.map_cons, hext x2 d1, d2, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]

/-- `encList_spec` with the elements themselves as the decodes. -/
theorem encList_spec' {α β : Type} {enc : Store → List α → Option (List β × Store)}
    {f : Store → α → Option (β × Store)} {dec : Store → β → Option α}
    (hnil : ∀ st, enc st [] = some ([], st))
    (hcons : ∀ st x xs, enc st (x :: xs) = (do
      let (h, st) ← f st x
      let (hs, st) ← enc st xs
      pure (h :: hs, st)))
    (hf : ∀ {st st' : Store} {x : α} {h : β}, WFC st → f st x = some (h, st') →
      WFC st' ∧ Ext st st' ∧ dec st' h = some x)
    (hext : ∀ {st st' : Store} {h : β} {y : α}, Ext st st' → dec st h = some y → dec st' h = some y)
    (xs : List α) {st st' : Store} {hs : List β} (hwf : WFC st) (he : enc st xs = some (hs, st')) :
    WFC st' ∧ Ext st st' ∧ hs.mapM (dec st') = some xs := by
  have := encList_spec (g := id) hnil hcons hf hext xs hwf he
  rwa [List.map_id] at this

theorem encodeNs_spec {st st' : Store} {ns : List Name} {hs : List Handle} (hwf : WFC st)
    (he : encodeNs st ns = some (hs, st')) : WFC st' ∧ Ext st st' ∧ st'.decNs hs = some ns :=
  encList_spec' (enc := encodeNs) (f := Store.encodeN) (dec := Store.decodeN) (fun _ => rfl)
    (fun _ _ _ => rfl) encodeN_specC (fun hx hd => decodeN_ext hx hd) ns hwf he

theorem encodeLvls_spec {st st' : Store} {us : List Level} {hs : List Handle} (hwf : WFC st)
    (he : encodeLvls st us = some (hs, st')) : WFC st' ∧ Ext st st' ∧ st'.decLs hs = some us :=
  encList_spec' (enc := encodeLvls) (f := Store.encodeL) (dec := Store.decodeL) (fun _ => rfl)
    (fun _ _ _ => rfl) encodeL_specC (fun hx hd => decodeL_ext hx hd) us hwf he

theorem encodeEs_spec {st st' : Store} {es : List Expr} {hs : List Handle} (hwf : WFC st)
    (he : encodeEs st es = some (hs, st')) : WFC st' ∧ Ext st st' ∧ st'.decEs hs = some es :=
  encList_spec' (enc := encodeEs) (f := Store.encodeE) (dec := Store.decodeE) (fun _ => rfl)
    (fun _ _ _ => rfl) encodeE_specC (fun hx hd => decodeE_ext hx hd) es hwf he

theorem encodeCV_spec {st st' : Store} {cv : ConstantVal} {h : CValH} (hwf : WFC st)
    (he : encodeCV st cv = some (h, st')) : WFC st' ∧ Ext st st' ∧ st'.decCV h = some cv := by
  unfold encodeCV at he
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at he
  obtain ⟨⟨n, st1⟩, h1, ⟨ps, st2⟩, h2, ⟨t, st3⟩, h3, rfl, rfl⟩ := he
  obtain ⟨w1, x1, d1⟩ := encodeN_specC hwf h1
  obtain ⟨w2, x2, d2⟩ := encodeNs_spec w1 h2
  obtain ⟨w3, x3, d3⟩ := encodeE_specC w2 h3
  refine ⟨w3, (x1.trans x2).trans x3, ?_⟩
  simp only [decCV, decodeN_ext (x2.trans x3) d1, decNs_ext x3 d2, d3, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def]

theorem encodeFire_spec {st st' : Store} {r : RecRuleFire} {h : RecRuleFireH} (hwf : WFC st)
    (he : encodeFire st r = some (h, st')) : WFC st' ∧ Ext st st' ∧ st'.decFire h = some r := by
  cases r with
  | plain =>
    simp only [encodeFire, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hwf, Ext.refl _, rfl⟩
  | nested lv ps =>
    simp only [encodeFire, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨⟨hl, st1⟩, h1, ⟨hp, st2⟩, h2, rfl, rfl⟩ := he
    obtain ⟨w1, x1, d1⟩ := encodeLvls_spec hwf h1
    obtain ⟨w2, x2, d2⟩ := encodeEs_spec w1 h2
    refine ⟨w2, x1.trans x2, ?_⟩
    simp only [decFire, decLs_ext x2 d1, d2, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | levels lv =>
    simp only [encodeFire, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨⟨hl, st1⟩, h1, rfl, rfl⟩ := he
    obtain ⟨w1, x1, d1⟩ := encodeLvls_spec hwf h1
    refine ⟨w1, x1, ?_⟩
    simp only [decFire, d1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem encodeRule_spec {st st' : Store} {r : RecRule} {h : RecRuleH} (hwf : WFC st)
    (he : encodeRule st r = some (h, st')) : WFC st' ∧ Ext st st' ∧ st'.decRule h = some r := by
  unfold encodeRule at he
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at he
  obtain ⟨⟨c, st1⟩, h1, ⟨f, st2⟩, h2, ⟨x, st3⟩, h3, rfl, rfl⟩ := he
  obtain ⟨w1, x1, d1⟩ := encodeN_specC hwf h1
  obtain ⟨w2, x2, d2⟩ := encodeFire_spec w1 h2
  obtain ⟨w3, x3, d3⟩ := encodeE_specC w2 h3
  refine ⟨w3, (x1.trans x2).trans x3, ?_⟩
  simp only [decRule, decodeN_ext (x2.trans x3) d1, decFire_ext x3 d2, d3, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def]

theorem encodeRules_spec {st st' : Store} {rs : List RecRule} {hs : List RecRuleH} (hwf : WFC st)
    (he : encodeRules st rs = some (hs, st')) :
    WFC st' ∧ Ext st st' ∧ hs.mapM st'.decRule = some rs :=
  encList_spec' (enc := encodeRules) (f := encodeRule) (dec := Store.decRule) (fun _ => rfl)
    (fun _ _ _ => rfl) encodeRule_spec (fun hx hd => decRule_ext hx hd) rs hwf he

theorem encodeCaps_spec {st st' : Store} {c : IndCaps} {h : IndCapsH} (hwf : WFC st)
    (he : encodeCaps st c = some (h, st')) : WFC st' ∧ Ext st st' ∧ st'.decCaps h = some c := by
  unfold encodeCaps at he
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at he
  obtain ⟨⟨al, st1⟩, h1, ⟨cs, st2⟩, h2, rfl, rfl⟩ := he
  obtain ⟨w1, x1, d1⟩ := encodeNs_spec hwf h1
  obtain ⟨w2, x2, d2⟩ := encodeNs_spec w1 h2
  refine ⟨w2, x1.trans x2, ?_⟩
  simp only [decCaps, decNs_ext x2 d1, d2, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem encodeCI_spec {st st' : Store} {c : ConstantInfo} {h : CInfoH} (hwf : WFC st)
    (he : encodeCI st c = some (h, st')) : WFC st' ∧ Ext st st' ∧ st'.decCI h = some c := by
  cases c with
  | axiomInfo v =>
    simp only [encodeCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨⟨hv, st1⟩, h1, rfl, rfl⟩ := he
    obtain ⟨w1, x1, d1⟩ := encodeCV_spec hwf h1
    refine ⟨w1, x1, ?_⟩
    simp only [decCI, d1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | defnInfo v x hint =>
    simp only [encodeCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨⟨hv, st1⟩, h1, ⟨hx, st2⟩, h2, rfl, rfl⟩ := he
    obtain ⟨w1, x1, d1⟩ := encodeCV_spec hwf h1
    obtain ⟨w2, x2, d2⟩ := encodeE_specC w1 h2
    refine ⟨w2, x1.trans x2, ?_⟩
    simp only [decCI, decCV_ext x2 d1, d2, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | thmInfo v =>
    simp only [encodeCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨⟨hv, st1⟩, h1, rfl, rfl⟩ := he
    obtain ⟨w1, x1, d1⟩ := encodeCV_spec hwf h1
    refine ⟨w1, x1, ?_⟩
    simp only [decCI, d1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | indInfo v c =>
    simp only [encodeCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨⟨hv, st1⟩, h1, ⟨hc, st2⟩, h2, rfl, rfl⟩ := he
    obtain ⟨w1, x1, d1⟩ := encodeCV_spec hwf h1
    obtain ⟨w2, x2, d2⟩ := encodeCaps_spec w1 h2
    refine ⟨w2, x1.trans x2, ?_⟩
    simp only [decCI, decCV_ext x2 d1, d2, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | ctorInfo v nP nF T =>
    simp only [encodeCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨⟨hv, st1⟩, h1, ⟨hT, st2⟩, h2, rfl, rfl⟩ := he
    obtain ⟨w1, x1, d1⟩ := encodeCV_spec hwf h1
    obtain ⟨w2, x2, d2⟩ := encodeN_specC w1 h2
    refine ⟨w2, x1.trans x2, ?_⟩
    simp only [decCI, decCV_ext x2 d1, d2, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | recInfo v mI rP isK rs =>
    simp only [encodeCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨⟨hv, st1⟩, h1, ⟨hr, st2⟩, h2, rfl, rfl⟩ := he
    obtain ⟨w1, x1, d1⟩ := encodeCV_spec hwf h1
    obtain ⟨w2, x2, d2⟩ := encodeRules_spec w1 h2
    refine ⟨w2, x1.trans x2, ?_⟩
    simp only [decCI, decCV_ext x2 d1, d2, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem encodeCIs_spec {st st' : Store} {cs : List ConstantInfo} {hs : List CInfoH} (hwf : WFC st)
    (he : encodeCIs st cs = some (hs, st')) :
    WFC st' ∧ Ext st st' ∧ hs.mapM st'.decCI = some cs :=
  encList_spec' (enc := encodeCIs) (f := encodeCI) (dec := Store.decCI) (fun _ => rfl)
    (fun _ _ _ => rfl) encodeCI_spec (fun hx hd => decCI_ext hx hd) cs hwf he

theorem encodeBlocks_spec {st st' : Store} {bs : List (List ConstantInfo)} {hs : List (List CInfoH)}
    (hwf : WFC st) (he : encodeBlocks st bs = some (hs, st')) :
    WFC st' ∧ Ext st st' ∧ hs.mapM (·.mapM st'.decCI) = some bs :=
  encList_spec' (enc := encodeBlocks) (f := encodeCIs) (dec := fun st b => b.mapM st.decCI)
    (fun _ => rfl) (fun _ _ _ => rfl) encodeCIs_spec (fun hx hd => decCIs_ext hx hd) bs hwf he

theorem encodeStmt_spec {st st' : Store} {s : List Expr × Expr} {h : List Handle × Handle}
    (hwf : WFC st) (he : encodeStmt st s = some (h, st')) :
    WFC st' ∧ Ext st st' ∧ decStmt st' h = some s := by
  unfold encodeStmt at he
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at he
  obtain ⟨⟨hs, st1⟩, h1, ⟨e, st2⟩, h2, rfl, rfl⟩ := he
  obtain ⟨w1, x1, d1⟩ := encodeEs_spec hwf h1
  obtain ⟨w2, x2, d2⟩ := encodeE_specC w1 h2
  refine ⟨w2, x1.trans x2, ?_⟩
  exact opt2_eq_some.2 ⟨s.1, s.2, decEs_ext x2 d1, d2, rfl⟩

theorem encodeStmts_spec {st st' : Store} {ss : List (List Expr × Expr)}
    {hs : List (List Handle × Handle)} (hwf : WFC st) (he : encodeStmts st ss = some (hs, st')) :
    WFC st' ∧ Ext st st' ∧ hs.mapM (decStmt st') = some ss :=
  encList_spec' (enc := encodeStmts) (f := encodeStmt) (dec := decStmt) (fun _ => rfl)
    (fun _ _ _ => rfl) encodeStmt_spec (fun hx hd => decStmt_ext hx hd) ss hwf he

theorem encodeStmtss_spec {st st' : Store} {cs : List Name} {hs : List (List (List Handle × Handle))}
    (hwf : WFC st) (he : encodeStmtss st cs = some (hs, st')) :
    WFC st' ∧ Ext st st' ∧ hs.mapM (·.mapM (decStmt st')) = some (cs.map divModCertStmts) :=
  encList_spec (enc := encodeStmtss) (f := fun st c => encodeStmts st (divModCertStmts c))
    (dec := fun st p => p.mapM (decStmt st)) (fun _ => rfl) (fun _ _ _ => rfl) encodeStmts_spec
    (fun hx hd => decStmts_ext hx hd) cs hwf he

/-- **THE LINK L-BI**: `bi_init`'s model keeps the store well formed, only grows it, and its handles
decode to con-leche's constants. -/
theorem biInitH_spec {st st' : Store} {wk : WK} (hwf : WFC st) (h : biInitH st = some (wk, st')) :
    WFC st' ∧ Ext st st' ∧ WKOK st' wk := by
  unfold biInitH at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨w0, st1⟩, h1, ⟨nA, st2⟩, h2, ⟨lZ, st3⟩, h3, ⟨bs, st4⟩, h4, ⟨ql, st5⟩, h5,
    ⟨cs, st6⟩, h6, rfl, rfl⟩ := h
  obtain ⟨w1, x1, d1⟩ := WFC.step hwf (internWk_spec hwf.1 h1)
  obtain ⟨w2, x2, d2⟩ := WFC.step w1 (mkNAnon_spec w1.1 h2)
  obtain ⟨w3, x3, d3⟩ := WFC.step w2 (mkLZero_spec w2.1 h3)
  obtain ⟨w4, x4, d4⟩ := encodeBlocks_spec w3 h4
  obtain ⟨w5, x5, d5⟩ := encodeCIs_spec w4 h5
  obtain ⟨w6, x6, d6⟩ := encodeStmtss_spec w5 h6
  have y5 : Ext st5 st6 := x6
  have y4 : Ext st4 st6 := x5.trans y5
  have y3 : Ext st3 st6 := x4.trans y4
  have y2 : Ext st2 st6 := x3.trans y3
  have y1 : Ext st1 st6 := x2.trans y2
  refine ⟨w6, x1.trans y1, ?_⟩
  exact ⟨WkOK.ext y1 d1, decodeN_ext y2 d2, decodeL_ext y3 d3, w6.2, decBlocks_ext y4 d4,
    decCIs_ext y5 d5, d6⟩

/-- **The built-in record stays right when the store grows.** -/
theorem WKOK.ext {st st' : Store} {wk : WK} (hx : Ext st st') (h : WKOK st wk) : WKOK st' wk :=
  ⟨WkOK.ext hx h.names, decodeN_ext hx h.anon, decodeL_ext hx h.lzero, hx.ctx.trans h.ctx, decBlocks_ext hx h.basis,
    decCIs_ext hx h.quotLifted, decStmtss_ext hx h.certs⟩

/-- The flag of a con-leche name: the flag of the first well-known name that is it, else 0. -/
def flagOf (n : Name) : UInt8 :=
  match WkN.all.find? (fun k => k.name == n) with
  | some k => wkFlag k
  | none => 0

/-- **The name flag is a function of the decoded name.** -/
theorem nameFlag_spec {st : Store} {wk : WK} (hwf : st.WF) (hk : WKOK st wk) {h : Handle} {n : Name}
    (hn : st.decodeN h = some n) : nameFlag wk h = flagOf n := by
  unfold nameFlag flagOf
  rw [find?_wk_get_eq hwf hk.names hn WkN.all]
  rfl

/-- The two inline handles of the pin reader, from `WKOK`. -/
theorem WKOK.inline {st : Store} {wk : WK} (h : WKOK st wk) : InlineOK st wk.nAnon wk.lZero :=
  ⟨h.anon, h.lzero, h.ctx⟩

end ConLecheX86.Link
