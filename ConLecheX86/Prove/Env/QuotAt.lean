import ConLecheX86.M4a.PinnedLink

open ConLeche ConLecheX86.Model ConLecheX86.Link

namespace ConLecheX86.Prove.Env.QuotAt

theorem internE_eq (st : Store) (v : NodeE) : st.internE v = st.intern (.e v) := rfl
theorem internL_eq (st : Store) (v : NodeL) : st.internL v = st.intern (.l v) := rfl
theorem internLs_eq (st : Store) (us : List Handle) : st.internLs us = st.intern (.ls us) := rfl
theorem internN_eq (st : Store) (v : NodeN) : st.internN v = st.intern (.n v) := rfl
theorem mkBVar_eq (st : Store) (i : Nat) : st.mkBVar i = st.internE (.bvar i) := rfl
theorem mkFVar_eq (st : Store) (idx : Nat) (ty : Handle) : st.mkFVar idx ty = st.internE (.fvar idx ty) := rfl
theorem mkSort_eq (st : Store) (u : Handle) : st.mkSort u = st.internE (.sort u) := rfl
theorem mkConst_eq (st : Store) (n us : Handle) : st.mkConst n us = st.internE (.const n us) := rfl
theorem mkApp_eq (st : Store) (f a : Handle) : st.mkApp f a = st.internE (.app f a) := rfl
theorem mkLam_eq (st : Store) (ty b : Handle) : st.mkLam ty b = st.internE (.lam ty b) := rfl
theorem mkForallE_eq (st : Store) (ty b : Handle) : st.mkForallE ty b = st.internE (.forallE ty b) := rfl
theorem mkLetE_eq (st : Store) (ty v b : Handle) : st.mkLetE ty v b = st.internE (.letE ty v b) := rfl
theorem mkNatLit_eq (st : Store) (v : Nat) : st.mkNatLit v = st.internE (.natLit v) := rfl
theorem mkStrLit_eq (st : Store) (x : Handle) : st.mkStrLit x = st.internE (.strLit x) := rfl
theorem mkByteLit_eq (st : Store) (x : Handle) : st.mkByteLit x = st.internE (.strLit (x + byteMark)) := rfl
theorem mkProj_eq (st : Store) (sn : Handle) (i : Nat) (e : Handle) : st.mkProj sn i e = st.internE (.proj sn i e) :=
  rfl
theorem mkLZero_eq (st : Store) : st.mkLZero = st.internL .zero := rfl
theorem mkLSucc_eq (st : Store) (u : Handle) : st.mkLSucc u = st.internL (.succ u) := rfl
theorem mkLMax_eq (st : Store) (u v : Handle) : st.mkLMax u v = st.internL (.max u v) := rfl
theorem mkLIMax_eq (st : Store) (u v : Handle) : st.mkLIMax u v = st.internL (.imax u v) := rfl
theorem mkLParam_eq (st : Store) (n : Handle) : st.mkLParam n = st.internL (.param n) := rfl
theorem mkNAnon_eq (st : Store) : st.mkNAnon = st.internN .anonymous := rfl
theorem mkNStr_eq (st : Store) (p x : Handle) : st.mkNStr p x = st.internN (.str p x) := rfl
theorem mkNNum_eq (st : Store) (p : Handle) (k : Nat) : st.mkNNum p k = st.internN (.num p k) := rfl

/-! ## Hits: interning what already decodes changes nothing -/

theorem intern_hit {st : Store} (hw : st.WF) {v : Node} {h : Handle} (hn : st.node? h = some v) :
    st.intern v = some (h, st) := by
  have hi : st.index[v]? = some h := (hw.index v h).2 hn
  unfold Store.intern
  rw [hi]

theorem internS_hit {st : Store} (hw : st.WF) {x : String} {h : Handle} (hd : st.decodeS h = some x) :
    st.internS x = some (h, st) :=
  intern_hit hw (node?_of_viewS hd)

theorem internB_hit {st : Store} (hw : st.WF) {b : ByteArray} {h : Handle} (hd : st.decodeB h = some b) :
    st.internB b = some (h, st) :=
  intern_hit hw (node?_of_viewB hw hd)

theorem internNameT_hit {st : Store} (hw : st.WF) :
    ∀ (n : Name) {h : Handle}, st.decodeN h = some n → internNameT st n = some (h, st)
  | .anonymous, h, hd => by
    have hv := decodeN_inv hd
    simp only [internNameT, mkNAnon_eq, internN_eq]
    exact intern_hit hw (node?_of_viewN hv)
  | .str p s, h, hd => by
    obtain ⟨ph, xh, hv, -, -, hp, hx⟩ := decodeN_inv hd
    simp only [internNameT, internNameT_hit hw p hp, obind_some, internS_hit hw hx, mkNStr_eq,
      internN_eq]
    exact intern_hit hw (node?_of_viewN hv)
  | .num p k, h, hd => by
    obtain ⟨ph, hv, -, hp⟩ := decodeN_inv hd
    simp only [internNameT, internNameT_hit hw p hp, obind_some, mkNNum_eq, internN_eq]
    exact intern_hit hw (node?_of_viewN hv)

theorem internNames_hit {st : Store} (hw : st.WF) :
    ∀ {hs : List Handle} {ns : List Name}, st.decNs hs = some ns → internListT internNameT st ns = some (hs, st)
  | [], ns, hd => by
    have : ns = [] := mapM_nil_some.mp hd
    subst this
    rfl
  | x :: hs, ns, hd => by
    obtain ⟨b, bs, hx, hl, rfl⟩ := mapM_cons_some.mp hd
    have ih := internNames_hit hw (hs := hs) (ns := bs) hl
    simp only [internListT, internNameT_hit hw b hx, obind_some, ih, Option.pure_def]

theorem internLevelT_hit {st : Store} (hw : st.WF) :
    ∀ (u : Level) {h : Handle}, st.decodeL h = some u → internLevelT st u = some (h, st)
  | .zero, h, hd => by
    have hv := decodeL_inv hd
    simp only [internLevelT, mkLZero_eq, internL_eq]
    exact intern_hit hw (node?_of_viewL hv)
  | .succ u, h, hd => by
    obtain ⟨a, hv, -, ha⟩ := decodeL_inv hd
    simp only [internLevelT, internLevelT_hit hw u ha, obind_some, mkLSucc_eq, internL_eq]
    exact intern_hit hw (node?_of_viewL hv)
  | .max u v, h, hd => by
    obtain ⟨a, b, hv, -, -, ha, hb⟩ := decodeL_inv hd
    simp only [internLevelT, internLevelT_hit hw u ha, internLevelT_hit hw v hb, obind_some,
      mkLMax_eq, internL_eq]
    exact intern_hit hw (node?_of_viewL hv)
  | .imax u v, h, hd => by
    obtain ⟨a, b, hv, -, -, ha, hb⟩ := decodeL_inv hd
    simp only [internLevelT, internLevelT_hit hw u ha, internLevelT_hit hw v hb, obind_some,
      mkLIMax_eq, internL_eq]
    exact intern_hit hw (node?_of_viewL hv)
  | .param n, h, hd => by
    obtain ⟨nh, hv, -, hn⟩ := decodeL_inv hd
    simp only [internLevelT, internNameT_hit hw n hn, obind_some, mkLParam_eq, internL_eq]
    exact intern_hit hw (node?_of_viewL hv)

theorem internLevels_hit {st : Store} (hw : st.WF) :
    ∀ {hs : List Handle} {us : List Level}, st.decodeLList hs = some us →
      internListT internLevelT st us = some (hs, st)
  | [], us, hd => by
    simp only [Store.decodeLList, Option.some.injEq] at hd
    subst hd
    rfl
  | x :: hs, us, hd => by
    simp only [Store.decodeLList] at hd
    obtain ⟨b, bs, hx, hl, rfl⟩ := opt2_eq_some.mp hd
    simp only [internListT, internLevelT_hit hw b hx, obind_some, internLevels_hit hw hl,
      Option.pure_def]

theorem internLsT_hit {st : Store} (hw : st.WF) {us : List Level} {h : Handle}
    (hd : st.decodeLs h = some us) : internLsT st us = some (h, st) := by
  obtain ⟨hs, hv, -, hl⟩ := decodeLs_inv hd
  simp only [internLsT, internLevels_hit hw hl, obind_some, internLs_eq]
  exact intern_hit hw (node?_of_viewLs hv)

theorem internExprT_hit {st : Store} (hw : st.WF) :
    ∀ (e : Expr) {h : Handle}, st.decodeE h = some e → internExprT st e = some (h, st)
  | .bvar i, h, hd => by
    have hv := decodeE_bvar_inv hd
    simp only [internExprT, mkBVar_eq, internE_eq]
    exact intern_hit hw (node?_of_viewE hv)
  | .fvar i t, h, hd => by
    obtain ⟨ty, hv, -, ht⟩ := decodeE_fvar_inv hd
    simp only [internExprT, internExprT_hit hw t ht, obind_some, mkFVar_eq, internE_eq]
    exact intern_hit hw (node?_of_viewE hv)
  | .sort u, h, hd => by
    obtain ⟨uh, hv, -, hu⟩ := decodeE_sort_inv hd
    simp only [internExprT, internLevelT_hit hw u hu, obind_some, mkSort_eq, internE_eq]
    exact intern_hit hw (node?_of_viewE hv)
  | .const n us, h, hd => by
    obtain ⟨nh, ush, hv, -, -, hn, hus⟩ := decodeE_const_inv hd
    simp only [internExprT, internNameT_hit hw n hn, internLsT_hit hw hus, obind_some, mkConst_eq,
      internE_eq]
    exact intern_hit hw (node?_of_viewE hv)
  | .app f y, h, hd => by
    obtain ⟨a, b, hv, -, -, ha, hb⟩ := decodeE_app_inv hd
    simp only [internExprT, internExprT_hit hw f ha, internExprT_hit hw y hb, obind_some, mkApp_eq,
      internE_eq]
    exact intern_hit hw (node?_of_viewE hv)
  | .lam t y, h, hd => by
    obtain ⟨a, b, hv, -, -, ha, hb⟩ := decodeE_lam_inv hd
    simp only [internExprT, internExprT_hit hw t ha, internExprT_hit hw y hb, obind_some, mkLam_eq,
      internE_eq]
    exact intern_hit hw (node?_of_viewE hv)
  | .forallE t y, h, hd => by
    obtain ⟨a, b, hv, -, -, ha, hb⟩ := decodeE_forallE_inv hd
    simp only [internExprT, internExprT_hit hw t ha, internExprT_hit hw y hb, obind_some,
      mkForallE_eq, internE_eq]
    exact intern_hit hw (node?_of_viewE hv)
  | .letE t y z, h, hd => by
    obtain ⟨a, b, c, hv, -, -, -, ha, hb, hc⟩ := decodeE_letE_inv hd
    simp only [internExprT, internExprT_hit hw t ha, internExprT_hit hw y hb, internExprT_hit hw z hc,
      obind_some, mkLetE_eq, internE_eq]
    exact intern_hit hw (node?_of_viewE hv)
  | .lit (.natVal v), h, hd => by
    have hv := decodeE_natLit_inv hd
    simp only [internExprT, mkNatLit_eq, internE_eq]
    exact intern_hit hw (node?_of_viewE hv)
  | .lit (.strVal s), h, hd => by
    obtain ⟨sh, hv, -, hs⟩ := decodeE_strLit_inv hd
    simp only [internExprT, internS_hit hw hs, obind_some, mkStrLit_eq, internE_eq]
    exact intern_hit hw (node?_of_viewE hv)
  | .lit (.byteArrayVal s), h, hd => by
    obtain ⟨w, hv, hm, -, hs⟩ := decodeE_byteLit_inv hd
    obtain ⟨sh, rfl⟩ : ∃ sh, w = sh + byteMark := ⟨w - byteMark, (Nat.sub_add_cancel hm).symm⟩
    rw [litKid_of_le hm, Nat.add_sub_cancel] at hs
    simp only [internExprT, internB_hit hw hs, obind_some, mkByteLit_eq, internE_eq]
    exact intern_hit hw (node?_of_viewE hv)
  | .proj n i e, h, hd => by
    obtain ⟨nh, eh, hv, -, -, hn, he⟩ := decodeE_proj_inv hd
    simp only [internExprT, internNameT_hit hw n hn, internExprT_hit hw e he, obind_some, mkProj_eq,
      internE_eq]
    exact intern_hit hw (node?_of_viewE hv)

/-! ## The text's form -/

/-- The first `n` forallE domains of the term at `h` (what the text's loop `env_install_quot__dom` reads). -/
def spineDoms (st : Store) : Nat → Handle → Option (List Handle)
  | 0, _ => some []
  | n + 1, h =>
    match st.viewE? h with
    | some (.forallE d b) => (spineDoms st n b).map (d :: ·)
    | _ => none

/-- `lamsM st [d₀, …, d_{m-1}] b` = `lam d₀ (lam d₁ (… (lam d_{m-1} b)))`, made innermost first (the text's loop
`env_install_quot__lam`: index m-1 down to 0). -/
def lamsM : Store → List Handle → Handle → Option (Handle × Store)
  | st, [], b => some (b, st)
  | st, d :: ds, b => do
    let (b', st') ← lamsM st ds b
    st'.mkLam d b'

/-- **The text's maker calls for a rule** (`k = lift`: n = 5, `ind`: n = 4): the fire level `param p0`, then
`bvar (n-1)`, `bvar (n-3)`, `bvar 0`, `app`, `lam`, then the `n` lams over the domains `ds`. Returns the level
handle, the rhs handle and the store. -/
def quotRuleM (st : Store) (p0 : Handle) (n : Nat) (ds : List Handle) : Option (Handle × Handle × Store) := do
  let (lp, st1) ← st.mkLParam p0
  let (b1, st2) ← st1.mkBVar (n - 1)
  let (b3, st3) ← st2.mkBVar (n - 3)
  let (b0, st4) ← st3.mkBVar 0
  let (ap, st5) ← st4.mkApp b3 b0
  let (l, st6) ← st5.mkLam b1 ap
  let (r, st7) ← lamsM st6 ds l
  pure (lp, r, st7)

/-- The number of the rule's binders (= majorIdx = rulePrefix): 5 for `Quot.lift`, 4 for `Quot.ind`. -/
def recN : QuotKind → Nat
  | .lift => 5
  | .ind => 4
  | _ => 0

/-- The record `quotAtH` makes for `lift` / `ind`, from the level handle `lp` and the rhs handle `r`. -/
def recCI (k : QuotKind) (cv : CValH) (qmk lp r : Handle) : CInfoH :=
  .recInfo cv (recN k) (recN k) false [⟨qmk, 1, .levels [lp], r⟩]

/-- The capabilities of `Quot` (con-leche's `IndCaps` defaults: `{}`). -/
def quotCapsH : IndCapsH := ⟨false, [], 0, 0, [], false, none⟩

/-! ## The pin hit, read apart -/

/-- A lockstep compare that succeeds reads an expression node at the handle. -/
theorem pinEqE_view {st : Store} {h : Handle} {e : Expr} (hp : st.pinEqE h e = true) :
    (st.viewE? h).isSome := by
  cases hv : st.viewE? h with
  | some _ => rfl
  | none =>
    exfalso
    rcases e with _ | _ | _ | _ | _ | _ | _ | _ | (_ | _) | _ <;> simp [Store.pinEqE, hv] at hp

/-- Under `WF`, a lockstep compare that succeeds means the handle decodes to the term. -/
theorem decodeE_of_pinEqE {st : Store} (hw : st.WF) {h : Handle} {e : Expr}
    (hp : st.pinEqE h e = true) : st.decodeE h = some e := by
  obtain ⟨w, hw'⟩ := Option.isSome_iff_exists.mp (pinEqE_view hp)
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (decodeE_isSome_of_view hw hw')
  rw [hx, (pinEqE_iff e hx).mp hp]

/-- **The pin hit, read apart**: the form `b`, the decoded level names `ps`, the name and the type of the
record are the pin's at `ps`. -/
theorem hit_parts {st : Store} (hw : st.WF) {k : QuotKind} {cv : CValH}
    (hhit : quotPinHitH st k cv = some true) :
    ∃ b ps, quotLiftedH st k cv = some b ∧ st.decNs cv.lps = some ps ∧
      st.decodeN cv.name = some (quotPinOf b k).toConstantVal.name ∧
      st.decodeE cv.type = some ((quotPinOf b k).toConstantVal.atLps ps).type := by
  simp only [quotPinHitH, obind_eq_some] at hhit
  obtain ⟨b, hb, hat⟩ := hhit
  simp only [quotPinHitAtH, obind_eq_some, Option.pure_def, Option.some.injEq] at hat
  obtain ⟨n, hn, ps, hps, hbool⟩ := hat
  simp only [Bool.and_eq_true, beqPH, beq_iff_eq] at hbool
  obtain ⟨-, ⟨⟨hname, -⟩, hty⟩⟩ := hbool
  refine ⟨b, ps, hb, hps, ?_, decodeE_of_pinEqE hw hty⟩
  rw [hn, hname]
  rfl

/-- A constant value whose three parts already decode is interned as a hit. -/
theorem internCVT_hit {st : Store} (hw : st.WF) {c : CValH} {v : ConstantVal}
    (hn : st.decodeN c.name = some v.name) (hps : st.decNs c.lps = some v.levelParams)
    (ht : st.decodeE c.type = some v.type) : internCVT st v = some (c, st) := by
  obtain ⟨n, ps, t⟩ := c
  simp only [internCVT, internNameT_hit hw _ hn, obind_some, internNames_hit hw hps,
    internExprT_hit hw _ ht, Option.pure_def]

/-! ## The shapes of the pins at level names (by unfolding) -/

theorem ctor_shape (b : Bool) (ps : List Name) :
    (quotPinOf b .ctor).atLps ps = .ctorInfo ((quotPinOf b .ctor).toConstantVal.atLps ps) 2 1 quotName := by
  cases b <;> rfl

theorem sound_shape (b : Bool) (ps : List Name) :
    (quotPinOf b .sound).atLps ps = .axiomInfo ((quotPinOf b .sound).toConstantVal.atLps ps) := by
  cases b <;> rfl

theorem type_shape (b : Bool) (ps : List Name) :
    (quotPinOf b .type).atLps ps = .indInfo ((quotPinOf b .type).toConstantVal.atLps ps) {} := by
  cases b <;> rfl

theorem internCapsT_empty (st : Store) : internCapsT st {} = some (quotCapsH, st) := rfl

/-! ## `quotAtH` in the text's form -/

theorem quotAtH_ctor {st : Store} {wk : Wk} {cv : CValH} (hw : st.WF) (hwk : WkOK st wk)
    (hhit : quotPinHitH st .ctor cv = some true) :
    quotAtH st .ctor cv = some (.ctorInfo cv 2 1 (wk.get .quotName), st) := by
  obtain ⟨b, ps, hb, hps, hn, ht⟩ := hit_parts hw hhit
  have hcv : internCVT st ((quotPinOf b .ctor).toConstantVal.atLps ps) = some (cv, st) :=
    internCVT_hit hw hn hps ht
  have hT : internNameT st quotName = some (wk.get .quotName, st) :=
    internNameT_hit hw _ (hwk .quotName)
  unfold quotAtH
  rw [hb, obind_some, hps, obind_some, ctor_shape]
  simp only [internCIT, hcv, obind_some, hT, Option.pure_def]

theorem quotAtH_sound {st : Store} {cv : CValH} (hw : st.WF) (hhit : quotPinHitH st .sound cv = some true) :
    quotAtH st .sound cv = some (.axiomInfo cv, st) := by
  obtain ⟨b, ps, hb, hps, hn, ht⟩ := hit_parts hw hhit
  have hcv : internCVT st ((quotPinOf b .sound).toConstantVal.atLps ps) = some (cv, st) :=
    internCVT_hit hw hn hps ht
  unfold quotAtH
  rw [hb, obind_some, hps, obind_some, sound_shape]
  simp only [internCIT, hcv, obind_some, Option.pure_def]

theorem quotAtH_type {st : Store} {cv : CValH} (hw : st.WF) (hhit : quotPinHitH st .type cv = some true) :
    quotAtH st .type cv = some (.indInfo cv quotCapsH, st) := by
  obtain ⟨b, ps, hb, hps, hn, ht⟩ := hit_parts hw hhit
  have hcv : internCVT st ((quotPinOf b .type).toConstantVal.atLps ps) = some (cv, st) :=
    internCVT_hit hw hn hps ht
  unfold quotAtH
  rw [hb, obind_some, hps, obind_some, type_shape]
  simp only [internCIT, hcv, obind_some, internCapsT_empty, Option.pure_def]

/-! ## The eliminators: the rule's binders are the type's first binders -/

/-- `lamsE [D₀, …, D_{m-1}] b` = `lam D₀ (… (lam D_{m-1} b))`. -/
def lamsE : List Expr → Expr → Expr
  | [], b => b
  | D :: Ds, b => .lam D (lamsE Ds b)

/-- `pisE [D₀, …, D_{m-1}] b` = `forallE D₀ (… (forallE D_{m-1} b))`. -/
def pisE : List Expr → Expr → Expr
  | [], b => b
  | D :: Ds, b => .forallE D (pisE Ds b)

/-- Every handle of `ds` decodes to the term of `Ds` at the same place (and the lists are equally long). -/
def DecAll (st : Store) : List Handle → List Expr → Prop
  | [], [] => True
  | d :: ds, D :: Ds => st.decodeE d = some D ∧ DecAll st ds Ds
  | _, _ => False

theorem DecAll.ext {st st' : Store} (hx : Store.Ext st st') :
    ∀ {ds : List Handle} {Ds : List Expr}, DecAll st ds Ds → DecAll st' ds Ds
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hd, hr⟩ => ⟨decodeE_ext hx hd, DecAll.ext hx hr⟩

/-- The domains `spineDoms` reads from a handle that decodes to a forallE spine decode to the spine's
domains. -/
theorem spineDoms_dec {st : Store} :
    ∀ {Ds : List Expr} {B : Expr} {h : Handle} {ds : List Handle},
      st.decodeE h = some (pisE Ds B) → spineDoms st Ds.length h = some ds → DecAll st ds Ds
  | [], B, h, ds, _, hs => by
    simp only [List.length_nil, spineDoms, Option.some.injEq] at hs
    subst hs
    trivial
  | D :: Ds, B, h, ds, hd, hs => by
    obtain ⟨ty, b, hv, -, -, hty, hb⟩ := decodeE_forallE_inv hd
    simp only [List.length_cons, spineDoms, hv, Option.map_eq_some_iff] at hs
    obtain ⟨ds', hs', rfl⟩ := hs
    exact ⟨hty, spineDoms_dec hb hs'⟩

/-- **Interning a lam spine whose domains already decode**: the domains are hits (all at the same store,
before the body), then the body is interned, then the lams are made innermost first (`lamsM`). -/
theorem internExprT_lams {st : Store} (hw : st.WF) {inner : Expr} :
    ∀ {ds : List Handle} {Ds : List Expr}, DecAll st ds Ds →
      internExprT st (lamsE Ds inner) = (internExprT st inner).bind (fun p => lamsM p.2 ds p.1)
  | [], [], _ => by
    simp only [lamsE]
    cases internExprT st inner <;> rfl
  | d :: ds, D :: Ds, ⟨hd, hrest⟩ => by
    simp only [lamsE, internExprT, internExprT_hit hw D hd, obind_some]
    rw [internExprT_lams hw hrest]
    cases internExprT st inner with
    | none => rfl
    | some p =>
      obtain ⟨x, s⟩ := p
      simp only [Option.bind_some, lamsM]

/-- The level-name instantiation of a pin's terms at `ps`. -/
def instAt (lps ps : List Name) (e : Expr) : Expr := e.instantiateLevelParams lps (ps.map Level.param)

/-- `Quot.lift`'s first five binders at `ps`. -/
def liftDs (ps : List Name) : List Expr :=
  [instAt [BasisDSL.uN, BasisDSL.vN] ps (BasisDSL.srt BasisDSL.u),
   instAt [BasisDSL.uN, BasisDSL.vN] ps quotRel,
   instAt [BasisDSL.uN, BasisDSL.vN] ps (BasisDSL.srt BasisDSL.v),
   instAt [BasisDSL.uN, BasisDSL.vN] ps quotLiftF,
   instAt [BasisDSL.uN, BasisDSL.vN] ps quotLiftH]

/-- `Quot.ind`'s first four binders at `ps`. -/
def indDs (ps : List Name) : List Expr :=
  [instAt [BasisDSL.uN] ps (BasisDSL.srt BasisDSL.u),
   instAt [BasisDSL.uN] ps quotRel,
   instAt [BasisDSL.uN] ps quotIndMotive,
   instAt [BasisDSL.uN] ps quotIndMk]

theorem lift_shape (ps : List Name) :
    (quotLiftA.toConstantVal.atLps ps).type =
        pisE (liftDs ps) (instAt [BasisDSL.uN, BasisDSL.vN] ps
          (BasisDSL.pi "a" (BasisDSL.ap2 (BasisDSL.cnst quotName [BasisDSL.u]) (BasisDSL.bv 4)
            (BasisDSL.bv 3)) (BasisDSL.bv 3))) ∧
      quotLiftA.atLps ps = .recInfo (quotLiftA.toConstantVal.atLps ps) 5 5 false
        [⟨quotMkName, 1, .levels [Level.subst [BasisDSL.uN, BasisDSL.vN] (ps.map Level.param) BasisDSL.u],
          lamsE (liftDs ps) (.lam (.bvar 4) (.app (.bvar 2) (.bvar 0)))⟩] :=
  ⟨rfl, rfl⟩

theorem ind_shape (ps : List Name) :
    (quotIndA.toConstantVal.atLps ps).type =
        pisE (indDs ps) (instAt [BasisDSL.uN] ps
          (BasisDSL.pi "q" (BasisDSL.ap2 (BasisDSL.cnst quotName [BasisDSL.u]) (BasisDSL.bv 3)
            (BasisDSL.bv 2)) (.app (BasisDSL.bv 2) (BasisDSL.bv 0)))) ∧
      quotIndA.atLps ps = .recInfo (quotIndA.toConstantVal.atLps ps) 4 4 false
        [⟨quotMkName, 1, .levels [Level.subst [BasisDSL.uN] (ps.map Level.param) BasisDSL.u],
          lamsE (indDs ps) (.lam (.bvar 3) (.app (.bvar 1) (.bvar 0)))⟩] :=
  ⟨rfl, rfl⟩

theorem lift_pin (b : Bool) : quotPinOf b .lift = quotLiftA := by cases b <;> rfl

theorem ind_pin (b : Bool) : quotPinOf b .ind = quotIndA := by cases b <;> rfl

/-- The comparand level of the rule at `n0 :: ns`: the first name. -/
theorem subst_u_lift (n0 : Name) (ns : List Name) :
    Level.subst [BasisDSL.uN, BasisDSL.vN] ((n0 :: ns).map Level.param) BasisDSL.u = .param n0 := by
  rfl

theorem subst_u_ind (n0 : Name) (ns : List Name) :
    Level.subst [BasisDSL.uN] ((n0 :: ns).map Level.param) BasisDSL.u = .param n0 := by
  rfl

/-- **The eliminator record, generic in the pin**: the value is a hit, the rule's name is a hit at the
well-known `Quot.mk`, its level `param n0` is the name hit `p0` made into a level (the text's
`st_mk_lparam`), its rhs is a lam spine over domain hits around the text's inner `lam`. -/
theorem rec_part {st : Store} {wk : Wk} (hw : st.WF) (hwk : WkOK st wk) {cv : CValH} {v : ConstantVal}
    (hcv : internCVT st v = some (cv, st))
    {n0 : Name} {p0 : Handle} (hn0 : st.decodeN p0 = some n0) {Ds : List Expr} {ds : List Handle}
    (hdoms : DecAll st ds Ds) (n : Nat) :
    internCIT st (.recInfo v n n false
        [⟨quotMkName, 1, .levels [.param n0],
          lamsE Ds (.lam (.bvar (n - 1)) (.app (.bvar (n - 3)) (.bvar 0)))⟩]) =
      (quotRuleM st p0 n ds).map
        (fun r => (CInfoH.recInfo cv n n false [⟨wk.get .quotMkName, 1, .levels [r.1], r.2.1⟩], r.2.2)) := by
  simp only [internCIT, hcv, obind_some, internListT, internRuleT,
    internNameT_hit hw quotMkName (hwk .quotMkName), internFireT, internLevelT, internNameT_hit hw _ hn0]
  unfold quotRuleM
  cases hlp : st.mkLParam p0 with
  | none => simp
  | some q =>
    obtain ⟨lp, st1⟩ := q
    obtain ⟨w1, x1, -⟩ := mkLParam_spec hw hn0 hlp
    have hdoms1 : DecAll st1 ds Ds := DecAll.ext x1 hdoms
    simp only [obind_some, Option.pure_def]
    rw [internExprT_lams w1 hdoms1]
    simp only [internExprT]
    rcases h1 : st1.mkBVar (n - 1) with _ | ⟨b1, s2⟩
    · simp
    rcases h2 : s2.mkBVar (n - 3) with _ | ⟨b3, s3⟩
    · simp [h2]
    rcases h3 : s3.mkBVar 0 with _ | ⟨b0, s4⟩
    · simp [h2, h3]
    rcases h4 : s4.mkApp b3 b0 with _ | ⟨ap, s5⟩
    · simp [h2, h3, h4]
    rcases h5 : s5.mkLam b1 ap with _ | ⟨l, s6⟩
    · simp [h2, h3, h4, h5]
    rcases h6 : lamsM s6 ds l with _ | ⟨r, s7⟩
    · simp [h2, h3, h4, h5, h6]
    simp [h2, h3, h4, h5, h6]

theorem quotAtH_rec {st : Store} {wk : Wk} {cv : CValH} {k : QuotKind} (hw : st.WF) (hwk : WkOK st wk)
    (hk : k = .lift ∨ k = .ind) (hhit : quotPinHitH st k cv = some true)
    {ds : List Handle} (hds : spineDoms st (recN k) cv.type = some ds)
    {p0 : Handle} (hp0 : cv.lps.head? = some p0) :
    quotAtH st k cv =
      (quotRuleM st p0 (recN k) ds).map (fun r => (recCI k cv (wk.get .quotMkName) r.1 r.2.1, r.2.2)) := by
  obtain ⟨b, ps, hb, hps, hn, ht⟩ := hit_parts hw hhit
  obtain ⟨rest, hlps⟩ : ∃ rest, cv.lps = p0 :: rest := by
    cases h : cv.lps with
    | nil => rw [h] at hp0; cases hp0
    | cons x xs => rw [h] at hp0; cases hp0; exact ⟨xs, rfl⟩
  have hps2 : st.decNs (p0 :: rest) = some ps := by rw [← hlps]; exact hps
  obtain ⟨n0, ns, hn0, -, rfl⟩ := mapM_cons_some.mp hps2
  have hcv : internCVT st ((quotPinOf b k).toConstantVal.atLps (n0 :: ns)) = some (cv, st) :=
    internCVT_hit hw hn hps ht
  unfold quotAtH
  rw [hb, obind_some, hps, obind_some]
  rcases hk with rfl | rfl
  · obtain ⟨hty, hshape⟩ := lift_shape (n0 :: ns)
    rw [lift_pin] at hcv ht ⊢
    rw [hshape, subst_u_lift]
    rw [hty] at ht
    exact rec_part hw hwk hcv hn0 (spineDoms_dec ht hds) 5
  · obtain ⟨hty, hshape⟩ := ind_shape (n0 :: ns)
    rw [ind_pin] at hcv ht ⊢
    rw [hshape, subst_u_ind]
    rw [hty] at ht
    exact rec_part hw hwk hcv hn0 (spineDoms_dec ht hds) 4

end ConLecheX86.Prove.Env.QuotAt
