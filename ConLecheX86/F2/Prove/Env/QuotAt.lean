import ConLecheX86.F2.Prove.Env.InstallQuotLem
import ConLecheX86.F2.Roots.InternHit2

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Env.QuotAt

/-! ## The makers as interns (rfl lemmas) -/

theorem internE_eq (st : Store) (v : NodeE) : st.internE2 v = st.intern2 (.e v) := rfl
theorem internL_eq (st : Store) (v : NodeL) : st.internL2 v = st.intern2 (.l v) := rfl
theorem internLs_eq (st : Store) (us : List Handle) : st.internLs2 us = st.intern2 (.ls us) := rfl
theorem internN_eq (st : Store) (v : NodeN) : st.internN2 v = st.intern2 (.n v) := rfl
theorem mkBVar_eq (st : Store) (i : Nat) : st.mkBVar2 i = st.internE2 (.bvar i) := rfl
theorem mkSort_eq (st : Store) (u : Handle) : st.mkSort2 u = st.internE2 (.sort u) := rfl
theorem mkConst_eq (st : Store) (n us : Handle) : st.mkConst2 n us = st.internE2 (.const n us) := rfl
theorem mkApp_eq (st : Store) (f a : Handle) : st.mkApp2 f a = st.internE2 (.app f a) := rfl
theorem mkLam_eq (st : Store) (ty b : Handle) : st.mkLam2 ty b = st.internE2 (.lam ty b) := rfl
theorem mkForallE_eq (st : Store) (ty b : Handle) : st.mkForallE2 ty b = st.internE2 (.forallE ty b) := rfl
theorem mkLetE_eq (st : Store) (ty v b : Handle) : st.mkLetE2 ty v b = st.internE2 (.letE ty v b) := rfl
theorem mkNatLit_eq (st : Store) (v : Nat) : st.mkNatLit2 v = st.internE2 (.natLit v) := rfl
theorem mkStrLit_eq (st : Store) (x : Handle) : st.mkStrLit2 x = st.internE2 (.strLit x) := rfl
theorem mkByteLit_eq (st : Store) (x : Handle) : st.mkByteLit2 x = st.internE2 (.strLit (x + byteMark)) := rfl
theorem mkProj_eq (st : Store) (sn : Handle) (i : Nat) (e : Handle) :
    st.mkProj2 sn i e = st.internE2 (.proj sn i e) := rfl
theorem mkLZero_eq (st : Store) : st.mkLZero2 = st.internL2 .zero := rfl
theorem mkLSucc_eq (st : Store) (u : Handle) : st.mkLSucc2 u = st.internL2 (.succ u) := rfl
theorem mkLMax_eq (st : Store) (u v : Handle) : st.mkLMax2 u v = st.internL2 (.max u v) := rfl
theorem mkLIMax_eq (st : Store) (u v : Handle) : st.mkLIMax2 u v = st.internL2 (.imax u v) := rfl
theorem mkLParam_eq (st : Store) (n : Handle) : st.mkLParam2 n = st.internL2 (.param n) := rfl
theorem mkNAnon_eq (st : Store) : st.mkNAnon2 = st.internN2 .anonymous := rfl
theorem mkNStr_eq (st : Store) (p x : Handle) : st.mkNStr2 p x = st.internN2 (.str p x) := rfl
theorem mkNNum_eq (st : Store) (p : Handle) (k : Nat) : st.mkNNum2 p k = st.internN2 (.num p k) := rfl

/-! ## Hits: interning what already decodes changes nothing -/

theorem internS_hit {st : Store} (hw : st.WF) {x : String} {h : Handle} (hd : st.decodeS h = some x) :
    st.internS2 x = some (h, st) :=
  intern_hit hw (node?_of_viewS hd)

theorem internB_hit {st : Store} (hw : st.WF) {b : ByteArray} {h : Handle} (hd : st.decodeB h = some b) :
    st.internB2 b = some (h, st) :=
  intern_hit hw (node?_of_viewB hw hd)

theorem internNameT_hit {st : Store} (hw : st.WF) :
    ∀ (n : Name) {h : Handle}, st.decodeN h = some n → internNameTF2 st n = some (h, st)
  | .anonymous, h, hd => by
    have hv := decodeN_inv hd
    simp only [internNameTF2, mkNAnon_eq, internN_eq]
    exact intern_hit hw (node?_of_viewN hv)
  | .str p s, h, hd => by
    obtain ⟨ph, xh, hv, -, -, hp, hx⟩ := decodeN_inv hd
    simp only [internNameTF2, internNameT_hit hw p hp, obind_some, internS_hit hw hx, mkNStr_eq, internN_eq]
    exact intern_hit hw (node?_of_viewN hv)
  | .num p k, h, hd => by
    obtain ⟨ph, hv, -, hp⟩ := decodeN_inv hd
    simp only [internNameTF2, internNameT_hit hw p hp, obind_some, mkNNum_eq, internN_eq]
    exact intern_hit hw (node?_of_viewN hv)

theorem internNames_hit {st : Store} (hw : st.WF) :
    ∀ {hs : List Handle} {ns : List Name}, st.decNs hs = some ns → internListT internNameTF2 st ns = some (hs, st)
  | [], ns, hd => by
    have : ns = [] := mapM_nil_some.mp hd
    subst this
    rfl
  | x :: hs, ns, hd => by
    obtain ⟨b, bs, hx, hl, rfl⟩ := mapM_cons_some.mp hd
    have ih := internNames_hit hw (hs := hs) (ns := bs) hl
    simp only [internListT, internNameT_hit hw b hx, obind_some, ih, Option.pure_def]

theorem internLevelT_hit {st : Store} (hw : st.WF) :
    ∀ (u : Level) {h : Handle}, st.decodeL h = some u → internLevelTF2 st u = some (h, st)
  | .zero, h, hd => by
    have hv := decodeL_inv hd
    simp only [internLevelTF2, mkLZero_eq, internL_eq]
    exact intern_hit hw (node?_of_viewL hv)
  | .succ u, h, hd => by
    obtain ⟨a, hv, -, ha⟩ := decodeL_inv hd
    simp only [internLevelTF2, internLevelT_hit hw u ha, obind_some, mkLSucc_eq, internL_eq]
    exact intern_hit hw (node?_of_viewL hv)
  | .max u v, h, hd => by
    obtain ⟨a, b, hv, -, -, ha, hb⟩ := decodeL_inv hd
    simp only [internLevelTF2, internLevelT_hit hw u ha, internLevelT_hit hw v hb, obind_some, mkLMax_eq,
      internL_eq]
    exact intern_hit hw (node?_of_viewL hv)
  | .imax u v, h, hd => by
    obtain ⟨a, b, hv, -, -, ha, hb⟩ := decodeL_inv hd
    simp only [internLevelTF2, internLevelT_hit hw u ha, internLevelT_hit hw v hb, obind_some, mkLIMax_eq,
      internL_eq]
    exact intern_hit hw (node?_of_viewL hv)
  | .param n, h, hd => by
    obtain ⟨nh, hv, -, hn⟩ := decodeL_inv hd
    simp only [internLevelTF2, internNameT_hit hw n hn, obind_some, mkLParam_eq, internL_eq]
    exact intern_hit hw (node?_of_viewL hv)

theorem internLevels_hit {st : Store} (hw : st.WF) :
    ∀ {hs : List Handle} {us : List Level}, st.decodeLList hs = some us →
      internListT internLevelTF2 st us = some (hs, st)
  | [], us, hd => by
    simp only [Store.decodeLList, Option.some.injEq] at hd
    subst hd
    rfl
  | x :: hs, us, hd => by
    simp only [Store.decodeLList] at hd
    obtain ⟨b, bs, hx, hl, rfl⟩ := opt2_eq_some.mp hd
    simp only [internListT, internLevelT_hit hw b hx, obind_some, internLevels_hit hw hl, Option.pure_def]

theorem internLsT_hit {st : Store} (hw : st.WF) {us : List Level} {h : Handle}
    (hd : st.decodeLs h = some us) : internLsTF2 st us = some (h, st) := by
  obtain ⟨hs, hv, -, hl⟩ := decodeLs_inv hd
  simp only [internLsTF2, internLevels_hit hw hl, obind_some, internLs_eq]
  exact intern_hit hw (node?_of_viewLs hv)

theorem internExprT_hit {st : Store} (hw : st.WF) :
    ∀ (e : Expr) {h : Handle}, ConLecheX86.Prove.Env.QuotAt.noFV e = true → st.decodeE h = some e → internExprTF2 st e = some (h, st)
  | .bvar i, h, _, hd => by
    have hv := decodeE_bvar_inv hd
    simp only [internExprTF2, mkBVar_eq, internE_eq]
    exact intern_hit hw (node?_of_viewE hv)
  | .fvar _ _, _, hf, _ => nomatch hf
  | .sort u, h, _, hd => by
    obtain ⟨uh, hv, -, hu⟩ := decodeE_sort_inv hd
    simp only [internExprTF2, internLevelT_hit hw u hu, obind_some, mkSort_eq, internE_eq]
    exact intern_hit hw (node?_of_viewE hv)
  | .const n us, h, _, hd => by
    obtain ⟨nh, ush, hv, -, -, hn, hus⟩ := decodeE_const_inv hd
    simp only [internExprTF2, internNameT_hit hw n hn, internLsT_hit hw hus, obind_some, mkConst_eq, internE_eq]
    exact intern_hit hw (node?_of_viewE hv)
  | .app f y, h, hf, hd => by
    obtain ⟨hf1, hf2⟩ := Bool.and_eq_true_iff.1 hf
    obtain ⟨a, b, hv, -, -, ha, hb⟩ := decodeE_app_inv hd
    simp only [internExprTF2, internExprT_hit hw f hf1 ha, internExprT_hit hw y hf2 hb, obind_some, mkApp_eq, internE_eq]
    exact intern_hit hw (node?_of_viewE hv)
  | .lam t y, h, hf, hd => by
    obtain ⟨hf1, hf2⟩ := Bool.and_eq_true_iff.1 hf
    obtain ⟨a, b, hv, -, -, ha, hb⟩ := decodeE_lam_inv hd
    simp only [internExprTF2, internExprT_hit hw t hf1 ha, internExprT_hit hw y hf2 hb, obind_some, mkLam_eq, internE_eq]
    exact intern_hit hw (node?_of_viewE hv)
  | .forallE t y, h, hf, hd => by
    obtain ⟨hf1, hf2⟩ := Bool.and_eq_true_iff.1 hf
    obtain ⟨a, b, hv, -, -, ha, hb⟩ := decodeE_forallE_inv hd
    simp only [internExprTF2, internExprT_hit hw t hf1 ha, internExprT_hit hw y hf2 hb, obind_some, mkForallE_eq,
      internE_eq]
    exact intern_hit hw (node?_of_viewE hv)
  | .letE t y z, h, hf, hd => by
    obtain ⟨hf1, hf23⟩ := Bool.and_eq_true_iff.1 hf
    obtain ⟨hf2, hf3⟩ := Bool.and_eq_true_iff.1 hf23
    obtain ⟨a, b, c, hv, -, -, -, ha, hb, hc⟩ := decodeE_letE_inv hd
    simp only [internExprTF2, internExprT_hit hw t hf1 ha, internExprT_hit hw y hf2 hb, internExprT_hit hw z hf3 hc,
      obind_some, mkLetE_eq, internE_eq]
    exact intern_hit hw (node?_of_viewE hv)
  | .lit (.natVal v), h, _, hd => by
    have hv := decodeE_natLit_inv hd
    simp only [internExprTF2, mkNatLit_eq, internE_eq]
    exact intern_hit hw (node?_of_viewE hv)
  | .lit (.strVal s), h, _, hd => by
    obtain ⟨sh, hv, -, hs⟩ := decodeE_strLit_inv hd
    simp only [internExprTF2, internS_hit hw hs, obind_some, mkStrLit_eq, internE_eq]
    exact intern_hit hw (node?_of_viewE hv)
  | .lit (.byteArrayVal s), h, _, hd => by
    obtain ⟨w, hv, hm, -, hs⟩ := decodeE_byteLit_inv hd
    obtain ⟨sh, rfl⟩ : ∃ sh, w = sh + byteMark := ⟨w - byteMark, (Nat.sub_add_cancel hm).symm⟩
    rw [litKid_of_le hm, Nat.add_sub_cancel] at hs
    simp only [internExprTF2, internB_hit hw hs, obind_some, mkByteLit_eq, internE_eq]
    exact intern_hit hw (node?_of_viewE hv)
  | .proj n i e, h, hf, hd => by
    obtain ⟨nh, eh, hv, -, -, hn, he⟩ := decodeE_proj_inv hd
    simp only [internExprTF2, internNameT_hit hw n hn, internExprT_hit hw e hf he, obind_some, mkProj_eq,
      internE_eq]
    exact intern_hit hw (node?_of_viewE hv)

/-- A constant value whose three parts already decode is interned as a hit. -/
theorem internCVT_hit {st : Store} (hw : st.WF) {c : CValH} {v : ConstantVal}
    (hn : st.decodeN c.name = some v.name) (hps : st.decNs c.lps = some v.levelParams)
    (hf : ConLecheX86.Prove.Env.QuotAt.noFV v.type = true) (ht : st.decodeE c.type = some v.type) : internCVTF2 st v = some (c, st) := by
  obtain ⟨n, ps, t⟩ := c
  simp only [internCVTF2, internNameT_hit hw _ hn, obind_some, internNames_hit hw hps, internExprT_hit hw _ hf ht,
    Option.pure_def]

theorem internCapsT_empty (st : Store) :
    internCapsTF2 st {} = some (ConLecheX86.Prove.Env.QuotAt.quotCapsH, st) := rfl

/-! ## `quotAtHF2` in the text's form -/

theorem quotAtH_ctor {st : Store} {wk : Wk} {cv : CValH} (hw : st.WF) (hwk : WkOK st wk)
    (hhit : quotPinHitH st .ctor cv = some true) :
    quotAtHF2 st .ctor cv = some (.ctorInfo cv 2 1 (wk.get .quotName), st) := by
  obtain ⟨b, ps, hb, hps, hn, ht⟩ := ConLecheX86.Prove.Env.QuotAt.hit_parts hw hhit
  have hcv : internCVTF2 st ((quotPinOf b .ctor).toConstantVal.atLps ps) = some (cv, st) :=
    internCVT_hit hw hn hps (by cases b <;> rfl) ht
  have hT : internNameTF2 st quotName = some (wk.get .quotName, st) :=
    internNameT_hit hw _ (hwk .quotName)
  unfold quotAtHF2
  rw [hb, obind_some, hps, obind_some, ConLecheX86.Prove.Env.QuotAt.ctor_shape]
  simp only [internCITF2, hcv, obind_some, hT, Option.pure_def]

theorem quotAtH_sound {st : Store} {cv : CValH} (hw : st.WF) (hhit : quotPinHitH st .sound cv = some true) :
    quotAtHF2 st .sound cv = some (.axiomInfo cv, st) := by
  obtain ⟨b, ps, hb, hps, hn, ht⟩ := ConLecheX86.Prove.Env.QuotAt.hit_parts hw hhit
  have hcv : internCVTF2 st ((quotPinOf b .sound).toConstantVal.atLps ps) = some (cv, st) :=
    internCVT_hit hw hn hps (by cases b <;> rfl) ht
  unfold quotAtHF2
  rw [hb, obind_some, hps, obind_some, ConLecheX86.Prove.Env.QuotAt.sound_shape]
  simp only [internCITF2, hcv, obind_some, Option.pure_def]

theorem quotAtH_type {st : Store} {cv : CValH} (hw : st.WF) (hhit : quotPinHitH st .type cv = some true) :
    quotAtHF2 st .type cv = some (.indInfo cv ConLecheX86.Prove.Env.QuotAt.quotCapsH, st) := by
  obtain ⟨b, ps, hb, hps, hn, ht⟩ := ConLecheX86.Prove.Env.QuotAt.hit_parts hw hhit
  have hcv : internCVTF2 st ((quotPinOf b .type).toConstantVal.atLps ps) = some (cv, st) :=
    internCVT_hit hw hn hps (by cases b <;> rfl) ht
  unfold quotAtHF2
  rw [hb, obind_some, hps, obind_some, ConLecheX86.Prove.Env.QuotAt.type_shape]
  simp only [internCITF2, hcv, obind_some, internCapsT_empty, Option.pure_def]

/-! ## The eliminators: the rule's binders are the type's first binders -/

/-- **Interning a lam spine whose domains already decode**: the domains are hits (all at the same store,
before the body), then the body is interned, then the lams are made innermost first. -/
theorem internExprT_lams {st : Store} (hw : st.WF) {inner : Expr} :
    ∀ {ds : List Handle} {Ds : List Expr}, Ds.all ConLecheX86.Prove.Env.QuotAt.noFV = true → ConLecheX86.Prove.Env.QuotAt.DecAll st ds Ds →
      internExprTF2 st (ConLecheX86.Prove.Env.QuotAt.lamsE Ds inner) =
        (internExprTF2 st inner).bind (fun p => lamsM p.2 ds p.1)
  | [], [], _, _ => by
    simp only [ConLecheX86.Prove.Env.QuotAt.lamsE]
    cases internExprTF2 st inner <;> rfl
  | d :: ds, D :: Ds, hf, ⟨hd, hrest⟩ => by
    obtain ⟨hf1, hf2⟩ := Bool.and_eq_true_iff.1 (List.all_cons ▸ hf)
    simp only [ConLecheX86.Prove.Env.QuotAt.lamsE, internExprTF2, internExprT_hit hw D hf1 hd, obind_some]
    rw [internExprT_lams hw hf2 hrest]
    cases internExprTF2 st inner with
    | none => rfl
    | some p =>
      obtain ⟨x, s⟩ := p
      simp only [Option.bind_some, lamsM]

/-- **The eliminator record, generic in the pin**: the value is a hit, the rule's name is a hit at the
well-known `Quot.mk`, its level `param n0` is the name hit `p0` made into a level (the text's
`st_mk_lparam`), its rhs is a lam spine over domain hits around the text's inner `lam`. -/
theorem rec_part {st : Store} {wk : Wk} (hw : st.WF) (hwk : WkOK st wk) {cv : CValH} {v : ConstantVal}
    (hcv : internCVTF2 st v = some (cv, st))
    {n0 : Name} {p0 : Handle} (hn0 : st.decodeN p0 = some n0) {Ds : List Expr} {ds : List Handle}
    (hfv : Ds.all ConLecheX86.Prove.Env.QuotAt.noFV = true) (hdoms : ConLecheX86.Prove.Env.QuotAt.DecAll st ds Ds) (n : Nat) :
    internCITF2 st (.recInfo v n n false
        [⟨quotMkName, 1, .levels [.param n0],
          ConLecheX86.Prove.Env.QuotAt.lamsE Ds (.lam (.bvar (n - 1)) (.app (.bvar (n - 3)) (.bvar 0)))⟩]) =
      (quotRuleM st p0 n ds).map
        (fun r => (CInfoH.recInfo cv n n false [⟨wk.get .quotMkName, 1, .levels [r.1], r.2.1⟩], r.2.2)) := by
  simp only [internCITF2, hcv, obind_some, internListT, internRuleTF2,
    internNameT_hit hw quotMkName (hwk .quotMkName), internFireTF2, internLevelTF2, internNameT_hit hw _ hn0]
  unfold quotRuleM
  cases hlp : st.mkLParam2 p0 with
  | none => simp
  | some q =>
    obtain ⟨lp, st1⟩ := q
    obtain ⟨w1, x1, -⟩ := mkLParam2_spec hw hn0 hlp
    have hdoms1 : ConLecheX86.Prove.Env.QuotAt.DecAll st1 ds Ds :=
      ConLecheX86.Prove.Env.QuotAt.DecAll.ext x1 hdoms
    simp only [obind_some, Option.pure_def]
    rw [internExprT_lams w1 hfv hdoms1]
    simp only [internExprTF2]
    rcases h1 : st1.mkBVar2 (n - 1) with _ | ⟨b1, s2⟩
    · simp
    rcases h2 : s2.mkBVar2 (n - 3) with _ | ⟨b3, s3⟩
    · simp [h2]
    rcases h3 : s3.mkBVar2 0 with _ | ⟨b0, s4⟩
    · simp [h2, h3]
    rcases h4 : s4.mkApp2 b3 b0 with _ | ⟨ap, s5⟩
    · simp [h2, h3, h4]
    rcases h5 : s5.mkLam2 b1 ap with _ | ⟨l, s6⟩
    · simp [h2, h3, h4, h5]
    rcases h6 : lamsM s6 ds l with _ | ⟨r, s7⟩
    · simp [h2, h3, h4, h5, h6]
    simp [h2, h3, h4, h5, h6]

theorem quotAtH_rec {st : Store} {wk : Wk} {cv : CValH} {k : QuotKind} (hw : st.WF) (hwk : WkOK st wk)
    (hk : k = .lift ∨ k = .ind) (hhit : quotPinHitH st k cv = some true)
    {ds : List Handle}
    (hds : ConLecheX86.Prove.Env.QuotAt.spineDoms st (ConLecheX86.Prove.Env.QuotAt.recN k) cv.type = some ds)
    {p0 : Handle} (hp0 : cv.lps.head? = some p0) :
    quotAtHF2 st k cv =
      (quotRuleM st p0 (ConLecheX86.Prove.Env.QuotAt.recN k) ds).map
        (fun r => (ConLecheX86.Prove.Env.QuotAt.recCI k cv (wk.get .quotMkName) r.1 r.2.1, r.2.2)) := by
  obtain ⟨b, ps, hb, hps, hn, ht⟩ := ConLecheX86.Prove.Env.QuotAt.hit_parts hw hhit
  obtain ⟨rest, hlps⟩ : ∃ rest, cv.lps = p0 :: rest := by
    cases h : cv.lps with
    | nil => rw [h] at hp0; cases hp0
    | cons x xs => rw [h] at hp0; cases hp0; exact ⟨xs, rfl⟩
  have hps2 : st.decNs (p0 :: rest) = some ps := by rw [← hlps]; exact hps
  obtain ⟨n0, ns, hn0, -, rfl⟩ := mapM_cons_some.mp hps2
  have hcv : internCVTF2 st ((quotPinOf b k).toConstantVal.atLps (n0 :: ns)) = some (cv, st) :=
    internCVT_hit hw hn hps (by rcases hk with rfl | rfl <;> cases b <;> rfl) ht
  unfold quotAtHF2
  rw [hb, obind_some, hps, obind_some]
  rcases hk with rfl | rfl
  · obtain ⟨hty, hshape⟩ := ConLecheX86.Prove.Env.QuotAt.lift_shape (n0 :: ns)
    rw [ConLecheX86.Prove.Env.QuotAt.lift_pin] at hcv ht ⊢
    rw [hshape, ConLecheX86.Prove.Env.QuotAt.subst_u_lift]
    rw [hty] at ht
    exact rec_part hw hwk hcv hn0 rfl (ConLecheX86.Prove.Env.QuotAt.spineDoms_dec ht hds) 5
  · obtain ⟨hty, hshape⟩ := ConLecheX86.Prove.Env.QuotAt.ind_shape (n0 :: ns)
    rw [ConLecheX86.Prove.Env.QuotAt.ind_pin] at hcv ht ⊢
    rw [hshape, ConLecheX86.Prove.Env.QuotAt.subst_u_ind]
    rw [hty] at ht
    exact rec_part hw hwk hcv hn0 rfl (ConLecheX86.Prove.Env.QuotAt.spineDoms_dec ht hds) 4

/-! ## The four facts the regions of `env_install_quot` take -/

theorem quotCtorFact : ConLecheX86.F2.Prove.Env.InstallQuot.QuotCtorFact := by
  intro st img wk cv hok hwk hhit
  exact quotAtH_ctor hok.wf hwk hhit

theorem quotSoundFact : ConLecheX86.F2.Prove.Env.InstallQuot.QuotSoundFact := by
  intro st img cv hok hhit
  exact quotAtH_sound hok.wf hhit

theorem quotTypeFact : ConLecheX86.F2.Prove.Env.InstallQuot.QuotTypeFact := by
  intro st img cv hok hhit
  exact quotAtH_type hok.wf hhit

theorem quotRecFact : ConLecheX86.F2.Prove.Env.InstallQuot.QuotRecFact := by
  intro st img wk cv k hok hwk hk hhit ds hds p0 hp0
  exact quotAtH_rec hok.wf hwk hk hhit hds hp0

end ConLecheX86.F2.Prove.Env.QuotAt
