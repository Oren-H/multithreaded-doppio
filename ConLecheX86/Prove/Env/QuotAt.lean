import ConLecheX86.M4a.PinnedLink

open ConLeche ConLecheX86.Model ConLecheX86.Link

namespace ConLecheX86.Prove.Env.QuotAt

/-! ## Hits: interning what already decodes changes nothing -/

/-- The term holds no free variable: `internExprT`, the intern of the pinned terms, gives no answer at one. -/
def noFV : Expr → Bool
  | .fvar _ _ => false
  | .app f a => noFV f && noFV a
  | .lam t b => noFV t && noFV b
  | .forallE t b => noFV t && noFV b
  | .letE t v b => noFV t && (noFV v && noFV b)
  | .proj _ _ e => noFV e
  | _ => true

/-! ## The text's form -/

/-- The first `n` forallE domains of the term at `h` (what the text's loop `env_install_quot__dom` reads). -/
def spineDoms (st : Store) : Nat → Handle → Option (List Handle)
  | 0, _ => some []
  | n + 1, h =>
    match st.viewE? h with
    | some (.forallE d b) => (spineDoms st n b).map (d :: ·)
    | _ => none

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

/-! ## `quotAtH` in the text's form -/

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

end ConLecheX86.Prove.Env.QuotAt
