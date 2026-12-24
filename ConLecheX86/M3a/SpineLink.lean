module

public import ConLecheX86.M3a.Spine
public import ConLecheX86.M3a.Inst1Link
public import ConLecheX86.M3a.WalkGrowLink
public import ConLeche.Verify.Cached.OpsC
public import ConLeche.Verify.InstList
public import ConLeche.Cached.CoreC
public import ConLeche.Verify.Cached.GuardsC

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-! ## Lists of expression handles -/

theorem decodeEList_ext {st st' : Store} (hx : Ext st st') :
    ∀ {hs : List Handle} {Es : List Expr}, st.decodeEList hs = some Es →
      st'.decodeEList hs = some Es
  | [], _, hd => hd
  | h :: hs, Es, hd => by
    unfold decodeEList at hd ⊢
    obtain ⟨a, b, ha, hb, rfl⟩ := opt2_eq_some.1 hd
    exact opt2_eq_some.2 ⟨a, b, decodeE_ext hx ha, decodeEList_ext hx hb, rfl⟩

theorem decodeEList_length {st : Store} :
    ∀ {hs : List Handle} {Es : List Expr}, st.decodeEList hs = some Es → Es.length = hs.length
  | [], Es, hd => by simp only [decodeEList, Option.some.injEq] at hd; subst hd; rfl
  | h :: hs, Es, hd => by
    unfold decodeEList at hd
    obtain ⟨a, b, _, hb, rfl⟩ := opt2_eq_some.1 hd
    simp only [List.length_cons, decodeEList_length hb]

theorem decodeEList_append {st : Store} :
    ∀ {l₁ l₂ : List Handle} {E₁ E₂ : List Expr}, st.decodeEList l₁ = some E₁ →
      st.decodeEList l₂ = some E₂ → st.decodeEList (l₁ ++ l₂) = some (E₁ ++ E₂)
  | [], l₂, E₁, E₂, h₁, h₂ => by
    simp only [decodeEList, Option.some.injEq] at h₁; subst h₁; simpa using h₂
  | x :: l₁, l₂, E₁, E₂, h₁, h₂ => by
    unfold decodeEList at h₁
    obtain ⟨X, E₁', hx, h₁', rfl⟩ := opt2_eq_some.1 h₁
    simp only [List.cons_append, decodeEList]
    exact opt2_eq_some.2 ⟨X, _, hx, decodeEList_append h₁' h₂, rfl⟩

theorem decodeEList_reverse {st : Store} :
    ∀ {l : List Handle} {Es : List Expr}, st.decodeEList l = some Es →
      st.decodeEList l.reverse = some Es.reverse
  | [], Es, h => by simp only [decodeEList, Option.some.injEq] at h; subst h; rfl
  | x :: l, Es, h => by
    unfold decodeEList at h
    obtain ⟨X, Es', hx, h', rfl⟩ := opt2_eq_some.1 h
    simp only [List.reverse_cons]
    exact decodeEList_append (decodeEList_reverse h') (by simp [decodeEList, hx, opt2])

/-! ## A node's coarse kind (what the readers branch on) -/

/-- The kind of an expression node (`natLit` and `strLit` share one). -/
def nodeTag : NodeE → Nat
  | .bvar _ => 0 | .fvar .. => 1 | .sort _ => 2 | .const .. => 3 | .app .. => 4 | .lam .. => 5
  | .forallE .. => 6 | .letE .. => 7 | .natLit _ => 8 | .strLit _ => 8 | .proj .. => 10

/-- The kind of a term (literals share one). -/
def exprTag : Expr → Nat
  | .bvar _ => 0 | .fvar .. => 1 | .sort _ => 2 | .const .. => 3 | .app .. => 4 | .lam .. => 5
  | .forallE .. => 6 | .letE .. => 7 | .lit _ => 8 | .proj .. => 10

/-- A decoding handle has a view of the same kind. -/
theorem viewE_tag {st : Store} {h : Handle} {E : Expr} (hd : st.decodeE h = some E) :
    ∃ v, st.viewE? h = some v ∧ nodeTag v = exprTag E := by
  cases E with
  | bvar i => exact ⟨_, decodeE_bvar_inv hd, rfl⟩
  | fvar idx T => obtain ⟨_, _, -, hv, _⟩ := decodeE_fvar_inv hd; exact ⟨_, hv, rfl⟩
  | sort u => obtain ⟨_, hv, _⟩ := decodeE_sort_inv hd; exact ⟨_, hv, rfl⟩
  | const n us => obtain ⟨_, _, hv, _⟩ := decodeE_const_inv hd; exact ⟨_, hv, rfl⟩
  | app F A => obtain ⟨_, _, hv, _⟩ := decodeE_app_inv hd; exact ⟨_, hv, rfl⟩
  | lam T B => obtain ⟨_, _, hv, _⟩ := decodeE_lam_inv hd; exact ⟨_, hv, rfl⟩
  | forallE T B => obtain ⟨_, _, hv, _⟩ := decodeE_forallE_inv hd; exact ⟨_, hv, rfl⟩
  | letE T V B => obtain ⟨_, _, _, hv, _⟩ := decodeE_letE_inv hd; exact ⟨_, hv, rfl⟩
  | lit l =>
    cases l with
    | natVal v => exact ⟨_, decodeE_natLit_inv hd, rfl⟩
    | strVal x => obtain ⟨_, hv, _⟩ := decodeE_strLit_inv hd; exact ⟨_, hv, rfl⟩
    | byteArrayVal x => obtain ⟨_, hv, -⟩ := decodeE_byteLit_inv hd; exact ⟨_, hv, rfl⟩
  | proj n i e => obtain ⟨_, _, hv, _⟩ := decodeE_proj_inv hd; exact ⟨_, hv, rfl⟩

/-- An option relation: both `none`, or both `some` and related. -/
def OptRel {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

/-! ## Readers -/

/-- **`getAppFnS` is `Expr.getAppFn`** (never gives up on a decoding handle). -/
theorem getAppFnS_spec {st : Store} :
    ∀ {E : Expr} {h : Handle}, st.decodeE h = some E →
    ∃ r, getAppFnS st h = some r ∧ st.decodeE r = some E.getAppFn := by
  intro E
  induction E with
  | app F A ihf _ =>
    intro h hd
    obtain ⟨f, a, hv, hlf, _, hf, _⟩ := decodeE_app_inv hd
    obtain ⟨r, hr, hdr⟩ := ihf hf
    refine ⟨r, ?_, by simpa [Expr.getAppFn] using hdr⟩
    rw [getAppFnS]; simp only [hv, dif_pos hlf, hr]
  | _ =>
    intro h hd
    obtain ⟨v, hv, ht⟩ := viewE_tag hd
    refine ⟨h, ?_, by simpa [Expr.getAppFn] using hd⟩
    rw [getAppFnS, hv]
    cases v <;> simp_all [nodeTag, exprTag]

/-- **`getAppArgsAccS` is `Expr.getAppArgsAccC`.** -/
theorem getAppArgsAccS_spec {st : Store} :
    ∀ {E : Expr} {h : Handle} {acc : List Handle} {Acc : List Expr},
    st.decodeE h = some E → st.decodeEList acc = some Acc →
    ∃ hs, getAppArgsAccS st h acc = some hs ∧ st.decodeEList hs = some (Expr.getAppArgsAccC E Acc) := by
  intro E
  induction E with
  | app F A ihf _ =>
    intro h acc Acc hd hacc
    obtain ⟨f, a, hv, hlf, _, hf, ha⟩ := decodeE_app_inv hd
    have hacc' : st.decodeEList (a :: acc) = some (A :: Acc) := by
      simp [decodeEList, ha, hacc, opt2]
    obtain ⟨hs, hr, hdr⟩ := ihf hf hacc'
    refine ⟨hs, ?_, by simpa [Expr.getAppArgsAccC] using hdr⟩
    rw [getAppArgsAccS]; simp only [hv, dif_pos hlf, hr]
  | _ =>
    intro h acc Acc hd hacc
    obtain ⟨v, hv, ht⟩ := viewE_tag hd
    refine ⟨acc, ?_, by simpa [Expr.getAppArgsAccC] using hacc⟩
    rw [getAppArgsAccS, hv]
    cases v <;> simp_all [nodeTag, exprTag]

/-- **`getAppArgsS` is `Expr.getAppArgsC`** (= `Expr.getAppArgs`, `getAppArgsC_spec`). -/
theorem getAppArgsS_spec {st : Store} {E : Expr} {h : Handle} (hd : st.decodeE h = some E) :
    ∃ hs, getAppArgsS st h = some hs ∧ st.decodeEList hs = some (Expr.getAppArgsC E) :=
  getAppArgsAccS_spec hd rfl

/-- **`getAppNumArgsS` is the core's `iotaNumArgs`.** -/
theorem getAppNumArgsS_spec {st : Store} :
    ∀ {E : Expr} {h : Handle} (n : Nat), st.decodeE h = some E →
    getAppNumArgsS st h n = some (Cached.iotaNumArgs E n) := by
  intro E
  induction E with
  | app F A ihf _ =>
    intro h n hd
    obtain ⟨f, a, hv, hlf, _, hf, _⟩ := decodeE_app_inv hd
    rw [getAppNumArgsS]; simp only [hv, dif_pos hlf, ihf (n + 1) hf, Cached.iotaNumArgs]
  | _ =>
    intro h n hd
    obtain ⟨v, hv, ht⟩ := viewE_tag hd
    rw [getAppNumArgsS, hv]
    cases v <;> simp_all [nodeTag, exprTag, Cached.iotaNumArgs]

/-- **`headIsProjS` is `Expr.headIsProj`.** -/
theorem headIsProjS_spec {st : Store} {E : Expr} {h : Handle} (hd : st.decodeE h = some E) :
    headIsProjS st h = some E.headIsProj := by
  obtain ⟨r, hr, hdr⟩ := getAppFnS_spec hd
  obtain ⟨v, hv, ht⟩ := viewE_tag hdr
  unfold headIsProjS Expr.headIsProj
  rw [hr]
  simp only [hv]
  generalize E.getAppFn = G at ht
  cases v <;> cases G <;> simp_all [nodeTag, exprTag]

/-- **`peelPisSt` is `Expr.peelPis`.** -/
theorem peelPisSt_spec {st : Store} :
    ∀ (k : Nat) {h : Handle} {E : Expr}, st.decodeE h = some E →
    OptRel (fun r R => st.decodeE r = some R) (peelPisSt st k h) (Expr.peelPis k E)
  | 0, h, E, hd => by simpa [peelPisSt, Expr.peelPis, OptRel] using hd
  | k + 1, h, E, hd => by
    obtain ⟨v, hv, ht⟩ := viewE_tag hd
    by_cases hE : exprTag E = 6
    · cases E <;> simp only [exprTag] at hE <;> try omega
      rename_i T B
      obtain ⟨ty, b, hv', _, _, _, hb⟩ := decodeE_forallE_inv hd
      simp only [peelPisSt, hv', Expr.peelPis]
      exact peelPisSt_spec k hb
    · have hpe : Expr.peelPis (k + 1) E = none := by
        cases E <;> simp_all [exprTag, Expr.peelPis]
      rw [hpe]
      simp only [peelPisSt, hv]
      cases v <;> simp_all [nodeTag, OptRel]

/-- The two children pairs of `binderPair?`, decoded. -/
def QuadDec (st : Store) : Handle × Handle × Handle × Handle → Expr × Expr × Expr × Expr → Prop
  | (t₁, b₁, t₂, b₂), (T₁, B₁, T₂, B₂) =>
    st.decodeE t₁ = some T₁ ∧ st.decodeE b₁ = some B₁ ∧ st.decodeE t₂ = some T₂ ∧
      st.decodeE b₂ = some B₂

theorem binderPairS_none {st : Store} {lam : Bool} {a b : Handle} {va vb : NodeE}
    (hva : st.viewE? a = some va) (hvb : st.viewE? b = some vb)
    (hn : ¬ (nodeTag va = (if lam then 5 else 6) ∧ nodeTag vb = (if lam then 5 else 6))) :
    binderPairS st lam a b = none := by
  unfold binderPairS
  rw [hva, hvb]
  cases lam <;> cases va <;> cases vb <;> simp_all [nodeTag]

theorem binderPair?_none {lam : Bool} {A B : Expr}
    (hn : ¬ (exprTag A = (if lam then 5 else 6) ∧ exprTag B = (if lam then 5 else 6))) :
    Expr.binderPair? lam A B = none := by
  cases lam <;> cases A <;> cases B <;> simp_all [exprTag, Expr.binderPair?]

/-- **`binderPairS` is `Expr.binderPair?`** (on decoded children). -/
theorem binderPairS_spec {st : Store} {lam : Bool} {a b : Handle} {A B : Expr}
    (ha : st.decodeE a = some A) (hb : st.decodeE b = some B) :
    OptRel (QuadDec st) (binderPairS st lam a b) (Expr.binderPair? lam A B) := by
  obtain ⟨va, hva, hta⟩ := viewE_tag ha
  obtain ⟨vb, hvb, htb⟩ := viewE_tag hb
  by_cases hk : exprTag A = (if lam then 5 else 6) ∧ exprTag B = (if lam then 5 else 6)
  · obtain ⟨hkA, hkB⟩ := hk
    cases lam
    · simp only [Bool.false_eq_true, if_false] at hkA hkB
      cases A <;> simp only [exprTag] at hkA <;> try omega
      cases B <;> simp only [exprTag] at hkB <;> try omega
      obtain ⟨t₁, b₁, hv₁, _, _, h₁, h₂⟩ := decodeE_forallE_inv ha
      obtain ⟨t₂, b₂, hv₂, _, _, h₃, h₄⟩ := decodeE_forallE_inv hb
      simp only [binderPairS, hv₁, hv₂, Expr.binderPair?, OptRel, QuadDec]
      exact ⟨h₁, h₂, h₃, h₄⟩
    · simp only [if_true] at hkA hkB
      cases A <;> simp only [exprTag] at hkA <;> try omega
      cases B <;> simp only [exprTag] at hkB <;> try omega
      obtain ⟨t₁, b₁, hv₁, _, _, h₁, h₂⟩ := decodeE_lam_inv ha
      obtain ⟨t₂, b₂, hv₂, _, _, h₃, h₄⟩ := decodeE_lam_inv hb
      simp only [binderPairS, hv₁, hv₂, Expr.binderPair?, OptRel, QuadDec]
      exact ⟨h₁, h₂, h₃, h₄⟩
  · rw [binderPair?_none hk, binderPairS_none hva hvb (by rw [hta, htb]; exact hk)]
    trivial

/-- **`isEagerReduceS` is `Expr.isEagerReduce`**, `er` the handle of the name `eagerReduce`. -/
theorem isEagerReduceS_spec {st : Store} (hwf : st.WF) {er : Handle}
    (her : st.decodeN er = some eagerReduceName) {h : Handle} {E : Expr}
    (hd : st.decodeE h = some E) : isEagerReduceS st er h = E.isEagerReduce := by
  obtain ⟨v, hv, ht⟩ := viewE_tag hd
  by_cases h1 : exprTag E = 4
  · cases E <;> simp only [exprTag] at h1 <;> try omega
    rename_i G X
    obtain ⟨g, x, hv₁, _, _, hg, _⟩ := decodeE_app_inv hd
    obtain ⟨w, hw, htw⟩ := viewE_tag hg
    by_cases h2 : exprTag G = 4
    · cases G <;> simp only [exprTag] at h2 <;> try omega
      rename_i C Y
      obtain ⟨c, y, hv₂, _, _, hc, _⟩ := decodeE_app_inv hg
      obtain ⟨z, hz, htz⟩ := viewE_tag hc
      by_cases h3 : exprTag C = 3
      · cases C <;> simp only [exprTag] at h3 <;> try omega
        rename_i n us
        obtain ⟨nh, ush, hv₃, _, _, hn, _⟩ := decodeE_const_inv hc
        simp only [isEagerReduceS, hv₁, hv₂, hv₃, Expr.isEagerReduce]
        exact (beq_decodeN hwf hn her).symm
      · have hE : (Expr.app (.app C Y) X).isEagerReduce = false := by
          cases C <;> simp_all [exprTag, Expr.isEagerReduce]
        rw [hE]
        simp only [isEagerReduceS, hv₁, hv₂, hz]
        cases z <;> simp_all [nodeTag]
    · have hE : (Expr.app G X).isEagerReduce = false := by
        cases G <;> simp_all [exprTag, Expr.isEagerReduce]
      rw [hE]
      simp only [isEagerReduceS, hv₁, hw]
      cases w <;> simp_all [nodeTag]
  · have hE : E.isEagerReduce = false := by
      cases E <;> simp_all [exprTag, Expr.isEagerReduce]
    rw [hE]
    simp only [isEagerReduceS, hv]
    cases v <;> simp_all [nodeTag]

/-! ## The leaf guard -/

/-- Decode of a leaf list (index, annotation handle): the number of a variable is read at its node. -/
def decodeLeaves (st : Store) : List (Nat × Handle) → Option (List (Nat × Expr))
  | [] => some []
  | (i, t) :: ls => opt2 (fun p Ls => p :: Ls)
      (opt2 (fun h T => (numIn st.ctx h i, T)) st.index[Node.e (.fvar i t)]? (st.decodeE t)) (decodeLeaves st ls)

theorem decodeLeaves_cons {st : Store} {i t : Nat} {ls : List (Nat × Handle)} {L : List (Nat × Expr)} (h : decodeLeaves st ((i, t) :: ls) = some L) :
    ∃ h T L', st.index[Node.e (.fvar i t)]? = some h ∧ st.decodeE t = some T ∧ decodeLeaves st ls = some L' ∧ L = (numIn st.ctx h i, T) :: L' := by
  unfold decodeLeaves at h
  obtain ⟨p, L', h1, h2, rfl⟩ := opt2_eq_some.1 h
  obtain ⟨g, T, h3, h4, rfl⟩ := opt2_eq_some.1 h1
  exact ⟨g, T, L', h3, h4, h2, rfl⟩

theorem decodeLeaves_append {st : Store} :
    ∀ {l₁ l₂ : List (Nat × Handle)} {L₁ L₂ : List (Nat × Expr)}, decodeLeaves st l₁ = some L₁ →
      decodeLeaves st l₂ = some L₂ → decodeLeaves st (l₁ ++ l₂) = some (L₁ ++ L₂)
  | [], l₂, L₁, L₂, h₁, h₂ => by
    simp only [decodeLeaves, Option.some.injEq] at h₁; subst h₁; simpa using h₂
  | (i, t) :: l₁, l₂, L₁, L₂, h₁, h₂ => by
    obtain ⟨g, T, L₁', h3, ht, h₁', rfl⟩ := decodeLeaves_cons h₁
    simp only [List.cons_append, decodeLeaves]
    exact opt2_eq_some.2 ⟨_, _, opt2_eq_some.2 ⟨g, T, h3, ht, rfl⟩, decodeLeaves_append h₁' h₂, rfl⟩

theorem fvarLeaves_of_hasFvar_false : ∀ (E : Expr), E.hasFvar = false → E.fvarLeaves = [] := by
  intro E
  induction E <;> intro h <;> simp_all [Expr.hasFvar, Expr.fvarLeaves]

/-- **`fvarLeavesS` is `Expr.fvarLeaves`** (never gives up on a well-formed store). -/
theorem fvarLeavesS_spec {st : Store} (hwf : st.WF) :
    ∀ (E : Expr) (h : Handle), st.decodeE h = some E →
    ∃ ls, fvarLeavesS st h = some ls ∧ decodeLeaves st ls = some E.fvarLeaves := by
  intro E
  induction E with
  | fvar idx T ih =>
    intro h hd
    rw [fvarLeavesS]
    split
    · rename_i hc
      have : (Expr.fvar idx T).hasFvar = false := by rw [← hasFV_spec hwf hd]; simpa using hc
      simp [Expr.hasFvar] at this
    · obtain ⟨i, ty, rfl, hv, hlt, hty⟩ := decodeE_fvar_inv hd
      obtain ⟨ls, hl, hdl⟩ := ih ty hty
      refine ⟨(i, ty) :: ls, by simp only [hv, dif_pos hlt, hl, Option.map_some], ?_⟩
      simp only [decodeLeaves, (hwf.index _ h).mpr (node?_of_viewE hv), hty, hdl, opt2, Expr.fvarLeaves]
  | app F A ihf iha =>
    intro h hd
    rw [fvarLeavesS]
    split
    · rename_i hc
      have : (Expr.app F A).hasFvar = false := by rw [← hasFV_spec hwf hd]; simpa using hc
      exact ⟨[], rfl, by rw [fvarLeaves_of_hasFvar_false _ this]; rfl⟩
    · obtain ⟨f, a, hv, hlf, hla, hf, ha⟩ := decodeE_app_inv hd
      obtain ⟨l₁, h₁, d₁⟩ := ihf f hf
      obtain ⟨l₂, h₂, d₂⟩ := iha a ha
      refine ⟨l₁ ++ l₂, by simp only [hv, dif_pos hlf, dif_pos hla, h₁, h₂, opt2], ?_⟩
      rw [decodeLeaves_append d₁ d₂]; simp [Expr.fvarLeaves]
  | lam T B iht ihb =>
    intro h hd
    rw [fvarLeavesS]
    split
    · rename_i hc
      have : (Expr.lam T B).hasFvar = false := by rw [← hasFV_spec hwf hd]; simpa using hc
      exact ⟨[], rfl, by rw [fvarLeaves_of_hasFvar_false _ this]; rfl⟩
    · obtain ⟨ty, b, hv, hlt, hlb, hty, hb⟩ := decodeE_lam_inv hd
      obtain ⟨l₁, h₁, d₁⟩ := iht ty hty
      obtain ⟨l₂, h₂, d₂⟩ := ihb b hb
      refine ⟨l₁ ++ l₂, by simp only [hv, dif_pos hlt, dif_pos hlb, h₁, h₂, opt2], ?_⟩
      rw [decodeLeaves_append d₁ d₂]; simp [Expr.fvarLeaves]
  | forallE T B iht ihb =>
    intro h hd
    rw [fvarLeavesS]
    split
    · rename_i hc
      have : (Expr.forallE T B).hasFvar = false := by rw [← hasFV_spec hwf hd]; simpa using hc
      exact ⟨[], rfl, by rw [fvarLeaves_of_hasFvar_false _ this]; rfl⟩
    · obtain ⟨ty, b, hv, hlt, hlb, hty, hb⟩ := decodeE_forallE_inv hd
      obtain ⟨l₁, h₁, d₁⟩ := iht ty hty
      obtain ⟨l₂, h₂, d₂⟩ := ihb b hb
      refine ⟨l₁ ++ l₂, by simp only [hv, dif_pos hlt, dif_pos hlb, h₁, h₂, opt2], ?_⟩
      rw [decodeLeaves_append d₁ d₂]; simp [Expr.fvarLeaves]
  | letE T V B iht ihv ihb =>
    intro h hd
    rw [fvarLeavesS]
    split
    · rename_i hc
      have : (Expr.letE T V B).hasFvar = false := by rw [← hasFV_spec hwf hd]; simpa using hc
      exact ⟨[], rfl, by rw [fvarLeaves_of_hasFvar_false _ this]; rfl⟩
    · obtain ⟨ty, x, b, hv, hlt, hlx, hlb, hty, hx, hb⟩ := decodeE_letE_inv hd
      obtain ⟨l₁, h₁, d₁⟩ := iht ty hty
      obtain ⟨l₂, h₂, d₂⟩ := ihv x hx
      obtain ⟨l₃, h₃, d₃⟩ := ihb b hb
      refine ⟨l₁ ++ l₂ ++ l₃, by simp only [hv, dif_pos hlt, dif_pos hlx, dif_pos hlb, h₁, h₂, h₃,
        opt3], ?_⟩
      rw [decodeLeaves_append (decodeLeaves_append d₁ d₂) d₃]; simp [Expr.fvarLeaves]
  | proj sn i e ih =>
    intro h hd
    rw [fvarLeavesS]
    split
    · rename_i hc
      have : (Expr.proj sn i e).hasFvar = false := by rw [← hasFV_spec hwf hd]; simpa using hc
      exact ⟨[], rfl, by rw [fvarLeaves_of_hasFvar_false _ this]; rfl⟩
    · obtain ⟨nh, eh, hv, _, hle, _, he⟩ := decodeE_proj_inv hd
      obtain ⟨l₁, h₁, d₁⟩ := ih eh he
      exact ⟨l₁, by simp only [hv, dif_pos hle, h₁], by simpa [Expr.fvarLeaves] using d₁⟩
  | _ =>
    intro h hd
    have hf : ∀ X, st.decodeE h = some X → X.hasFvar = false → ∃ ls, fvarLeavesS st h = some ls ∧
        decodeLeaves st ls = some X.fvarLeaves := by
      intro X hX hfx
      obtain ⟨v, hv, ht⟩ := viewE_tag hX
      refine ⟨[], ?_, by rw [fvarLeaves_of_hasFvar_false _ hfx]; rfl⟩
      rw [fvarLeavesS]
      split
      · rfl
      · rename_i hc
        exact absurd (by rw [hasFV_spec hwf hX, hfx]; rfl) hc
    exact hf _ hd (by simp [Expr.hasFvar])

/-- Leaf membership on handles is leaf membership on the decoded pairs. -/
theorem leaves_contains {st : Store} (hwf : st.WF) {i : Nat} {t h : Handle} {T : Expr} (hi : st.index[Node.e (.fvar i t)]? = some h)
    (ht : st.decodeE t = some T) :
    ∀ {bl : List (Nat × Handle)} {BL : List (Nat × Expr)}, decodeLeaves st bl = some BL →
    bl.contains (i, t) = BL.contains (numIn st.ctx h i, T)
  | [], BL, hb => by simp only [decodeLeaves, Option.some.injEq] at hb; subst hb; rfl
  | (j, u) :: bl, BL, hb => by
    obtain ⟨g, U, BL', hj, hu, hb', rfl⟩ := decodeLeaves_cons hb
    simp only [List.contains_cons, leaves_contains hwf hi ht hb']
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Prod.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      rw [hi] at hj; rw [ht] at hu
      obtain rfl := Option.some.inj hj
      exact ⟨rfl, Option.some.inj hu⟩
    · rintro ⟨h1, rfl⟩
      obtain rfl := decodeE_inj hwf ht hu
      have v1 := viewE_of_node ((hwf.index _ h).mp hi)
      have v2 := viewE_of_node ((hwf.index _ g).mp hj)
      rcases numIn_inj (viewE_pos hwf v1) (viewE_pos hwf v2) h1 with ⟨-, rfl⟩ | ⟨-, -, rfl⟩
      · exact ⟨rfl, rfl⟩
      · rw [v1] at v2
        simp only [Option.some.injEq, NodeE.fvar.injEq] at v2
        exact ⟨v2.1, rfl⟩

theorem leaves_all {st : Store} (hwf : st.WF) {bl : List (Nat × Handle)}
    {BL : List (Nat × Expr)} (hb : decodeLeaves st bl = some BL) :
    ∀ {fl : List (Nat × Handle)} {FL : List (Nat × Expr)}, decodeLeaves st fl = some FL →
    (fl.all fun l => bl.contains l) = (FL.all fun l => BL.contains l)
  | [], FL, hf => by simp only [decodeLeaves, Option.some.injEq] at hf; subst hf; rfl
  | (i, t) :: fl, FL, hf => by
    obtain ⟨g, T, FL', hi, ht, hf', rfl⟩ := decodeLeaves_cons hf
    simp only [List.all_cons, leaves_contains hwf hi ht hb, leaves_all hwf hb hf']

/-- **`leafGuardS` is con-leche's `Expr.leafGuard`** (never gives up on a well-formed store). -/
theorem leafGuardS_spec {st : Store} (hwf : st.WF) {fab base : Handle} {FAB BASE : Expr}
    (hf : st.decodeE fab = some FAB) (hb : st.decodeE base = some BASE) :
    leafGuardS st fab base = some (Expr.leafGuard FAB BASE) := by
  rw [Expr.leafGuard_spec]
  unfold leafGuardS
  split
  · rename_i hc
    have : FAB.hasFvar = false := by rw [← hasFV_spec hwf hf]; simpa using hc
    rw [fvarLeaves_of_hasFvar_false _ this]; rfl
  · obtain ⟨bl, hbl, dbl⟩ := fvarLeavesS_spec hwf BASE base hb
    obtain ⟨fl, hfl, dfl⟩ := fvarLeavesS_spec hwf FAB fab hf
    simp only [hbl, hfl, leaves_all hwf dbl dfl]

/-! ## Builders -/

/-- **`mkAppNW` is `Expr.mkAppN`.** -/
theorem mkAppNW_spec :
    ∀ {as : List Handle} {st st' : Store} {f r : Handle} {F : Expr} {As : List Expr},
    st.WF → st.decodeE f = some F → st.decodeEList as = some As →
    mkAppNW st f as = some (r, st') →
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE r = some (Expr.mkAppN F As)
  | [], st, st', f, r, F, As, hwf, hf, has, hrun => by
    simp only [decodeEList, Option.some.injEq] at has
    subst has
    simp only [mkAppNW, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨hwf, Kept.Grows.refl _, by simpa [Expr.mkAppN] using hf⟩
  | a :: as, st, st', f, r, F, As, hwf, hf, has, hrun => by
    unfold decodeEList at has
    obtain ⟨A, As', ha, has', rfl⟩ := opt2_eq_some.1 has
    simp only [mkAppNW] at hrun
    split at hrun
    · cases hrun
    · rename_i fa st₁ hfa
      obtain ⟨hwf₁, hx₁, hd₁⟩ := grows_mkApp hwf hf ha hfa
      obtain ⟨hwf₂, hx₂, hd₂⟩ := mkAppNW_spec hwf₁ hd₁ (decodeEList_ext hx₁.ext has') hrun
      exact ⟨hwf₂, hx₁.trans hx₂, by simpa [Expr.mkAppN] using hd₂⟩

def InstRevOK (useMemo : MemoPolicy) : Prop :=
  ∀ (st st' : Store) (e r : Handle) (args : List Handle) (E : Expr) (As : List Expr) (d : Nat),
    st.WF → st.decodeE e = some E → st.decodeEList args = some As →
    instRevW useMemo st e args.toArray d = some (r, st') →
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE r = some (E.instantiateList As.reverse d)

/-- The `inst1W` chain is the kernel `Expr.instSpine`. -/
theorem instSpineChainW_spec :
    ∀ {args : List Handle} {st st' : Store} {t : Nat} {e r : Handle} {E : Expr} {As : List Expr},
    st.WF → st.decodeE e = some E → st.decodeEList args = some As →
    instSpineChainW st args t e = some (r, st') →
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE r = some (Expr.instSpine As t E)
  | [], st, st', t, e, r, E, As, hwf, he, has, hrun => by
    simp only [decodeEList, Option.some.injEq] at has
    subst has
    simp only [instSpineChainW, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨hwf, Kept.Grows.refl _, by simpa [Expr.instSpine] using he⟩
  | a :: as, st, st', t, e, r, E, As, hwf, he, has, hrun => by
    unfold decodeEList at has
    obtain ⟨A, As', ha, has', rfl⟩ := opt2_eq_some.1 has
    simp only [instSpineChainW] at hrun
    split at hrun
    · cases hrun
    · rename_i e' st₁ he'
      obtain ⟨hwf₁, hx₁, hd₁⟩ := inst1W_spec hwf he ha he'
      obtain ⟨hwf₂, hx₂, hd₂⟩ := instSpineChainW_spec hwf₁ hd₁ (decodeEList_ext hx₁.ext has') hrun
      exact ⟨hwf₂, hx₁.trans hx₂, by simpa [Expr.instSpine] using hd₂⟩

/-- **`instSpineW` is con-leche's `Expr.instSpineC`**, given the bulk walk's theorem. -/
theorem instSpineW_spec {useMemo : MemoPolicy} (hRev : InstRevOK useMemo) {st st' : Store}
    {args : List Handle} {t : Nat} {e r : Handle} {E : Expr} {As : List Expr} (hwf : st.WF)
    (he : st.decodeE e = some E) (has : st.decodeEList args = some As)
    (hrun : instSpineW useMemo st args t e = some (r, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE r = some (Expr.instSpineC As t E) := by
  rw [Expr.instSpineC_spec]
  unfold instSpineW at hrun
  split at hrun
  · rename_i hlen
    have hlen' : As.length = t + 1 := by rw [decodeEList_length has]; exact hlen
    rw [Expr.instSpine_eq_instantiateList As t E hlen']
    exact hRev st st' e r args E As 0 hwf he has hrun
  · exact instSpineChainW_spec hwf he has hrun

/-- The bulk flush of the accumulator is `instantiateListC e acc 0`. -/
theorem instListAccW_spec {useMemo : MemoPolicy} (hRev : InstRevOK useMemo) {st st' : Store}
    {e r : Handle} {acc : List Handle} {E : Expr} {Acc : List Expr} (hwf : st.WF)
    (he : st.decodeE e = some E) (hacc : st.decodeEList acc = some Acc)
    (hrun : instListAccW useMemo st e acc = some (r, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeE r = some (Expr.instantiateListC E Acc 0) := by
  rw [Expr.instantiateListC_spec]
  have := hRev st st' e r acc.reverse E Acc.reverse 0 hwf he (decodeEList_reverse hacc) hrun
  simpa using this

/-- The claim of `piResidualAccW` on an argument list `as` (every accumulator). -/
def PRClaim (useMemo : MemoPolicy) (as : List Handle) : Prop :=
  ∀ (st : Store) (acc : List Handle) (e : Handle) (st' : Store) (o : Option Handle)
    (Acc : List Expr) (E : Expr) (As : List Expr),
    st.WF → st.decodeEList acc = some Acc → st.decodeE e = some E → st.decodeEList as = some As →
    piResidualAccW useMemo st acc e as = some (o, st') →
    st'.WF ∧ Kept.Grows st st' ∧
      OptRel (fun r R => st'.decodeE r = some R) o (Expr.piResidualAcc Acc E As)

/-- The claim at the empty accumulator. -/
def PRClaim0 (useMemo : MemoPolicy) (as : List Handle) : Prop :=
  ∀ (st : Store) (e : Handle) (st' : Store) (o : Option Handle) (E : Expr) (As : List Expr),
    st.WF → st.decodeE e = some E → st.decodeEList as = some As →
    piResidualAccW useMemo st [] e as = some (o, st') →
    st'.WF ∧ Kept.Grows st st' ∧
      OptRel (fun r R => st'.decodeE r = some R) o (Expr.piResidualAcc [] E As)

/-- One step of `piResidualAccW` on `a :: as`: the shorter list's claim, and (for a flush) the claim
at the empty accumulator on the same list. -/
theorem piResidualAccW_cons {useMemo : MemoPolicy} (hRev : InstRevOK useMemo) {a : Handle}
    {as : List Handle} (ih : PRClaim useMemo as) (st : Store) (acc : List Handle) (e : Handle)
    (st' : Store) (o : Option Handle) (Acc : List Expr) (E : Expr) (As : List Expr)
    (h0 : acc ≠ [] → PRClaim0 useMemo (a :: as))
    (hwf : st.WF) (hacc : st.decodeEList acc = some Acc) (he : st.decodeE e = some E)
    (has : st.decodeEList (a :: as) = some As)
    (hrun : piResidualAccW useMemo st acc e (a :: as) = some (o, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ OptRel (fun r R => st'.decodeE r = some R) o
      (Expr.piResidualAcc Acc E As) := by
  have has₀ := has
  unfold decodeEList at has
  obtain ⟨A, As', ha, has', rfl⟩ := opt2_eq_some.1 has
  obtain ⟨v, hv, ht⟩ := viewE_tag he
  rw [piResidualAccW.eq_def] at hrun
  simp only [hv] at hrun
  cases v with
  | forallE ty b =>
    cases E
    all_goals first | (simp [nodeTag, exprTag] at ht; done) | skip
    rename_i T B
    obtain ⟨ty', b', hv', _, _, _, hb⟩ := decodeE_forallE_inv he
    rw [hv] at hv'; cases hv'
    simp only at hrun
    have hacc' : st.decodeEList (a :: acc) = some (A :: Acc) := by
      simp [decodeEList, ha, hacc, opt2]
    rw [Expr.piResidualAcc.eq_def]
    exact ih st (a :: acc) b st' o (A :: Acc) B As' hwf hacc' hb has' hrun
  | bvar i =>
    cases E
    all_goals first | (simp [nodeTag, exprTag] at ht; done) | skip
    simp only at hrun
    cases acc with
    | nil =>
      simp only [decodeEList, Option.some.injEq] at hacc
      subst hacc
      simp only [Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      refine ⟨hwf, Kept.Grows.refl _, ?_⟩
      rw [Expr.piResidualAcc.eq_def]
      trivial
    | cons x acc' =>
      simp only at hrun
      split at hrun
      · cases hrun
      · rename_i e' st₁ he'
        obtain ⟨hwf₁, hx₁, hd₁⟩ := instListAccW_spec hRev hwf he hacc he'
        unfold decodeEList at hacc
        obtain ⟨X, Acc', _, _, rfl⟩ := opt2_eq_some.1 hacc
        obtain ⟨hwf₂, hx₂, hr⟩ := h0 (by simp) st₁ e' st' o _ (A :: As') hwf₁ hd₁
          (decodeEList_ext hx₁.ext has₀) hrun
        refine ⟨hwf₂, hx₁.trans hx₂, ?_⟩
        rw [Expr.piResidualAcc.eq_def]
        exact hr
  | _ =>
    simp only at hrun
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    refine ⟨hwf, Kept.Grows.refl _, ?_⟩
    rw [Expr.piResidualAcc.eq_def]
    cases E <;> simp [nodeTag, exprTag, OptRel] at ht ⊢

/-- **`piResidualAccW` is con-leche's `Expr.piResidualAcc`**, given the bulk walk's theorem. -/
theorem piResidualAccW_spec {useMemo : MemoPolicy} (hRev : InstRevOK useMemo) :
    ∀ as, PRClaim useMemo as := by
  intro as
  induction as with
  | nil =>
    intro st acc e st' o Acc E As hwf hacc he has hrun
    simp only [decodeEList, Option.some.injEq] at has
    subst has
    rw [piResidualAccW.eq_def] at hrun
    simp only at hrun
    split at hrun
    · cases hrun
    · rename_i r st₁ hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      obtain ⟨hwf₁, hx₁, hd₁⟩ := instListAccW_spec hRev hwf he hacc hr
      refine ⟨hwf₁, hx₁, ?_⟩
      rw [Expr.piResidualAcc.eq_def]
      exact hd₁
  | cons a as ih =>
    have H0 : PRClaim0 useMemo (a :: as) := fun st e st' o E As hwf he has hrun =>
      piResidualAccW_cons hRev ih st [] e st' o [] E As (fun h => absurd rfl h) hwf rfl he has hrun
    exact fun st acc e st' o Acc E As hwf hacc he has hrun =>
      piResidualAccW_cons hRev ih st acc e st' o Acc E As (fun _ => H0) hwf hacc he has hrun

/-- **`piResidualW` is con-leche's cached `Expr.piResidual`**, given the bulk walk's theorem. -/
theorem piResidualW_spec {useMemo : MemoPolicy} (hRev : InstRevOK useMemo) {st st' : Store}
    {e : Handle} {args : List Handle} {o : Option Handle} {E : Expr} {As : List Expr}
    (hwf : st.WF) (he : st.decodeE e = some E) (has : st.decodeEList args = some As)
    (hrun : piResidualW useMemo st e args = some (o, st')) :
    st'.WF ∧ Kept.Grows st st' ∧
      OptRel (fun r R => st'.decodeE r = some R) o (Expr.piResidual E As) :=
  piResidualAccW_spec hRev args st [] e st' o [] E As hwf rfl he has hrun

theorem mkAppNW_spec_ext {as : List Handle} {st st' : Store} {f r : Handle} {F : Expr}
    {As : List Expr} (hwf : st.WF) (hf : st.decodeE f = some F) (has : st.decodeEList as = some As)
    (hrun : mkAppNW st f as = some (r, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE r = some (Expr.mkAppN F As) :=
  have h3 := mkAppNW_spec hwf hf has hrun
  ⟨h3.1, h3.2.1.ext, h3.2.2⟩

theorem instSpineChainW_spec_ext {args : List Handle} {st st' : Store} {t : Nat} {e r : Handle}
    {E : Expr} {As : List Expr} (hwf : st.WF) (he : st.decodeE e = some E)
    (has : st.decodeEList args = some As) (hrun : instSpineChainW st args t e = some (r, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE r = some (Expr.instSpine As t E) :=
  have h3 := instSpineChainW_spec hwf he has hrun
  ⟨h3.1, h3.2.1.ext, h3.2.2⟩

theorem instSpineW_spec_ext {useMemo : MemoPolicy} (hRev : InstRevOK useMemo) {st st' : Store}
    {args : List Handle} {t : Nat} {e r : Handle} {E : Expr} {As : List Expr} (hwf : st.WF)
    (he : st.decodeE e = some E) (has : st.decodeEList args = some As)
    (hrun : instSpineW useMemo st args t e = some (r, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE r = some (Expr.instSpineC As t E) :=
  have h3 := instSpineW_spec hRev hwf he has hrun
  ⟨h3.1, h3.2.1.ext, h3.2.2⟩

theorem instListAccW_spec_ext {useMemo : MemoPolicy} (hRev : InstRevOK useMemo) {st st' : Store}
    {e r : Handle} {acc : List Handle} {E : Expr} {Acc : List Expr} (hwf : st.WF)
    (he : st.decodeE e = some E) (hacc : st.decodeEList acc = some Acc)
    (hrun : instListAccW useMemo st e acc = some (r, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE r = some (Expr.instantiateListC E Acc 0) :=
  have h3 := instListAccW_spec hRev hwf he hacc hrun
  ⟨h3.1, h3.2.1.ext, h3.2.2⟩

theorem piResidualAccW_spec_ext {useMemo : MemoPolicy} (hRev : InstRevOK useMemo) :
    ∀ (as : List Handle) (st : Store) (acc : List Handle) (e : Handle) (st' : Store)
      (o : Option Handle) (Acc : List Expr) (E : Expr) (As : List Expr),
    st.WF → st.decodeEList acc = some Acc → st.decodeE e = some E → st.decodeEList as = some As →
    piResidualAccW useMemo st acc e as = some (o, st') →
    st'.WF ∧ Ext st st' ∧
      OptRel (fun r R => st'.decodeE r = some R) o (Expr.piResidualAcc Acc E As) :=
  fun as st acc e st' o Acc E As hwf hacc he has hrun =>
    have h3 := piResidualAccW_spec hRev as st acc e st' o Acc E As hwf hacc he has hrun
    ⟨h3.1, h3.2.1.ext, h3.2.2⟩

theorem piResidualW_spec_ext {useMemo : MemoPolicy} (hRev : InstRevOK useMemo) {st st' : Store}
    {e : Handle} {args : List Handle} {o : Option Handle} {E : Expr} {As : List Expr}
    (hwf : st.WF) (he : st.decodeE e = some E) (has : st.decodeEList args = some As)
    (hrun : piResidualW useMemo st e args = some (o, st')) :
    st'.WF ∧ Ext st st' ∧ OptRel (fun r R => st'.decodeE r = some R) o (Expr.piResidual E As) :=
  have h3 := piResidualW_spec hRev hwf he has hrun
  ⟨h3.1, h3.2.1.ext, h3.2.2⟩

end ConLecheX86.Link
