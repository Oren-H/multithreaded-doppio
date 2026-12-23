import ConLecheX86.Prove.F11.DgenSpec
import ConLecheX86.Prove.F11.DgenModel
import ConLecheX86.Prove.F11.G4.P2Spec
import ConLecheX86.Prove.F11.G4.P6Spec

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Dgen

open ConLecheX86.Prove.F11

/-! ## 1. The store grows: every liveness fact of the precondition is kept -/

section Ext

variable {st st' : Store}

theorem gm_LiveNm_ext (hx : st.Ext st') {h : Handle} (hl : Leaf.LiveNm st h) : Leaf.LiveNm st' h :=
  ConLecheX86.Link.isSome_decodeN_ext hx hl

theorem gm_decodeLs_ext (hx : st.Ext st') {h : Handle} (hl : (st.decodeLs h).isSome) :
    (st'.decodeLs h).isSome :=
  ConLecheX86.Link.isSome_decodeLs_ext hx hl

theorem gm_decodeL_ext (hx : st.Ext st') {h : Handle} (hl : (st.decodeL h).isSome) :
    (st'.decodeL h).isSome :=
  ConLecheX86.Link.isSome_decodeL_ext hx hl

theorem gm_LiveN_ext (hx : st.Ext st') {h : Handle} (hl : LiveN st h) : LiveN st' h := by
  unfold LiveN at hl ⊢
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hl
  rw [hx.nodes h e he]; rfl

theorem gm_LiveL_ext (hx : st.Ext st') {h : Handle} (hl : Leaf.LiveL st h) : Leaf.LiveL st' h := by
  unfold Leaf.LiveL at hl ⊢
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  rw [hx.viewL? hv]; rfl

theorem gm_NameNode_ext (hx : st.Ext st') {h : Handle} (hl : G4T.FSpec.NameNode st h) :
    G4T.FSpec.NameNode st' h := by
  obtain ⟨v, hv⟩ := hl; exact ⟨v, hx.node? hv⟩

theorem gm_LsNode_ext (hx : st.Ext st') {h : Handle} (hl : G4T.FSpec.LsNode st h) : G4T.FSpec.LsNode st' h := by
  obtain ⟨v, hv⟩ := hl; exact ⟨v, hx.viewLs? hv⟩

theorem gm_ParamLvlsAt_ext (hx : st.Ext st') {lps : List Handle} {lv : Handle}
    (hl : G4T.ParamLvlsAt st lps lv) : G4T.ParamLvlsAt st' lps lv := by
  obtain ⟨us, hn, hq, hv⟩ := hl
  exact ⟨us, hn, fun q hm => hx.node? (hq q hm), hx.node? hv⟩

theorem gm_CVLive_ext (hx : st.Ext st') {cv : CValH} (hl : CVLive st cv) : CVLive st' cv :=
  ⟨gm_LiveN_ext hx hl.1, LiveE.ext hx hl.2⟩

theorem gm_CVLiveN_ext (hx : st.Ext st') {cv : CValH} (hl : G2.CVLiveN st cv) : G2.CVLiveN st' cv :=
  ⟨gm_CVLive_ext hx hl.1, gm_LiveNm_ext hx hl.2.1, fun n hn => gm_LiveNm_ext hx (hl.2.2 n hn)⟩

theorem gm_ShapeLive_ext (hx : st.Ext st') {p : BlockShape} (hl : G2.ShapeLive st p) : G2.ShapeLive st' p := by
  obtain ⟨hm, hr, hn⟩ := hl
  refine ⟨fun ms hms => ?_, gm_LiveL_ext hx hr, fun n hm => gm_LiveNm_ext hx (hn n hm)⟩
  obtain ⟨h1, h2, h3⟩ := hm ms hms
  exact ⟨gm_CVLiveN_ext hx h1, LiveE.ext hx h2, fun c hc => gm_CVLiveN_ext hx (h3 c hc)⟩

theorem gm_NfLive_ext (hx : st.Ext st') {e : NestCtorNf} (hl : NfLive st e) : NfLive st' e :=
  ⟨gm_LiveNm_ext hx hl.1, gm_decodeLs_ext hx hl.2.1, LiveE.ext hx hl.2.2.1,
    fun h hm => LiveE.ext hx (hl.2.2.2 h hm)⟩

theorem gm_TmLiveG_ext (hx : st.Ext st') {M : TargetMajor} (hl : TmLiveG st M) : TmLiveG st' M := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hl
  exact ⟨gm_LiveNm_ext hx h1, gm_decodeLs_ext hx h2,
    fun hn => ⟨gm_NameNode_ext hx (h3 hn).1, gm_LsNode_ext hx (h3 hn).2⟩,
    fun h hm => LiveE.ext hx (h4 h hm), fun h hm => LiveE.ext hx (h5 h hm),
    fun c hc => gm_CVLiveN_ext hx (h6 c hc), fun e he => gm_NfLive_ext hx (h7 e he)⟩

/-- **`genRecC`'s store facts hold at every later store** (each callee's contract hands back `Ext`). -/
theorem gm_GenLive_ext (hx : st.Ext st') {x : GenA} (hl : GenLive st x) : GenLive st' x := by
  obtain ⟨hs, hr, hrc, he, hpl, hpa, ht, hms, hsl⟩ := hl
  refine ⟨gm_ShapeLive_ext hx hs, gm_decodeL_ext hx hr, fun rc hm => ?_, gm_LiveNm_ext hx he,
    gm_ParamLvlsAt_ext hx hpl, fun h hm => LiveE.ext hx (hpa h hm), fun e hm => gm_NfLive_ext hx (ht e hm),
    fun M hm => gm_TmLiveG_ext hx (hms M hm), fun sl hm => ?_⟩
  · obtain ⟨h1, h2⟩ := hrc rc hm
    exact ⟨gm_CVLiveN_ext hx h1, fun r hr => ⟨LiveE.ext hx (h2 r hr).1, gm_LiveNm_ext hx (h2 r hr).2⟩⟩
  · have h := hsl sl hm
    cases sl with
    | motive k => exact ⟨gm_LiveNm_ext hx h.1, gm_decodeLs_ext hx h.2.1, fun g hg => LiveE.ext hx (h.2.2 g hg)⟩
    | minor c cn ihs => exact gm_LiveNm_ext hx h

/-- **The answer's store facts hold at every later store.** -/
theorem gm_CVLiveN_list_ext (hx : st.Ext st') {cvs : List CValH} (hl : ∀ cv ∈ cvs, G2.CVLiveN st cv) :
    ∀ cv ∈ cvs, G2.CVLiveN st' cv :=
  fun cv hm => gm_CVLiveN_ext hx (hl cv hm)

end Ext

/-! ## 2. What the model makes from its arguments -/

/-- A class's handles as P2 (`ib_class_prefix_binders`, `ib_class_rec_tys_ok`, `ib_class_rules_ok`) asks them:
`TmLiveG` has them. -/
theorem gm_TmLiveD_of {st : Store} {M : TargetMajor} (hl : TmLiveG st M) : G4.P2.TmLiveD st M :=
  ⟨⟨hl.1, hl.2.1⟩, hl.2.2.2.1⟩

section Model

variable {σ : Type} {I : IndCtx σ}

/-- **`targetMajorNfs` keeps entries of the table** (a sublist: an entry is kept or dropped). -/
theorem gm_tmNfs_mem (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (fts pfvs : List Handle)
    (us : Handle) (ds : List Handle) (ctors : List (CValH × Nat)) :
    ∀ (es : List NestCtorNf) {r : List NestCtorNf} {s s' : σ},
      @targetMajorNfs σ I mode fe p fts pfvs us ds ctors es s = .ok (r, s') → ∀ e ∈ r, e ∈ es
  | [], r, s, s', h => by
    simp only [targetMajorNfs] at h
    obtain ⟨rfl, -⟩ := gm_pure_ok h
    intro e he; cases he
  | e0 :: es, r, s, s', h => by
    simp only [targetMajorNfs] at h
    obtain ⟨rest, s₁, hr, h⟩ := gm_bind_ok h
    have ih := gm_tmNfs_mem mode fe p fts pfvs us ds ctors es hr
    split at h
    · obtain ⟨b, s₂, -, h⟩ := gm_bind_ok h
      cases b with
      | true =>
        obtain ⟨rfl, -⟩ := gm_pure_ok h
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih e he)
      | false =>
        obtain ⟨rfl, -⟩ := gm_pure_ok h
        exact fun e he => List.mem_cons_of_mem _ (ih e he)
    · obtain ⟨rfl, -⟩ := gm_pure_ok h
      exact fun e he => List.mem_cons_of_mem _ (ih e he)

/-- **The table entries of `ms2`'s classes are entries of the table.** -/
theorem gm_nfs_tbl (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (fts : List Handle)
    (tbl : List NestCtorNf) :
    ∀ (ms : List TargetMajor) {ms2 : List TargetMajor} {s s' : σ},
      @classesNfs σ I mode fe p fts tbl ms s = .ok (ms2, s') → ∀ M2 ∈ ms2, ∀ e ∈ M2.nfs, e ∈ tbl
  | [], ms2, s, s', h => by
    simp only [classesNfs] at h
    obtain ⟨rfl, -⟩ := gm_pure_ok h
    intro M2 hm; cases hm
  | M :: ms, ms2, s, s', h => by
    simp only [classesNfs] at h
    obtain ⟨es, s₁, hes, h⟩ := gm_bind_ok h
    obtain ⟨rest, s₂, hr, h⟩ := gm_bind_ok h
    obtain ⟨rfl, -⟩ := gm_pure_ok h
    intro M2 hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact gm_tmNfs_mem mode fe p fts M.pfvs M.lvls M.ds M.ctors tbl hes
    · exact gm_nfs_tbl mode fe p fts tbl ms hr M2 hm

/-- **`ms2`'s classes are live as `ms`'s are**, their entries as the table's (`TmLiveG`, the whole class). -/
theorem gm_cls_TmLiveG {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle}
    {tbl : List NestCtorNf} {ms ms2 : List TargetMajor} {s s' : σ} {st : Store}
    (h : @classesNfs σ I mode fe p fts tbl ms s = .ok (ms2, s')) (hms : ∀ M ∈ ms, TmLiveG st M)
    (htbl : ∀ e ∈ tbl, NfLive st e) : ∀ M2 ∈ ms2, TmLiveG st M2 := by
  intro M2 hm
  have hn : ∀ e ∈ M2.nfs, NfLive st e := fun e he => htbl e (gm_nfs_tbl mode fe p fts tbl ms h M2 hm e he)
  obtain ⟨M, hM, he⟩ := gm_nfs_mem h M2 hm
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hms M hM
  rw [he]
  exact ⟨h1, h2, h3, h4, h5, h6, hn⟩

/-- The same as P2 asks it (`TmLiveD`). -/
theorem gm_cls_TmLiveD {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle}
    {tbl : List NestCtorNf} {ms ms2 : List TargetMajor} {s s' : σ} {st : Store}
    (h : @classesNfs σ I mode fe p fts tbl ms s = .ok (ms2, s')) (hms : ∀ M ∈ ms, TmLiveG st M)
    (htbl : ∀ e ∈ tbl, NfLive st e) : ∀ M2 ∈ ms2, G4.P2.TmLiveD st M2 :=
  fun M2 hm => gm_TmLiveD_of (gm_cls_TmLiveG h hms htbl M2 hm)

/-- **A generated constructor's name and field count are its constructor's, its walked type an entry of a class
of `ms`** (`classCtorOf`: `pure ⟨ctor.1, ctor.2, kinds, tyD, e0.ty⟩`, `e0` an entry of class `c`). -/
theorem gm_ctorOf_src {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle}
    {rd : ClassRead} {ms : List TargetMajor} {c : Nat} {ctor : CValH × Nat} {x : ClassCtor} {s s' : σ}
    (h : @classCtorOf σ I mode fe p fts rd ms c ctor s = .ok (x, s')) :
    x.cv = ctor.1 ∧ x.nF = ctor.2 ∧ ∃ M ∈ ms, ∃ e ∈ M.nfs, x.tyN = e.ty := by
  simp only [classCtorOf] at h
  obtain ⟨m, s₁, hm, h⟩ := gm_bind_ok h
  have hsrc : ∀ e ∈ m.nfs, ∃ M ∈ ms, e ∈ M.nfs := by
    intro e he
    cases hc : ms[c]? with
    | some M =>
      simp only [targetMajorAt, hc] at hm
      obtain ⟨hmM, -⟩ := gm_pure_ok hm
      exact ⟨M, List.mem_of_getElem? hc, hmM ▸ he⟩
    | none =>
      simp only [targetMajorAt, hc, targetMajorDefault] at hm
      obtain ⟨_, _, -, hm⟩ := gm_bind_ok hm
      obtain ⟨_, _, -, hm⟩ := gm_bind_ok hm
      obtain ⟨rfl, -⟩ := gm_pure_ok hm
      cases he
  cases hfl : List.filter (fun e => e.ctor == ctor.1.name) m.nfs with
  | nil =>
    simp only [hfl] at h
    exact nomatch h
  | cons e0 es' =>
    simp only [hfl] at h
    have hin : e0 ∈ List.filter (fun e => e.ctor == ctor.1.name) m.nfs := by
      rw [hfl]; exact List.mem_cons_self ..
    have he0 : e0 ∈ m.nfs := (List.mem_filter.mp hin).1
    obtain ⟨⟨_, ihs⟩, s₂, -, h⟩ := gm_bind_ok h
    obtain ⟨o, s₃, -, h⟩ := gm_bind_ok h
    cases o with
    | none => exact nomatch h
    | some fv =>
      obtain ⟨fvs, _⟩ := fv
      obtain ⟨_, s₄, -, h⟩ := gm_bind_ok h
      obtain ⟨_, s₅, -, h⟩ := gm_bind_ok h
      obtain ⟨_, s₆, -, h⟩ := gm_bind_ok h
      obtain ⟨o2, s₇, -, h⟩ := gm_bind_ok h
      cases o2 with
      | none => exact nomatch h
      | some tyD =>
        obtain ⟨rfl, -⟩ := gm_pure_ok h
        obtain ⟨M, hM, hM0⟩ := hsrc e0 he0
        exact ⟨rfl, rfl, M, hM, e0, hM0, rfl⟩

/-- `classCtorsOf`: every generated constructor from one of the walked constructors. -/
theorem gm_ctorsOf_src (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (fts : List Handle)
    (rd : ClassRead) (ms : List TargetMajor) (c : Nat) :
    ∀ (cs : List (CValH × Nat)) {xs : List ClassCtor} {s s' : σ},
      @classCtorsOf σ I mode fe p fts rd ms c cs s = .ok (xs, s') →
        ∀ x ∈ xs, (∃ ct ∈ cs, x.cv = ct.1) ∧ ∃ M ∈ ms, ∃ e ∈ M.nfs, x.tyN = e.ty
  | [], xs, s, s', h => by
    simp only [classCtorsOf] at h
    obtain ⟨rfl, -⟩ := gm_pure_ok h
    intro x hx; cases hx
  | ct :: cs, xs, s, s', h => by
    simp only [classCtorsOf] at h
    obtain ⟨y, s₁, hy, h⟩ := gm_bind_ok h
    obtain ⟨ys, s₂, hys, h⟩ := gm_bind_ok h
    obtain ⟨rfl, -⟩ := gm_pure_ok h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨h1, -, h3⟩ := gm_ctorOf_src hy
      exact ⟨⟨ct, List.mem_cons_self .., h1⟩, h3⟩
    · obtain ⟨⟨ct', hm, h1⟩, h3⟩ := gm_ctorsOf_src mode fe p fts rd ms c cs hys x hx
      exact ⟨⟨ct', List.mem_cons_of_mem _ hm, h1⟩, h3⟩

/-- **`classesCtors`: every generated constructor's name is a constructor's of a walked class, its walked type an
entry's of a class of `ms`.** -/
theorem gm_ctors_src (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (fts : List Handle)
    (rd : ClassRead) (ms : List TargetMajor) :
    ∀ (rest : List TargetMajor) (c : Nat) {xss : List (List ClassCtor)} {s s' : σ},
      @classesCtors σ I mode fe p fts rd ms c rest s = .ok (xss, s') →
        ∀ xs ∈ xss, ∀ x ∈ xs, (∃ M ∈ rest, ∃ ct ∈ M.ctors, x.cv = ct.1) ∧ ∃ M ∈ ms, ∃ e ∈ M.nfs, x.tyN = e.ty
  | [], c, xss, s, s', h => by
    simp only [classesCtors] at h
    obtain ⟨rfl, -⟩ := gm_pure_ok h
    intro xs hxs; cases hxs
  | M :: rest, c, xss, s, s', h => by
    simp only [classesCtors] at h
    obtain ⟨xs0, s₁, hx0, h⟩ := gm_bind_ok h
    obtain ⟨yss, s₂, hy, h⟩ := gm_bind_ok h
    obtain ⟨rfl, -⟩ := gm_pure_ok h
    intro xs hxs x hx
    rcases List.mem_cons.mp hxs with rfl | hxs
    · obtain ⟨⟨ct, hct, h1⟩, h3⟩ := gm_ctorsOf_src mode fe p fts rd ms c M.ctors hx0 x hx
      exact ⟨⟨M, List.mem_cons_self .., ct, hct, h1⟩, h3⟩
    · obtain ⟨⟨M', hM', ct, hct, h1⟩, h3⟩ := gm_ctors_src mode fe p fts rd ms rest (c + 1) hy xs hxs x hx
      exact ⟨⟨M', List.mem_cons_of_mem _ hM', ct, hct, h1⟩, h3⟩

/-- **A generated constructor's name is a name node and its walked type a live expression** (P2's `CctLive` but
the declared type `tyD`, which `ib_classes_ctors` makes), at `classesCtors .. rd ms2 0 ms2` with `ms2`'s classes
live (`gm_cls_TmLiveG`). -/
theorem gm_cct_name_tyN {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle}
    {rd : ClassRead} {ms2 : List TargetMajor} {xss : List (List ClassCtor)} {s s' : σ} {st : Store}
    (h : @classesCtors σ I mode fe p fts rd ms2 0 ms2 s = .ok (xss, s')) (hms : ∀ M ∈ ms2, TmLiveG st M) :
    ∀ xs ∈ xss, ∀ x ∈ xs, (st.decodeN x.cv.name).isSome ∧ LiveE st x.tyN := by
  intro xs hxs x hx
  obtain ⟨⟨M, hM, ct, hct, h1⟩, ⟨M', hM', e, he, h3⟩⟩ := gm_ctors_src mode fe p fts rd ms2 ms2 0 h xs hxs x hx
  refine ⟨?_, ?_⟩
  · rw [h1]; exact ((hms M hM).2.2.2.2.2.1 ct hct).2.1
  · rw [h3]; exact ((hms M' hM').2.2.2.2.2.2 e he).2.2.1

theorem gm_rtoOne_cv {mode : ConLeche.CheckMode} {fe : EnvV} {g : ClassGen} {k : Nat} {rc : RecShape}
    {cvRi : CValH} {c : Nat} {cv : CValH} {s s' : σ}
    (h : @classRecTyOk σ I mode fe g k rc cvRi c s = .ok (cv, s')) :
    cv.name = rc.cvR.name ∧ cv.lps = rc.cvR.levelParams := by
  simp only [classRecTyOk] at h
  obtain ⟨ci, s₁, -, h⟩ := gm_bind_ok h
  cases hb1 : (rc.tgt == ci.member.getD k) with
  | false =>
    simp only [hb1, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, hf, -⟩ := gm_bind_ok h
    exact nomatch hf
  | true =>
    simp only [hb1, ↓reduceIte] at h
    cases hb2 : (rc.rP == g.nP + g.slots.length && rc.mI == rc.rP + ci.nIdx) with
    | false =>
      simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, hf, -⟩ := gm_bind_ok h
      exact nomatch hf
    | true =>
      simp only [hb2, ↓reduceIte] at h
      obtain ⟨o, s₄, -, h⟩ := gm_bind_ok h
      cases o with
      | none => exact nomatch h
      | some gty =>
        obtain ⟨_, s₅, -, h⟩ := gm_bind_ok h
        obtain ⟨rfl, -⟩ := gm_pure_ok h
        exact ⟨rfl, rfl⟩

/-- **`classRecTysOk`: generated recursor `j`'s name and level parameters are recursor `j`'s.** -/
theorem gm_rto_cv (mode : ConLeche.CheckMode) (fe : EnvV) (g : ClassGen) (k : Nat) :
    ∀ (rcs : List RecShape) (cvs : List CValH) (cs : List Nat) {v : List CValH} {s s' : σ},
      @classRecTysOk σ I mode fe g k rcs cvs cs s = .ok (v, s') →
        ∀ j (hj : j < v.length) (hj' : j < rcs.length),
          (v[j]).name = (rcs[j]).cvR.name ∧ (v[j]).lps = (rcs[j]).cvR.levelParams
  | [], cvs, cs, v, s, s', h => by
    simp only [classRecTysOk] at h
    obtain ⟨rfl, -⟩ := gm_pure_ok h
    intro j hj; cases hj
  | rc :: rcs, [], cs, v, s, s', h => by
    simp only [classRecTysOk] at h
    exact nomatch h
  | rc :: rcs, cv :: cvs, [], v, s, s', h => by
    simp only [classRecTysOk] at h
    exact nomatch h
  | rc :: rcs, cv :: cvs, c :: cs, v, s, s', h => by
    simp only [classRecTysOk] at h
    obtain ⟨x, s₁, hx, h⟩ := gm_bind_ok h
    obtain ⟨xs, s₂, hxs, h⟩ := gm_bind_ok h
    obtain ⟨rfl, -⟩ := gm_pure_ok h
    intro j hj hj'
    cases j with
    | zero => exact gm_rtoOne_cv hx
    | succ j =>
      exact gm_rto_cv mode fe g k rcs cvs cs hxs j (by simpa using hj) (by simpa using hj')

/-- **The generated recursors' names and level parameters are name nodes** (`G2.CVLiveN` but the generated type,
which `ib_class_rec_tys_ok` makes), from the recursors' (`GenLive`). -/
theorem gm_rto_names {mode : ConLeche.CheckMode} {fe : EnvV} {g : ClassGen} {k : Nat} {rcs : List RecShape}
    {cvs : List CValH} {cs : List Nat} {v : List CValH} {s s' : σ} {st : Store}
    (h : @classRecTysOk σ I mode fe g k rcs cvs cs s = .ok (v, s'))
    (hl : ∀ rc ∈ rcs, G2.CVLiveN st rc.cvR) :
    ∀ cv ∈ v, LiveN st cv.name ∧ Leaf.LiveNm st cv.name ∧ ∀ n ∈ cv.lps, Leaf.LiveNm st n := by
  intro cv hcv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcv
  have hj' : j < rcs.length := (gm_rto_length mode fe g k rcs cvs cs h).1 ▸ hj
  obtain ⟨h1, h2⟩ := gm_rto_cv mode fe g k rcs cvs cs h j hj hj'
  have hr := hl _ (List.getElem_mem hj')
  rw [h1, h2]
  exact ⟨hr.1.1, hr.2.1, hr.2.2⟩

/-- `classesNfs` keeps every class's constructors (`zipWith` form). -/
theorem gm_zip_ctors_len : ∀ (ms : List TargetMajor) (ess : List (List NestCtorNf)), ess.length = ms.length →
    (List.zipWith (fun M es => { M with nfs := es }) ms ess).map (·.ctors.length) = ms.map (·.ctors.length)
  | [], [], _ => rfl
  | M :: ms, es :: ess, h => by
    simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq, true_and]
    exact gm_zip_ctors_len ms ess (by simpa using h)
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **The constructor count the text sums is the classes' constructor count of the
ARGUMENT `ms`**: `(ctors.map length).sum = (ms.map (·.ctors.length)).sum`, at `ms2 ← classesNfs .. ms`,
`ctors ← classesCtors .. rd ms2 0 ms2`. So a bound on that sum of the arguments (below `2^64`) makes the text's
64-bit compare at [87] the model's. -/
theorem gm_ctors_sum {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle}
    {tbl : List NestCtorNf} {rd : ClassRead} {ms ms2 : List TargetMajor} {ctors : List (List ClassCtor)}
    {s s₁ s₂ : σ}
    (hn : @classesNfs σ I mode fe p fts tbl ms s = .ok (ms2, s₁))
    (hc : @classesCtors σ I mode fe p fts rd ms2 0 ms2 s₁ = .ok (ctors, s₂)) :
    ctors.map List.length = ms.map (·.ctors.length) := by
  rw [gm_ctors_lengths mode fe p fts rd ms2 ms2 0 hc]
  obtain ⟨ess, hl, rfl⟩ := gm_nfs mode fe p fts tbl ms hn
  exact gm_zip_ctors_len ms ess hl

end Model

/-- **The elimination level decodes** at a well-formed store, from `st_mk_lparam` / `st_mk_lzero`'s answer
(`Leaf.resLv`: a level node), as P2's `GLive.elim` asks. -/
theorem gm_elim_decodeL {st : Store} (hwf : st.WF) {h : Handle} (hl : Leaf.LiveL st h) :
    (st.decodeL h).isSome := by
  unfold Leaf.LiveL at hl
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  exact ConLecheX86.Link.decodeL_isSome_of_view hwf hv

end ConLecheX86.Prove.F11.Dgen
