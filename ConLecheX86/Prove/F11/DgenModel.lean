-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.M4b.BlockTail
import ConLecheX86.M4b.Ovl

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.Prove.F11.Dgen

section Monad

variable {σ : Type}

/-! ## The monad: a successful bind is a successful first step and a successful rest -/

theorem gm_bind_ok {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {b : β}
    (h : (x >>= f) s = .ok (b, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok p => obtain ⟨a, s₁⟩ := p; intro h; exact ⟨a, s₁, rfl, h⟩

theorem gm_pure_ok {α : Type} {a b : α} {s s' : σ} (h : (pure a : AM σ α) s = .ok (b, s')) :
    b = a ∧ s' = s := by
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- **A successful `mapM` has one answer per element** (S8: `ms2.mapM (classFormerTy ..)`, `GOK.nformers`). -/
theorem gm_mapM_length {α β : Type} (f : α → AM σ β) :
    ∀ (xs : List α) {ys : List β} {s s' : σ}, xs.mapM f s = .ok (ys, s') → ys.length = xs.length
  | [], ys, s, s', h => by
    rw [List.mapM_nil] at h
    obtain ⟨rfl, -⟩ := gm_pure_ok h; rfl
  | x :: xs, ys, s, s', h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, s₁, -, h⟩ := gm_bind_ok h
    obtain ⟨zs, s₂, hz, h⟩ := gm_bind_ok h
    obtain ⟨rfl, -⟩ := gm_pure_ok h
    simp [gm_mapM_length f xs hz]

end Monad

section Stages

variable {σ : Type} {I : IndCtx σ}

/-! ## S2: `classStreamRecs`' value -/

/-- **The value of `classStreamRecs` is the recursors' constants**. -/
theorem gm_csr_val (mode : ConLeche.CheckMode) (fe : EnvV) :
    ∀ (rs : List RecShape) {v : List CValH} {s s' : σ},
      @classStreamRecs σ I mode fe rs s = .ok (v, s') → v = rs.map (·.cvR)
  | [], v, s, s', h => by
    simp only [classStreamRecs] at h
    exact (gm_pure_ok h).1
  | rc :: rcs, v, s, s', h => by
    simp only [classStreamRecs] at h
    obtain ⟨_, s₁, -, h⟩ := gm_bind_ok h
    obtain ⟨cvs, s₂, hc, h⟩ := gm_bind_ok h
    obtain ⟨rfl, -⟩ := gm_pure_ok h
    rw [gm_csr_val mode fe rcs hc]; rfl

/-! ## S5: `classesNfs` keeps the classes, fills their table entries -/

/-- **`classesNfs` answers one class per class, each the class with its table entries `es` filled in**: every
field but `nfs` kept (`ind`, `lvls`, `member`, `ds`, `pfvs`, `ctors`, ...). -/
theorem gm_nfs (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (fts : List Handle)
    (tbl : List NestCtorNf) :
    ∀ (ms : List TargetMajor) {ms2 : List TargetMajor} {s s' : σ},
      @classesNfs σ I mode fe p fts tbl ms s = .ok (ms2, s') →
        ∃ ess : List (List NestCtorNf), ess.length = ms.length ∧
          ms2 = List.zipWith (fun M es => { M with nfs := es }) ms ess
  | [], ms2, s, s', h => by
    simp only [classesNfs] at h
    obtain ⟨rfl, -⟩ := gm_pure_ok h
    exact ⟨[], rfl, rfl⟩
  | M :: ms, ms2, s, s', h => by
    simp only [classesNfs] at h
    obtain ⟨es, s₁, -, h⟩ := gm_bind_ok h
    obtain ⟨rest, s₂, hr, h⟩ := gm_bind_ok h
    obtain ⟨rfl, -⟩ := gm_pure_ok h
    obtain ⟨ess, hl, rfl⟩ := gm_nfs mode fe p fts tbl ms hr
    exact ⟨es :: ess, by simp [hl], rfl⟩

/-- **`|ms2| = |ms|`** (`Prog .fc`'s length, RD_NCLS the count of both). -/
theorem gm_nfs_length {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle}
    {tbl : List NestCtorNf} {ms ms2 : List TargetMajor} {s s' : σ}
    (h : @classesNfs σ I mode fe p fts tbl ms s = .ok (ms2, s')) : ms2.length = ms.length := by
  obtain ⟨ess, hl, rfl⟩ := gm_nfs mode fe p fts tbl ms h
  simp [List.length_zipWith, hl]

/-- **Class `c` of `ms2` is class `c` of `ms` with its table entries** (`ib_class_former_ty`'s `member`, `ind`,
`lvls`; the TMAJ records' fields). -/
theorem gm_nfs_get {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle}
    {tbl : List NestCtorNf} {ms ms2 : List TargetMajor} {s s' : σ}
    (h : @classesNfs σ I mode fe p fts tbl ms s = .ok (ms2, s')) (c : Nat) (hc : c < ms.length)
    (hc2 : c < ms2.length) : ms2[c] = { ms[c] with nfs := (ms2[c]).nfs } := by
  obtain ⟨ess, hl, rfl⟩ := gm_nfs mode fe p fts tbl ms h
  simp [List.getElem_zipWith]

/-- **Every class of `ms2` is a class of `ms` with its table entries.** -/
theorem gm_nfs_mem {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle}
    {tbl : List NestCtorNf} {ms ms2 : List TargetMajor} {s s' : σ}
    (h : @classesNfs σ I mode fe p fts tbl ms s = .ok (ms2, s')) :
    ∀ M2 ∈ ms2, ∃ M ∈ ms, M2 = { M with nfs := M2.nfs } := by
  intro M2 hM2
  obtain ⟨c, hc2, rfl⟩ := List.getElem_of_mem hM2
  have hc : c < ms.length := gm_nfs_length h ▸ hc2
  exact ⟨ms[c], List.getElem_mem hc, gm_nfs_get h c hc hc2⟩

/-! ## S6: `classesCtors`, one list per class -/

/-- `classCtorsOf` answers one generated constructor per constructor. -/
theorem gm_ctorsOf_length (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (fts : List Handle)
    (rd : ClassRead) (ms : List TargetMajor) (c : Nat) :
    ∀ (cs : List (CValH × Nat)) {xs : List ClassCtor} {s s' : σ},
      @classCtorsOf σ I mode fe p fts rd ms c cs s = .ok (xs, s') → xs.length = cs.length
  | [], xs, s, s', h => by
    simp only [classCtorsOf] at h
    obtain ⟨rfl, -⟩ := gm_pure_ok h; rfl
  | ct :: cs, xs, s, s', h => by
    simp only [classCtorsOf] at h
    obtain ⟨x, s₁, -, h⟩ := gm_bind_ok h
    obtain ⟨ys, s₂, hy, h⟩ := gm_bind_ok h
    obtain ⟨rfl, -⟩ := gm_pure_ok h
    simp [gm_ctorsOf_length mode fe p fts rd ms c cs hy]

/-- **`classesCtors` answers, per class of the walked list, one list with one generated constructor per
constructor** (`GOK.nctors`; the CCTL counts). -/
theorem gm_ctors_lengths (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (fts : List Handle)
    (rd : ClassRead) (ms : List TargetMajor) :
    ∀ (rest : List TargetMajor) (c : Nat) {xss : List (List ClassCtor)} {s s' : σ},
      @classesCtors σ I mode fe p fts rd ms c rest s = .ok (xss, s') →
        xss.map List.length = rest.map (·.ctors.length)
  | [], c, xss, s, s', h => by
    simp only [classesCtors] at h
    obtain ⟨rfl, -⟩ := gm_pure_ok h; rfl
  | M :: rest, c, xss, s, s', h => by
    simp only [classesCtors] at h
    obtain ⟨xs, s₁, hx, h⟩ := gm_bind_ok h
    obtain ⟨yss, s₂, hy, h⟩ := gm_bind_ok h
    obtain ⟨rfl, -⟩ := gm_pure_ok h
    simp [gm_ctorsOf_length mode fe p fts rd ms c M.ctors hx, gm_ctors_lengths mode fe p fts rd ms rest (c + 1) hy]

/-- **`|ctors| = |ms2|`** at the text's call `classesCtors .. rd ms2 0 ms2`. -/
theorem gm_ctors_length {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle}
    {rd : ClassRead} {ms rest : List TargetMajor} {c : Nat} {xss : List (List ClassCtor)} {s s' : σ}
    (h : @classesCtors σ I mode fe p fts rd ms c rest s = .ok (xss, s')) : xss.length = rest.length := by
  have := congrArg List.length (gm_ctors_lengths mode fe p fts rd ms rest c h)
  simpa using this

/-! ## S9, S10: the elimination level -/

theorem gm_elim_large (e : Handle) : @structElimLevel σ I e true = @internLNode σ I (.param e) := rfl

theorem gm_elim_small (e : Handle) : @structElimLevel σ I e false = @zeroLevel σ I := rfl

/-- `st_mk_lzero`'s model (`Leaf.mkLZeroK`: `zeroLevel`) is the small arm's `internLNode .zero`. -/
theorem gm_zeroLevel : @zeroLevel σ I = @internLNode σ I .zero := rfl

/-! ## S14: `classRecTysOk`, one generated constant per recursor -/

theorem gm_rto_length (mode : ConLeche.CheckMode) (fe : EnvV) (g : ClassGen) (k : Nat) :
    ∀ (rcs : List RecShape) (cvs : List CValH) (cs : List Nat) {v : List CValH} {s s' : σ},
      @classRecTysOk σ I mode fe g k rcs cvs cs s = .ok (v, s') →
        v.length = rcs.length ∧ rcs.length ≤ cvs.length ∧ rcs.length ≤ cs.length
  | [], cvs, cs, v, s, s', h => by
    simp only [classRecTysOk] at h
    obtain ⟨rfl, -⟩ := gm_pure_ok h
    simp
  | rc :: rcs, [], cs, v, s, s', h => by
    simp only [classRecTysOk] at h
    exact nomatch h
  | rc :: rcs, cv :: cvs, [], v, s, s', h => by
    simp only [classRecTysOk] at h
    exact nomatch h
  | rc :: rcs, cv :: cvs, c :: cs, v, s, s', h => by
    simp only [classRecTysOk] at h
    obtain ⟨x, s₁, -, h⟩ := gm_bind_ok h
    obtain ⟨xs, s₂, hx, h⟩ := gm_bind_ok h
    obtain ⟨rfl, -⟩ := gm_pure_ok h
    obtain ⟨h1, h2, h3⟩ := gm_rto_length mode fe g k rcs cvs cs hx
    simp only [List.length_cons]
    omega

/-- **`|cvGs.zip recCls| = |p.recs|`** after a successful `classRecTysOk`. -/
theorem gm_rto_zip_length {mode : ConLeche.CheckMode} {fe : EnvV} {g : ClassGen} {k : Nat}
    {rcs : List RecShape} {cvs : List CValH} {cs : List Nat} {v : List CValH} {s s' : σ}
    (h : @classRecTysOk σ I mode fe g k rcs cvs cs s = .ok (v, s')) : (v.zip cs).length = rcs.length := by
  obtain ⟨h1, -, h3⟩ := gm_rto_length mode fe g k rcs cvs cs h
  simp only [List.length_zip]; omega

end Stages

/-! ## S15, S17: the rule-less recursors pushed, and popped again -/

/-- `classFeR.go` conses one entry per pair on the overlay and appends one displaced row per pair. -/
theorem gm_feR_go (p : BlockShape) :
    ∀ (xs : List (CValH × Nat)) (m : Nat) (fe : EnvV) (prevs : List (Handle × Option CInfoH)),
      ∃ news ps, news.length = xs.length ∧ ps.length = xs.length ∧
        classFeR.go p m xs fe prevs = ({ fe with ovl := news ++ fe.ovl }, prevs ++ ps)
  | [], m, fe, prevs => ⟨[], [], rfl, rfl, by simp [classFeR.go]⟩
  | (cv, c) :: rest, m, fe, prevs => by
    obtain ⟨news, ps, hn, hp, he⟩ := gm_feR_go p rest (m + 1)
      (fe.push (.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) false [])) (prevs ++ [(cv.name, none)])
    refine ⟨news ++ [.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) false []], (cv.name, none) :: ps,
      by simp [hn], by simp [hp], ?_⟩
    simp only [classFeR.go]
    rw [he]
    simp [EnvV.push, EnvV.pushOvl, List.append_assoc]

/-- **The view of `classFeR`**: `fe` with one entry per pair of `cvGs.zip recCls` consed on its overlay, and one
displaced row per pair. -/
theorem gm_feR (p : BlockShape) (cvGs : List CValH) (recCls : List Nat) (fe : EnvV) :
    ∃ news ps, news.length = (cvGs.zip recCls).length ∧ ps.length = (cvGs.zip recCls).length ∧
      classFeR p cvGs recCls fe = ({ fe with ovl := news ++ fe.ovl }, ps) := by
  obtain ⟨news, ps, hn, hp, he⟩ := gm_feR_go p (cvGs.zip recCls) 0 fe []
  exact ⟨news, ps, hn, hp, by simpa [classFeR] using he⟩

/-- **S_OVL_N after `ib_class_fe_r`** is `k0 + |zip|`. -/
theorem gm_feR_ovl_length {p : BlockShape} {cvGs : List CValH} {recCls : List Nat} {fe feR : EnvV}
    {prevs : List (Handle × Option CInfoH)} (h : classFeR p cvGs recCls fe = (feR, prevs)) :
    feR.ovl.length = fe.ovl.length + (cvGs.zip recCls).length ∧ prevs.length = (cvGs.zip recCls).length := by
  obtain ⟨news, ps, hn, hp, he⟩ := gm_feR p cvGs recCls fe
  rw [he] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  refine ⟨?_, hp⟩
  simp [hn, Nat.add_comm]

/-- **`ovl_pop_to` at `k0 = |fe.ovl|`** (read at [168], before the pushes) gives the view `fe` back. -/
theorem gm_feR_popOvlTo {p : BlockShape} {cvGs : List CValH} {recCls : List Nat} {fe feR : EnvV}
    {prevs : List (Handle × Option CInfoH)} (h : classFeR p cvGs recCls fe = (feR, prevs)) :
    feR.popOvlTo fe.ovl.length = fe := by
  obtain ⟨news, ps, hn, hp, he⟩ := gm_feR p cvGs recCls fe
  rw [he] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  cases fe
  simp [EnvV.popOvlTo]

/-- **The view at the return is `fe`**: the model's pops of `prevs`, then `setFlags` (the
identity), undo `classFeR`'s pushes. -/
theorem gm_fe2 {p : BlockShape} {cvGs : List CValH} {recCls : List Nat} {fe feR : EnvV}
    {prevs : List (Handle × Option CInfoH)} (h : classFeR p cvGs recCls fe = (feR, prevs)) (a b : Bool) :
    (prevs.foldr (fun (n, prev) acc => acc.popTemp n prev) feR).setFlags a b = fe := by
  obtain ⟨news, ps, hn, hp, he⟩ := gm_feR p cvGs recCls fe
  rw [he] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  rw [EnvV.foldr_popTemp]
  cases fe
  simp [EnvV.setFlags, hn, hp]

/-- The same, at the pop the text makes: the model's `fe2` is `ovl_pop_to`'s view at `k0 = |fe.ovl|`. -/
theorem gm_fe2_popOvlTo {p : BlockShape} {cvGs : List CValH} {recCls : List Nat} {fe feR : EnvV}
    {prevs : List (Handle × Option CInfoH)} (h : classFeR p cvGs recCls fe = (feR, prevs)) (a b : Bool) :
    (prevs.foldr (fun (n, prev) acc => acc.popTemp n prev) feR).setFlags a b = feR.popOvlTo fe.ovl.length := by
  rw [gm_fe2 h, gm_feR_popOvlTo h]

/-! ## S12: the prefix, `|params| + |slots|` binders -/

section Prefix

variable {σ : Type} {I : IndCtx σ}

/-- The slots' binders: one per slot. -/
theorem gm_slotsGo_length (g : ClassGen) :
    ∀ (sls : List ClassSlot) (n : Nat) {r : List Handle} {s s' : σ},
      @ClassGen.prefixBinders.slotsGo σ I g n sls s = .ok (some r, s') → r.length = sls.length
  | [], n, r, s, s', h => by
    simp only [ClassGen.prefixBinders.slotsGo] at h
    have := (gm_pure_ok h).1
    cases this; rfl
  | sl :: sls, n, r, s, s', h => by
    rcases sl with key | ⟨c, C, ihs⟩
    · simp only [ClassGen.prefixBinders.slotsGo] at h
      obtain ⟨ty?, s₁, -, h⟩ := gm_bind_ok h
      cases ty? with
      | none =>
        have := (gm_pure_ok h).1
        cases this
      | some ty =>
        obtain ⟨rest?, s₂, hr, h⟩ := gm_bind_ok h
        cases rest? with
        | none =>
          have := (gm_pure_ok h).1
          cases this
        | some rest =>
          have := (gm_pure_ok h).1
          cases this
          simp [gm_slotsGo_length g sls (n + 1) hr]
    · simp only [ClassGen.prefixBinders.slotsGo] at h
      cases hf : (g.ctors.getD c []).find? (·.cv.name == C) with
      | none =>
        rw [hf] at h
        obtain ⟨ty?, s₁, -, h⟩ := gm_bind_ok h
        cases ty? with
        | none =>
          have := (gm_pure_ok h).1
          cases this
        | some ty =>
          obtain ⟨rest?, s₂, hr, h⟩ := gm_bind_ok h
          cases rest? with
          | none =>
            have := (gm_pure_ok h).1
            cases this
          | some rest =>
            have := (gm_pure_ok h).1
            cases this
            simp [gm_slotsGo_length g sls (n + 1) hr]
      | some x =>
        rw [hf] at h
        obtain ⟨ty?, s₁, -, h⟩ := gm_bind_ok h
        cases ty? with
        | none =>
          have := (gm_pure_ok h).1
          cases this
        | some ty =>
          obtain ⟨rest?, s₂, hr, h⟩ := gm_bind_ok h
          cases rest? with
          | none =>
            have := (gm_pure_ok h).1
            cases this
          | some rest =>
            have := (gm_pure_ok h).1
            cases this
            simp [gm_slotsGo_length g sls (n + 1) hr]

/-- **A prefix has `|params| + |slots|` binders**. -/
theorem gm_prefix_length {g : ClassGen} {pre : List Handle} {s s' : σ}
    (h : @ClassGen.prefixBinders σ I g s = .ok (some pre, s')) : pre.length = g.params.length + g.slots.length := by
  simp only [ClassGen.prefixBinders] at h
  obtain ⟨pbs, s₁, hp, h⟩ := gm_bind_ok h
  obtain ⟨sbs?, s₂, hs, h⟩ := gm_bind_ok h
  cases sbs? with
  | none =>
    have := (gm_pure_ok h).1
    cases this
  | some sbs =>
    have := (gm_pure_ok h).1
    cases this
    simp [gm_mapM_length _ g.params hp, gm_slotsGo_length g g.slots 0 hs]

end Prefix

end ConLecheX86.Prove.F11.Dgen
