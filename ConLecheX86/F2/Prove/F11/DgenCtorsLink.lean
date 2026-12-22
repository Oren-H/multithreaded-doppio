import ConLecheX86.M4b.GenRec
import ConLecheX86.M3b.Runs
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.Dgen
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

/-- **The link of the classes and constructors made before `mc` to the input classes `ms` and the table `tbl`.** -/
def CtorsLink (ms : List TargetMajor) (tbl : List NestCtorNf) (ms2 : List TargetMajor)
    (ctors : List (List ClassCtor)) : Prop :=
  ms2.length = ms.length ∧ ctors.length = ms2.length ∧
    ∀ (c : Nat) (M' : TargetMajor), ms2[c]? = some M' →
      (∃ M : TargetMajor, ms[c]? = some M ∧ M' = { M with nfs := M'.nfs }) ∧ (∀ e ∈ M'.nfs, e ∈ tbl) ∧
        (ctors.getD c []).map (·.nF) = M'.ctors.map (·.2)

/-! ## The model's runs -/

section Runs

variable {I : IndCtx RState}

/-- `targetMajorNfs` keeps some of the table's entries. -/
theorem tmNfs_mem {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts pfvs : List Handle}
    {us : Handle} {ds : List Handle} {cs : List (CValH × Nat)} :
    ∀ (tbl : List NestCtorNf) (s s' : RState) (es : List NestCtorNf),
    @targetMajorNfsF2 RState I mode fe p fts pfvs us ds cs tbl s = .ok (es, s') → ∀ e ∈ es, e ∈ tbl
  | [], s, s', es, h => by
    simp only [targetMajorNfsF2] at h
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h
    intro e he
    cases he
  | e :: tbl, s, s', es, h => by
    simp only [targetMajorNfsF2] at h
    obtain ⟨rest, s1, h1, h2⟩ := ConLecheX86.Link.RM.bind_ok.mp h
    have ih := tmNfs_mem tbl s s1 rest h1
    split at h2
    · obtain ⟨b, s2, -, h4⟩ := ConLecheX86.Link.RM.bind_ok.mp h2
      split at h4
      · obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h4
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons.2 (Or.inl rfl)
        · exact List.mem_cons.2 (Or.inr (ih x hx))
      · obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h4
        exact fun x hx => List.mem_cons.2 (Or.inr (ih x hx))
    · obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h2
      exact fun x hx => List.mem_cons.2 (Or.inr (ih x hx))

/-- **`classesNfs` keeps every class but its `nfs`, and those are entries of the table.** -/
theorem nfs_link {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle}
    {tbl : List NestCtorNf} : ∀ (ms : List TargetMajor) (s s' : RState) (v : List TargetMajor),
    @classesNfsF2 RState I mode fe p fts tbl ms s = .ok (v, s') →
    v.length = ms.length ∧ ∀ (c : Nat) (M' : TargetMajor), v[c]? = some M' →
      (∃ M : TargetMajor, ms[c]? = some M ∧ M' = { M with nfs := M'.nfs }) ∧ ∀ e ∈ M'.nfs, e ∈ tbl
  | [], s, s', v, h => by
    simp only [classesNfsF2] at h
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h
    refine ⟨rfl, fun c M' hM => ?_⟩
    simp at hM
  | m :: ms, s, s', v, h => by
    simp only [classesNfsF2] at h
    obtain ⟨es, s1, h1, h2⟩ := ConLecheX86.Link.RM.bind_ok.mp h
    obtain ⟨rest, s2, h3, h4⟩ := ConLecheX86.Link.RM.bind_ok.mp h2
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h4
    obtain ⟨l1, l2⟩ := nfs_link ms s1 _ rest h3
    refine ⟨by simp [l1], fun c M' hM => ?_⟩
    cases c with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hM
      subst hM
      exact ⟨⟨m, rfl, rfl⟩, tmNfs_mem tbl s s1 es h1⟩
    | succ c =>
      simp only [List.getElem?_cons_succ] at hM ⊢
      exact l2 c M' hM

/-- `classCtorOf` answers the constructor's own field count. -/
theorem ctorOf_nF {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle}
    {rd : ClassRead} {ms : List TargetMajor} {c : Nat} {ctor : CValH × Nat} {s s' : RState} {x : ClassCtor}
    (h : @classCtorOfF2 RState I mode fe p fts rd ms c ctor s = .ok (x, s')) : x.nF = ctor.2 := by
  simp only [classCtorOfF2] at h
  obtain ⟨m, s1, -, h⟩ := ConLecheX86.Link.RM.bind_ok.mp h
  cases hes : List.filter (fun x => x.ctor == ctor.fst.name) m.nfs with
  | nil => rw [hes] at h; exact nomatch h
  | cons e0 tl =>
    rw [hes] at h
    dsimp only at h
    obtain ⟨q, s2, -, h⟩ := ConLecheX86.Link.RM.bind_ok.mp h
    obtain ⟨o, s3, -, h⟩ := ConLecheX86.Link.RM.bind_ok.mp h
    rcases o with _ | ⟨fvs, snd⟩
    · exact nomatch h
    · dsimp only at h
      obtain ⟨kinds, s4, -, h⟩ := ConLecheX86.Link.RM.bind_ok.mp h
      obtain ⟨u, s5, -, h⟩ := ConLecheX86.Link.RM.bind_ok.mp h
      obtain ⟨t0, s6, -, h⟩ := ConLecheX86.Link.RM.bind_ok.mp h
      obtain ⟨o2, s7, -, h⟩ := ConLecheX86.Link.RM.bind_ok.mp h
      rcases o2 with _ | tyD
      · exact nomatch h
      · obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h
        rfl

/-- `classCtorsOf` answers one generated constructor per constructor, with its field count. -/
theorem ctorsOf_nF {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle}
    {rd : ClassRead} {ms : List TargetMajor} {c : Nat} :
    ∀ (cs : List (CValH × Nat)) (s s' : RState) (xs : List ClassCtor),
    @classCtorsOfF2 RState I mode fe p fts rd ms c cs s = .ok (xs, s') → xs.map (·.nF) = cs.map (·.2)
  | [], s, s', xs, h => by
    simp only [classCtorsOfF2] at h
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h
    rfl
  | ctor :: cs, s, s', xs, h => by
    simp only [classCtorsOfF2] at h
    obtain ⟨x, s1, h1, h⟩ := ConLecheX86.Link.RM.bind_ok.mp h
    obtain ⟨ys, s2, h2, h⟩ := ConLecheX86.Link.RM.bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h
    rw [List.map_cons, List.map_cons, ctorOf_nF h1, ctorsOf_nF cs s1 _ ys h2]

/-- **`classesCtors` answers one list per class, with the class's constructors' field counts.** -/
theorem ctors_link {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle}
    {rd : ClassRead} {ms : List TargetMajor} : ∀ (L : List TargetMajor) (c : Nat) (s s' : RState)
    (u : List (List ClassCtor)),
    @classesCtorsF2 RState I mode fe p fts rd ms c L s = .ok (u, s') →
    u.length = L.length ∧ ∀ (i : Nat) (M : TargetMajor), L[i]? = some M → (u.getD i []).map (·.nF) = M.ctors.map (·.2)
  | [], c, s, s', u, h => by
    simp only [classesCtorsF2] at h
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h
    refine ⟨rfl, fun i M hM => ?_⟩
    simp at hM
  | m :: rest, c, s, s', u, h => by
    simp only [classesCtorsF2] at h
    obtain ⟨xs, s1, h1, h⟩ := ConLecheX86.Link.RM.bind_ok.mp h
    obtain ⟨xss, s2, h2, h⟩ := ConLecheX86.Link.RM.bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h
    obtain ⟨l1, l2⟩ := ctors_link rest (c + 1) s1 _ xss h2
    refine ⟨by simp [l1], fun i M hM => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hM
      subst hM
      exact ctorsOf_nF _ s s1 xs h1
    | succ i =>
      simp only [List.getElem?_cons_succ] at hM
      simpa using l2 i M hM

/-- **The link from the two runs** (`FormersDone`'s premises). -/
theorem ctorsLink_of {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle}
    {tbl : List NestCtorNf} {rd : ClassRead} {ms ms2 : List TargetMajor} {ctors : List (List ClassCtor)}
    {s s1 s2 : RState}
    (hN : @classesNfsF2 RState I mode fe p fts tbl ms s = .ok (ms2, s1))
    (hC : @classesCtorsF2 RState I mode fe p fts rd ms2 0 ms2 s1 = .ok (ctors, s2)) :
    CtorsLink ms tbl ms2 ctors := by
  obtain ⟨hl, hk⟩ := nfs_link ms s s1 ms2 hN
  obtain ⟨hcl, hc⟩ := ctors_link ms2 0 s1 s2 ctors hC
  exact ⟨hl, hcl, fun c M' hM => ⟨(hk c M' hM).1, (hk c M' hM).2, hc c M' hM⟩⟩

end Runs

/-! ## What region `ed` reads of it -/

/-- Class `c` of `ms2` has the constructors of class `c` of `ms`. -/
theorem CtorsLink.cls {ms ms2 : List TargetMajor} {tbl : List NestCtorNf} {ctors : List (List ClassCtor)}
    (hL : CtorsLink ms tbl ms2 ctors) {c : Nat} {M' : TargetMajor} (hM : ms2[c]? = some M') :
    ∃ M, ms[c]? = some M ∧ M' = { M with nfs := M'.nfs } ∧ M'.ctors = M.ctors := by
  obtain ⟨⟨M, hM1, hM2⟩, -, -⟩ := hL.2.2 c M' hM
  refine ⟨M, hM1, hM2, ?_⟩
  rw [hM2]

/-- Class `c`'s generated constructors are as many as its constructors. -/
theorem CtorsLink.len {ms ms2 : List TargetMajor} {tbl : List NestCtorNf} {ctors : List (List ClassCtor)}
    (hL : CtorsLink ms tbl ms2 ctors) {c : Nat} {M' : TargetMajor} (hM : ms2[c]? = some M') :
    (ctors.getD c []).length = M'.ctors.length := by
  have h := congrArg List.length (hL.2.2 c M' hM).2.2
  simpa using h

theorem CtorsLink.nF_cases {ms ms2 : List TargetMajor} {tbl : List NestCtorNf} {ctors : List (List ClassCtor)}
    (hL : CtorsLink ms tbl ms2 ctors) (c j : Nat) :
    ((ctors.getD c []).getD j default).nF = 0 ∨
      ∃ M ∈ ms, ∃ ct ∈ M.ctors, ((ctors.getD c []).getD j default).nF = ct.2 := by
  rcases hcc : ctors[c]? with _ | xs
  · left
    have hgd : ctors.getD c [] = [] := by rw [List.getD_eq_getElem?_getD, hcc]; rfl
    rw [hgd]
    rfl
  · have hc : c < ctors.length := (List.getElem?_eq_some_iff.1 hcc).1
    have hc2 : c < ms2.length := by rw [← hL.2.1]; exact hc
    have hM' : ms2[c]? = some ms2[c] := List.getElem?_eq_getElem hc2
    obtain ⟨M, hM, -, hct⟩ := hL.cls hM'
    have hmap := (hL.2.2 c _ hM').2.2
    have hgd : ctors.getD c [] = xs := by rw [List.getD_eq_getElem?_getD, hcc]; rfl
    rw [hgd] at hmap ⊢
    rcases hxj : xs[j]? with _ | y
    · left
      have hgj : xs.getD j default = default := by rw [List.getD_eq_getElem?_getD, hxj]; rfl
      rw [hgj]
      rfl
    · right
      have h1 : (xs.map (·.nF))[j]? = some y.nF := by rw [List.getElem?_map, hxj]; rfl
      rw [hmap, List.getElem?_map] at h1
      rcases hct' : (ms2[c]).ctors[j]? with _ | ct
      · rw [hct'] at h1; cases h1
      · rw [hct'] at h1
        refine ⟨M, List.mem_of_getElem? hM, ct, ?_, ?_⟩
        · rw [← hct]; exact List.mem_of_getElem? hct'
        · have hgj : xs.getD j default = y := by rw [List.getD_eq_getElem?_getD, hxj]; rfl
          rw [hgj]
          simp only [Option.map_some, Option.some.injEq] at h1
          exact h1.symm

end ConLecheX86.F2.Prove.F11.Dgen
