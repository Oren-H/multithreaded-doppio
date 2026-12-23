-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4a.BlockRes
public import ConLeche.Verify.Cached.BlockPushes
public import ConLeche.Verify.Cached.PureRun
public import ConLeche.Verify.Cached.Scoped
public import ConLeche.Verify.Inductives.BlockInv
public import ConLeche.Verify.Inductives.BlockShapeInv
public import ConLeche.Verify.Inductives.GenRecRun

@[expose] public section

namespace ConLecheX86.Link.Ind

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Link.Kept

/-- A name the formers' environment finds is one of the environment below or a declared former's. -/
theorem consBlockInds_names_of {p₁ : ConLeche.BlockShape} {isRec : Bool} {cvs : List ConstantVal} {i : Nat}
    {env : Env} {n : Name} (h : ((ConLeche.consBlockInds p₁ isRec cvs i env).find? n).isSome = true) :
    (env.find? n).isSome = true ∨ ∃ cv ∈ cvs, cv.name = n := by
  obtain ⟨c, hc, rfl⟩ := Cached.find?_isSome_iff_mem.mp h
  rw [consBlockInds_consts'] at hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨⟨cv, j⟩, hx, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hc)
    exact .inr ⟨cv, List.fst_mem_of_mem_zipIdx hx, rfl⟩
  · exact .inl (Cached.find?_isSome_of_mem hc)

/-- A name the constructors' environment finds is one of the environment below or a constructor's. -/
theorem consBlockCtors_names_of {nP : Nat} {L : List (Name × List (ConstantVal × Nat))} {env : Env} {n : Name}
    (h : ((ConLeche.consBlockCtors nP L env).find? n).isSome = true) :
    (env.find? n).isSome = true ∨ ∃ g ∈ L, ∃ c ∈ g.2, c.1.name = n := by
  obtain ⟨c, hc, rfl⟩ := Cached.find?_isSome_iff_mem.mp h
  rw [consBlockCtors_eq] at hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨g, hg, hc⟩ := List.mem_flatMap.mp (List.mem_reverse.mp hc)
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact .inr ⟨g, hg, c', hc', rfl⟩
  · exact .inl (Cached.find?_isSome_of_mem hc)

/-- The environment with the recursors pushed without rules holds the environment below and the recursors. -/
theorem consBlockRecsBare_sub (p : ConLeche.BlockShape) : ∀ (L : List (ConstantVal × Nat)) (m : Nat) (env : Env),
    (∀ c ∈ env.consts, c ∈ (consBlockRecsBare p m L env).consts) ∧
      ∀ t ∈ L, ((consBlockRecsBare p m L env).find? t.1.name).isSome = true
  | [], _, _ => ⟨fun _ h => h, fun _ h => nomatch h⟩
  | (cv, k) :: L, m, env => by
    obtain ⟨h1, h2⟩ := consBlockRecsBare_sub p L (m + 1)
      ⟨.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) false [] :: env.consts, env.tables⟩
    refine ⟨fun c hc => h1 c (List.mem_cons_of_mem _ hc), fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Cached.find?_isSome_of_mem (h1 _ List.mem_cons_self)
    · exact h2 t ht

theorem blockRecs_mem {p : ConLeche.BlockShape} : ∀ {l : List ConLeche.RecShape} {rc : ConLeche.RecShape}, rc ∈ l →
    ∃ c ∈ ConLeche.blockRecs p l, c.name = rc.cvR.name
  | r :: l, rc, h => by
    simp only [ConLeche.blockRecs]
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨c, hc, hn⟩ := blockRecs_mem h
      exact ⟨c, List.mem_cons_of_mem _ hc, hn⟩

/-- **The environment a block leaves finds** the prefix's names, the formers', the constructors' and the
recursors'. -/
theorem pushDelta_block_find {P : Env} {p : ConLeche.BlockShape} {Q : List ProjTable} :
    (∀ n, (P.find? n).isSome = true → ((P.pushDelta (ConLeche.blockConstants p) Q).find? n).isSome = true) ∧
      (∀ m ∈ p.members, ((P.pushDelta (ConLeche.blockConstants p) Q).find? m.declared.name).isSome = true) ∧
      (∀ m ∈ p.members, ∀ c ∈ m.ctors,
        ((P.pushDelta (ConLeche.blockConstants p) Q).find? c.1.name).isSome = true) ∧
      ∀ rc ∈ p.recs, ((P.pushDelta (ConLeche.blockConstants p) Q).find? rc.cvR.name).isSome = true := by
  have hin : ∀ c ∈ ConLeche.blockConstants p, ∀ n, c.name = n →
      ((P.pushDelta (ConLeche.blockConstants p) Q).find? n).isSome = true := fun c hc n hn =>
    Cached.find?_isSome_iff_mem.mpr ⟨c, List.mem_append_left _ (List.mem_reverse.mpr hc), hn⟩
  refine ⟨fun n hn => Cached.find?_isSome_of_sub (fun c hc => List.mem_append_right _ hc) hn,
    fun m hm => ?_, fun m hm c hc => ?_, fun rc hrc => ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (List.mem_map_of_mem (f := (·.declared)) hm)
    refine hin (.indInfo m.declared (ConLeche.blockCapsAt p i (ConLeche.blockIsRec p)))
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(m.declared, i), ?_, rfl⟩))) _ rfl
    exact List.mk_mem_zipIdx_iff_getElem?.mpr hi
  · exact hin (.ctorInfo c.1 p.nP c.2 m.cvT.name) (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨(m.cvT.name, m.ctors), List.mem_map.mpr ⟨m, hm, rfl⟩,
        List.mem_map.mpr ⟨c, hc, rfl⟩⟩))) _ rfl
  · obtain ⟨c, hc, hn⟩ := blockRecs_mem (p := p) hrc
    exact hin c (List.mem_append_right _ hc) _ hn

theorem genRecCheck_out_names {mode : CheckMode} {fe : FEnv} {p : ConLeche.BlockShape} {nestedBit : Bool}
    {params : List Expr} {tbl : List ConLeche.NestCtorNf} {rd : ConLeche.ClassRead}
    {Ms₀ : List ConLeche.TargetMajor} {block : List ConstantInfo}
    {out : List (ConstantVal × ConLeche.TargetMajor × List Expr)}
    (h : ConLeche.genRecCheck (pureOps mode) fe p nestedBit params tbl rd Ms₀ block = .ok out) :
    ∀ o ∈ out, ∃ rc ∈ p.recs, o.1.name = rc.cvR.name := by
  obtain ⟨R⟩ := genRecCheck_run h
  obtain ⟨hlenG, hallG⟩ := classRecTysOk_run R.hcvGs
  obtain ⟨hlenO, hallO⟩ := classRecsRulesOk_run R.hrules
  intro o ho
  obtain ⟨i, hoi⟩ := List.getElem?_of_mem ho
  have hil : i < p.recs.length := by
    have := (List.getElem?_eq_some_iff.mp hoi).1; rw [hlenO] at this; omega
  obtain ⟨c, cvG, hc, hG, ⟨T⟩⟩ := hallG i p.recs[i] (List.getElem?_eq_getElem hil)
  obtain ⟨rhss, hoi', -⟩ := hallO i cvG c hG hc
  rw [hoi] at hoi'
  obtain rfl := Option.some.inj hoi'
  exact ⟨p.recs[i], List.getElem_mem _, by rw [T.hcvG]⟩

/-! ## The block's stored terms -/

/-- `blockRes` with the premise on the block's shape: what an accepted inductive
block stores resolves with `Char.ofNat` asked at a string literal, when the types and rules of the shape do. -/
theorem blockRes_shape {pins : List NatOpPinSet} {P : Env} {block : List ConstantInfo} {nP : Nat}
    {L : List ConstantInfo} {Q : List ProjTable} {p : ConLeche.BlockShape} (hwf : EnvWF P)
    (h : checkDeclKind (pureOps .verified) pins P (.indDecl block nP) = .ok (P.pushDelta L Q))
    (hp : ConLeche.readBlock nP block = .ok p)
    (hm : ∀ m ∈ p.members, ResT (P.pushDelta L Q) m.declared.type ∧
      ∀ c ∈ m.ctors, ResT (P.pushDelta L Q) c.1.type)
    (hr : ∀ rc ∈ p.recs, ResT (P.pushDelta L Q) rc.cvR.type ∧ ∀ r ∈ rc.rules, ResT (P.pushDelta L Q) r.rhs) :
    (∀ c ∈ L, ConstResT (P.pushDelta L Q) c) ∧ ∀ t ∈ Q, ∀ b ∈ t.bodies, ResT (P.pushDelta L Q) b := by
  have hwf' := kind_envWF hwf h
  have hcm : ∀ c ∈ L, c ∈ (P.pushDelta L Q).consts := fun c hc =>
    List.mem_append_left _ (List.mem_reverse.mpr hc)
  have htm : ∀ t ∈ Q, t ∈ (P.pushDelta L Q).tables := fun t ht =>
    List.mem_append_left _ (List.mem_reverse.mpr ht)
  cases hk : strLitKept (P.pushDelta L Q) with
  | true =>
    have hs := StoredResT.of_wf hwf' (.inl (strLitKept_charOfNat hk))
    exact ⟨fun c hc => hs.consts c (hcm c hc), fun t ht => hs.tables t (htm t ht)⟩
  | false =>
    obtain ⟨hpd, -, -⟩ := kind_pushes_fresh h
    obtain ⟨hL, hQ⟩ := pushDelta_inj hpd
    simp only [declConstants, declTables, hp] at hL hQ
    have hm' := fun m hmm => And.intro (noStrE_of_resolves hk (hm m hmm).1)
      fun c hc => noStrE_of_resolves hk ((hm m hmm).2 c hc)
    have hr' := fun rc hrc => And.intro (noStrE_of_resolves hk (hr rc hrc).1)
      fun r hrr => noStrE_of_resolves hk ((hr rc hrc).2 r hrr)
    refine ⟨fun c hc => constResT_of_noStr hwf' (hcm c hc) (noStr_blockConstants hm' hr' c (hL ▸ hc)),
      fun t ht b hbt => ?_⟩
    have hn : noStrE b = true := by
      rw [hQ] at ht
      cases hbT : ConLeche.blockTables p p.projMembers with
      | none => rw [hbT] at ht; exact nomatch ht
      | some Q' =>
        rw [hbT] at ht
        exact noStr_blockTables hbT (fun ms hms => (hm' ms (mem_projMembers hms)).2) t ht b hbt
    obtain ⟨-, -, h3⟩ := hwf'.tables t (htm t ht)
    obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp hbt
    exact resolves_of_noStrE hn (h3 i b hi).2.2.1

end ConLecheX86.Link.Ind
