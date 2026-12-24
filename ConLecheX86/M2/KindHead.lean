module

public import ConLecheX86.M2.KindRun
public import ConLecheX86.M2.Defs
public import ConLecheX86.M4a.HeadEnv
import ConLecheX86.M4a.CtorTeleRun
import ConLecheX86.M2.KindHeadTabs
import ConLecheX86.M2.Facts
import ConLeche.Kernel.Install
import ConLeche.Semantics.Bridge.Sound
import ConLeche.Semantics.Bridge.DeclRun
import ConLeche.Semantics.Inductives.DeclBlock
import ConLeche.Semantics.Bridge.Decl
import ConLeche.Semantics.Inductives.DeclBlockWF
import ConLeche.Verify.Cached.BlockPushes
import ConLeche.Verify.Extend.Inversions
import ConLeche.Verify.Inductives.BlockInv
import ConLeche.Verify.Inductives.BlockWF
import ConLeche.Verify.Inductives.DirectInv
import ConLeche.Verify.Inductives.RecStage
import ConLeche.Verify.ExceptBind
import ConLeche.Verify.Inductives.BlockShapeInv
import ConLeche.Verify.Cached.Scoped
import ConLeche.Verify.Cached.StreamIndex

public section

namespace ConLecheX86.Link.Kept

open ConLeche ConLeche.Verify ConLeche.Semantics ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.Kept

variable {pins : List NatOpPinSet} {E E' : Env} {d : Declaration}

/-- **What a block's own checks say of its names**: no former and no constructor takes a certified operation's name, no recursor a reserved one, and every
former's type, as declared, resolves before the block. -/
theorem block_names {block : List ConstantInfo} {nP : Nat} (h : checkDeclKind (pureOps .verified) pins E (.indDecl block nP) = .ok E') :
    ∃ p, readBlock nP block = .ok p ∧
      (∀ cv ∈ p.members.map (·.declared), natOpName cv.name = false ∧ cv.type.constsResolve E = true) ∧
      (∀ m ∈ p.members, ∀ c ∈ m.ctors, natOpName c.1.name = false) ∧
      (∀ rc ∈ p.recs, reservedRecName rc.cvR.name = false) := by
  simp only [checkDeclKind] at h
  by_cases hok : indParamsOk nP block = true
  case neg => rw [ite_eq_right hok] at h; exact nomatch h
  rw [ite_eq_left hok] at h
  cases hdf : readBlock nP block with
  | error e => rw [hdf] at h; exact nomatch h
  | ok p =>
  rw [hdf] at h
  obtain ⟨env₁, h1, -⟩ := exceptBind_ok h
  refine ⟨p, rfl, ?_⟩
  obtain ⟨ms, hms, hat, hdecl, hR⟩ := blockRun_of (readBlock_declared hdf) h1
  obtain ⟨-, -, -, isRec, envI, p₁, sortsss, ctx, holes, rd, Ms, kinds, nfs, pos, st, isorts, out, Q, hInd, hCt, -, -, -, -, -, -, hRec, -⟩ := hR
  obtain ⟨-, -, -, -, hctors⟩ := reduceMembers_inv (readBlock_declared hdf) hms
  have hmem : p₁.members = ms := checkBlockInds_members hInd
  have hrecs : p₁.recs = p.recs := by
    obtain ⟨_, _, _, _, _, -, hq, -⟩ := checkBlockInds_shape hInd
    rw [hq]; rfl
  refine ⟨fun cv hcv => ?_, fun m hm c hc => ?_, fun rc hrc => ?_⟩
  · rw [← hdecl] at hcv
    refine ⟨?_, ((checkBlockInds_declaredFacts (fun m hm => (hat m hm).declaredWF) hInd).1 cv hcv).2.2.1⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hcv
    rw [← (hat m hm).name]
    exact checkConstantVal_opName_false (checkBlockInds_checked hInd m hm)
  · have h2 : m.ctors ∈ ms.map (·.ctors) := by rw [hctors]; exact List.mem_map_of_mem hm
    obtain ⟨m', hm', he⟩ := List.mem_map.mp h2
    rw [← hmem] at hm'
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hm'
    obtain ⟨sortss, -, -, -, hall⟩ := hCt.2 i m' hi
    rw [← he] at hc
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
    obtain ⟨-, sorts, -, hrun⟩ := hall j c c hj hj
    exact checkConstantVal_opName_false hrun.1.2
  · rw [← hrecs] at hrc
    unfold checkBlockRec genRecCheck at hRec
    obtain ⟨u, hu, -⟩ := exceptBind_ok hRec
    cases u
    have := List.all_eq_true.mp (targetRecPins_inv hu).unreserved rc hrc
    exact eq_of_beq (by simpa using this)

/-- **What a block installs, by kind**: a former as declared, a constructor, or a recursor. -/
theorem mem_blockConstants {p : BlockShape} {c : ConstantInfo} (h : c ∈ blockConstants p) :
    (∃ cv caps, c = .indInfo cv caps ∧ cv ∈ p.members.map (·.declared)) ∨
      (∃ m ∈ p.members, ∃ x ∈ m.ctors, c = .ctorInfo x.1 p.nP x.2 m.cvT.name) ∨
      (∃ rc ∈ p.recs, c.name = rc.cvR.name ∧ ∃ cv mI rP isK rules, c = .recInfo cv mI rP isK rules) := by
  unfold blockConstants at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · unfold blockFormers at h
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact .inl ⟨_, _, rfl, fst_mem_of_mem_zipIdx hx⟩
    · unfold blockCtors at h
      obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp h
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hg
      exact .inr (.inl ⟨m, hm, x, hx, rfl⟩)
  · refine .inr (.inr ?_)
    have key : ∀ {l : List RecShape}, c ∈ blockRecs p l → ∃ rc ∈ l, c.name = rc.cvR.name ∧ ∃ cv mI rP isK rules, c = .recInfo cv mI rP isK rules := by
      intro l
      induction l with
      | nil => intro h; exact nomatch h
      | cons rc rest ih =>
        intro h
        simp only [blockRecs, List.mem_cons] at h
        rcases h with rfl | h
        · exact ⟨rc, List.mem_cons_self, rfl, _, _, _, _, _, rfl⟩
        · obtain ⟨rc', h1, h2⟩ := ih h
          exact ⟨rc', List.mem_cons_of_mem _ h1, h2⟩
    exact key h

theorem find_push {n : Name} {c : ConstantInfo} (h : checkDeclKind (pureOps .verified) pins E d = .ok E') (hf : E'.find? n = some c) :
    (c ∈ declConstants d ∧ c.name = n) ∨ E.find? n = some c := by
  obtain ⟨hp, -, -⟩ := kind_pushes_fresh h
  rw [hp, find?_pushDelta] at hf
  cases hl : (declConstants d).reverse.find? (·.name == n) with
  | some c' =>
    rw [hl] at hf
    obtain rfl : c' = c := Option.some.inj hf
    exact .inl ⟨List.mem_reverse.mp (List.mem_of_find?_eq_some hl), by simpa using List.find?_some hl⟩
  | none => rw [hl] at hf; exact .inr hf

/-- What was found before a record is found behind it. -/
theorem find_kept {n : Name} {c : ConstantInfo} (h : checkDeclKind (pureOps .verified) pins E d = .ok E') (hf : E.find? n = some c) :
    E'.find? n = some c := by
  obtain ⟨hp, -, hfr⟩ := kind_pushes_fresh h
  rw [hp, find?_pushDelta_of_not (fun c' hc he => by rw [← he, hfr c' hc] at hf; exact nomatch hf)]
  exact hf

private theorem quot_opName (k : QuotKind) (cv : ConstantVal) : natOpName (quotAt k cv).name = false := by
  rw [quotAt_name]; exact (quotPin_names k).1

theorem declConstants_ops (h : checkDeclKind (pureOps .verified) pins E d = .ok E') {c : ConstantInfo} (hc : c ∈ declConstants d)
    (hn : natOpName c.name = true) : ∃ cv v hint, c = .defnInfo cv v hint := by
  cases d with
  | defnDecl cv value hint =>
    simp only [declConstants, List.mem_singleton] at hc
    exact ⟨cv, value, hint, hc⟩
  | thmDecl cv value =>
    simp only [declConstants, List.mem_singleton] at hc
    subst hc
    have := checkConstantVal_opName_false (checkDeclKind_thm_ccv h)
    exact absurd hn (by rw [show (ConstantInfo.thmInfo cv).name = cv.name from rfl, this]; decide)
  | opaqueDecl cv value =>
    simp only [declConstants, List.mem_singleton] at hc
    subst hc
    have := (declOpaqueRun_of h).1
    exact absurd hn (by rw [show (ConstantInfo.axiomInfo cv).name = cv.name from rfl, this]; decide)
  | axiomDecl cv =>
    simp only [declConstants] at hc
    split at hc
    · rw [List.mem_singleton] at hc; subst hc
      exact absurd hn (by rw [quot_opName]; decide)
    · next hq =>
      split at hc
      · exact nomatch hc
      · rw [List.mem_singleton] at hc; subst hc
        have := checkConstantVal_opName_false (checkDeclKind_axiom_ccv h hq)
        exact absurd hn (by rw [show (ConstantInfo.axiomInfo cv).name = cv.name from rfl, this]; decide)
  | quotDecl k cv =>
    simp only [declConstants, List.mem_singleton] at hc
    subst hc
    exact absurd hn (by rw [quot_opName]; decide)
  | indDecl block nP =>
    obtain ⟨p, hp, h1, h2, h3⟩ := block_names h
    simp only [declConstants, hp] at hc
    rcases mem_blockConstants hc with ⟨cv, caps, rfl, hm⟩ | ⟨m, hm, x, hx, rfl⟩ | ⟨rc, hrc, hname, -⟩
    · exact absurd hn (by rw [show (ConstantInfo.indInfo cv caps).name = cv.name from rfl, (h1 cv hm).1]; decide)
    · exact absurd hn (by rw [show (ConstantInfo.ctorInfo x.1 p.nP x.2 m.cvT.name).name = x.1.name from rfl, h2 m hm x hx]; decide)
    · have hr := h3 rc hrc
      rw [← hname] at hr
      simp only [reservedRecName, Bool.or_eq_false_iff] at hr
      have : natOpName c.name = false := by
        simp only [natOpName, Bool.or_eq_false_iff]
        exact ⟨⟨⟨hr.1.1.1.1.1.1.2, hr.1.1.1.1.1.2⟩, hr.1.1.1.1.2⟩, hr.1.1.1.2⟩
      exact absurd hn (by rw [this]; decide)

/-- **The step keeps 'an operation's name is a definition's'.** -/
theorem kind_headOps (hE : ∀ n c, E.find? n = some c → natOpName n = true → ∃ cv v hint, c = .defnInfo cv v hint)
    (h : checkDeclKind (pureOps .verified) pins E d = .ok E') :
    ∀ n c, E'.find? n = some c → natOpName n = true → ∃ cv v hint, c = .defnInfo cv v hint := by
  intro n c hf hn
  rcases find_push h hf with ⟨hc, rfl⟩ | hf
  · exact declConstants_ops h hc hn
  · exact hE n c hf hn

/-! ## The three names of `Nat` -/

/-- A record that brings two constants of different names is a block. -/
private theorem ind_of_two {c₁ c₂ : ConstantInfo} (h1 : c₁ ∈ declConstants d) (h2 : c₂ ∈ declConstants d) (hne : c₁.name ≠ c₂.name) :
    ∃ block nP, d = .indDecl block nP := by
  cases d with
  | indDecl block nP => exact ⟨block, nP, rfl⟩
  | axiomDecl cv =>
    exfalso
    simp only [declConstants] at h1 h2
    split at h1
    · next hq =>
      rw [ite_eq_left hq] at h2
      rw [List.mem_singleton] at h1 h2; exact hne (by rw [h1, h2])
    · next hq =>
      rw [ite_eq_right hq] at h2
      split at h1
      · exact nomatch h1
      · next hs =>
        rw [ite_eq_right hs] at h2
        rw [List.mem_singleton] at h1 h2; exact hne (by rw [h1, h2])
  | _ =>
    exfalso
    simp only [declConstants, List.mem_singleton] at h1 h2
    exact hne (by rw [h1, h2])

/-- The three names, by a constant's shape: `Nat`'s type is a sort, `Nat.zero`'s is `Nat`, `Nat.succ`'s is `Nat → Nat`. -/
private theorem shape_nat {c : ConstantInfo} (hs : litShapeOk c = true) (hn : c.name = natName) : c.toConstantVal.type = .sort (.succ .zero) := by
  unfold litShapeOk at hs
  rw [ite_eq_left hn] at hs
  simp only [natIndOk, Bool.and_eq_true, beq_iff_eq] at hs
  exact hs.2

private theorem shape_zero {c : ConstantInfo} (hs : litShapeOk c = true) (hn : c.name = natZeroName) : c.toConstantVal.type = .const natName [] := by
  unfold litShapeOk at hs
  rw [ite_eq_right (by rw [hn]; decide), ite_eq_left hn] at hs
  simp only [natZeroOk, Bool.and_eq_true, beq_iff_eq] at hs
  exact hs.2

private theorem shape_succ {c : ConstantInfo} (hs : litShapeOk c = true) (hn : c.name = natSuccName) :
    c.toConstantVal.type = .forallE (.const natName []) (.const natName []) := by
  unfold litShapeOk at hs
  rw [ite_eq_right (by rw [hn]; decide), ite_eq_right (by rw [hn]; decide), ite_eq_left hn] at hs
  simp only [natSuccOk, Bool.and_eq_true] at hs
  obtain ⟨-, hs⟩ := hs
  split at hs
  · next c1 c2 heq =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    rw [heq, hs.1, hs.2]
  · exact nomatch hs

/-- **The step keeps the kinds of `Nat`'s three names.** -/
theorem kind_natKinds (hK : NatKinds E) (hwf : EnvWF E) (hT : natTrioB E = true) (h : checkDeclKind (pureOps .verified) pins E d = .ok E')
    (hT' : natTrioB E' = true) : NatKinds E' := by
  have hwf' := kind_envWF hwf h
  by_cases hold : (E.find? natName).isSome = true ∨ (E.find? natZeroName).isSome = true ∨ (E.find? natSuccName).isSome = true
  · obtain ⟨o1, o2, o3⟩ := natTrio_of_B hT hold
    obtain ⟨c1, e1⟩ := Option.isSome_iff_exists.mp o1
    obtain ⟨c2, e2⟩ := Option.isSome_iff_exists.mp o2
    obtain ⟨c3, e3⟩ := Option.isSome_iff_exists.mp o3
    refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
    · rw [find_kept h e1] at hc; exact Option.some.inj hc ▸ hK.1 c1 e1
    · rw [find_kept h e2] at hc; exact Option.some.inj hc ▸ hK.2.1 c2 e2
    · rw [find_kept h e3] at hc; exact Option.some.inj hc ▸ hK.2.2 c3 e3
  have hn1 : E.find? natName = none := by
    cases hf : E.find? natName with
    | none => rfl
    | some _ => exact absurd (.inl (by rw [hf]; rfl)) hold
  have new : ∀ {n : Name} {c : ConstantInfo}, (n = natName ∨ n = natZeroName ∨ n = natSuccName) → E'.find? n = some c →
      c ∈ declConstants d ∧ c.name = n := by
    intro n c hn hc
    rcases find_push h hc with hnew | ho
    · exact hnew
    · exfalso
      rcases hn with rfl | rfl | rfl
      · exact hold (.inl (by rw [ho]; rfl))
      · exact hold (.inr (.inl (by rw [ho]; rfl)))
      · exact hold (.inr (.inr (by rw [ho]; rfl)))
  have blk : ∀ {n : Name} {c : ConstantInfo}, (n = natName ∨ n = natZeroName ∨ n = natSuccName) → E'.find? n = some c →
      ∃ block nP, d = .indDecl block nP := by
    intro n c hn hc
    obtain ⟨o1, o2, -⟩ := natTrio_of_B hT' (by rcases hn with rfl | rfl | rfl <;> simp [hc])
    obtain ⟨c1, e1⟩ := Option.isSome_iff_exists.mp o1
    obtain ⟨c2, e2⟩ := Option.isSome_iff_exists.mp o2
    obtain ⟨m1, r1⟩ := new (.inl rfl) e1
    obtain ⟨m2, r2⟩ := new (.inr (.inl rfl)) e2
    exact ind_of_two m1 m2 (by rw [r1, r2]; decide)
  have shape : ∀ {n : Name} {c : ConstantInfo}, E'.find? n = some c → litShapeOk c = true := fun hc => hwf'.shapes _ (Env.find?_mem hc)
  have noFormer : ∀ {n : Name} {c : ConstantInfo}, (n = natZeroName ∨ n = natSuccName) → E'.find? n = some c → ∃ cv nP nF T, c = .ctorInfo cv nP nF T := by
    intro n c hn hc
    have hn' : n = natName ∨ n = natZeroName ∨ n = natSuccName := .inr hn
    obtain ⟨block, nP, rfl⟩ := blk hn' hc
    obtain ⟨hm, hname⟩ := new hn' hc
    obtain ⟨p, hp, h1, -, h3⟩ := block_names h
    simp only [declConstants, hp] at hm
    rcases mem_blockConstants hm with ⟨cv, caps, rfl, hcv⟩ | ⟨m, -, x, -, rfl⟩ | ⟨rc, hrc, hr, -⟩
    · exfalso
      have hres := (h1 cv hcv).2
      have hty : cv.type.constsResolve E = false := by
        rcases hn with rfl | rfl
        · have := shape_zero (shape hc) hname
          rw [show cv.type = .const natName [] from this]
          simp [Expr.constsResolve, hn1]
        · have := shape_succ (shape hc) hname
          rw [show cv.type = .forallE (.const natName []) (.const natName []) from this]
          simp [Expr.constsResolve, hn1]
      rw [hty] at hres; exact nomatch hres
    · exact ⟨_, _, _, _, rfl⟩
    · exfalso
      have := h3 rc hrc
      rw [← hr, hname] at this
      rcases hn with rfl | rfl <;> revert this <;> decide
  refine ⟨fun c hc => ?_, fun c hc => noFormer (.inl rfl) hc, fun c hc => noFormer (.inr rfl) hc⟩
  obtain ⟨block, nP, rfl⟩ := blk (.inl rfl) hc
  obtain ⟨hm, hname⟩ := new (.inl rfl) hc
  obtain ⟨p, hp, -, -, h3⟩ := block_names h
  simp only [declConstants, hp] at hm
  rcases mem_blockConstants hm with ⟨cv, caps, rfl, -⟩ | ⟨m, -, x, -, rfl⟩ | ⟨rc, hrc, hr, -⟩
  · exact ⟨_, _, rfl⟩
  · exfalso
    obtain ⟨us, hu⟩ := hwf'.ctors _ (Env.find?_mem hc) _ _ _ _ rfl
    have hty := shape_nat (shape hc) hname
    rw [show x.1.type = .sort (.succ .zero) from hty] at hu
    simp [Expr.piResult, Expr.getAppFn] at hu
  · exfalso
    have := h3 rc hrc
    rw [← hr, hname] at this
    revert this; decide

/-! ## The types of the stored constructors -/

/-- **An accepted block's constructors have the fact `CtorTeleAt`** at every environment that finds the block's own constants. -/
private theorem block_teles {block : List ConstantInfo} {nP : Nat} (h : checkDeclKind (pureOps .verified) pins E (.indDecl block nP) = .ok E')
    (hf : ∀ c ∈ declConstants (.indDecl block nP), E'.find? c.name = some c) {cv : ConstantVal} {nP' nF : Nat} {T : Name}
    (hc : .ctorInfo cv nP' nF T ∈ declConstants (.indDecl block nP)) : CtorTeleAt E' cv (nP' + nF) T := by
  simp only [checkDeclKind] at h
  by_cases hok : indParamsOk nP block = true
  case neg => rw [ite_eq_right hok] at h; exact nomatch h
  rw [ite_eq_left hok] at h
  cases hdf : readBlock nP block with
  | error e => rw [hdf] at h; exact nomatch h
  | ok p =>
  rw [hdf] at h
  obtain ⟨env₁, h1, -⟩ := exceptBind_ok h
  have hd := readBlock_declared hdf
  obtain ⟨-, -, -, hlps, -⟩ := readBlock_inv hdf
  obtain ⟨ms, hms, hat, hdecl, hR⟩ := blockRun_of hd h1
  obtain ⟨-, -, -, isRec, envI, p₁, sortsss, ctx, holes, rd, Ms, kinds, nfs, pos, st, isorts, out, Q, hInd, hCt, -⟩ := hR
  obtain ⟨-, -, hnames, -, hctors⟩ := reduceMembers_inv hd hms
  simp only [declConstants, hdf] at hc hf
  rcases mem_blockConstants hc with ⟨_, _, he, -⟩ | ⟨m, hm, x, hx, he⟩ | ⟨_, _, -, _, _, _, _, _, he⟩
  · exact nomatch he
  · injection he with e1 e2 e3 e4
    subst e1 e2 e3 e4
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
    have hat' : ∀ {β : Type} (f : MemberShape → β), ms.map f = p.members.map f → ms[i]?.map f = some (f m) := by
      intro β f hfm
      rw [← List.getElem?_map, hfm, List.getElem?_map, hi]; rfl
    obtain ⟨m', hi', hd'⟩ := Option.map_eq_some_iff.mp (hat' (·.declared) hdecl)
    have hc' : m'.ctors = m.ctors := by have := hat' (·.ctors) hctors; rw [hi'] at this; exact Option.some.inj this
    have hn' : m'.cvT.name = m.cvT.name := by have := hat' (·.cvT.name) hnames; rw [hi'] at this; exact Option.some.inj this
    have hm' : m' ∈ ms := List.mem_of_getElem? hi'
    have hl : ∀ y ∈ ms, y.cvT.levelParams = p.lps := by
      intro y hy
      have h2 : y.declared ∈ p.members.map (·.declared) := by rw [← hdecl]; exact List.mem_map_of_mem hy
      obtain ⟨z, hz, hzy⟩ := List.mem_map.mp h2
      rw [(hat y hy).lps, ← hzy, hd z hz]
      exact hlps z hz
    have hl' : ({ p with members := ms } : BlockShape).lps = p.lps := by
      cases hmp : ms with
      | nil => rw [hmp] at hm'; exact nomatch hm'
      | cons y ys => exact hl y (hmp ▸ List.mem_cons_self)
    have hmF : ConstantInfo.indInfo m.declared (blockCapsAt p i (blockIsRec p)) ∈ blockConstants p := by
      unfold blockConstants blockFormers
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(m.declared, i), ?_, rfl⟩))
      exact List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_map, hi]; rfl)
    have hF := hf _ hmF
    have hF' : E'.find? m'.cvT.name = some (.indInfo m'.declared (blockCapsAt p i (blockIsRec p))) := by
      rw [hn', hd', ← hd m hm]; exact hF
    have := (ctorTeleAt_of_run hInd hat (fun y hy => (hl y hy).trans hl'.symm) hCt hm' (hc' ▸ hx) hF' (fun hz => by
      rw [blockCapsAt_neverZero, List.getD_eq_getElem?_getD, hi, Option.getD_some] at hz
      rw [hd']; exact hz)).1
    rw [hn'] at this
    exact this
  · exact nomatch he

/-- No block takes a reserved name but a pinned block, and none of those is `Quot`'s. -/
private theorem block_noQuot {block : List ConstantInfo} {nP : Nat} (hb : basisNamesOk (.indDecl block nP) = true) {c : ConstantInfo} (hc : c ∈ block) :
    c.name ≠ quotName := by
  intro hn
  unfold basisNamesOk at hb
  dsimp only at hb
  split at hb
  · next kind hk =>
    unfold basisNameHit at hk
    have h1 := List.find?_some hk
    have h2 := List.mem_of_find?_eq_some hk
    have h3 : quotName ∈ block.map (·.name) := hn ▸ List.mem_map_of_mem hc
    rw [← eq_of_beq h1] at h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl | rfl <;> revert h3 <;> decide
  · have := List.all_eq_true.mp hb c hc
    rw [hn] at this
    exact absurd this (by decide)

/-- **The step keeps `Quot`'s clause.** -/
theorem kind_quot (hE : ∀ cv caps, E.find? quotName = some (.indInfo cv caps) → caps.neverZero = false)
    (h : checkDeclKind (pureOps .verified) pins E d = .ok E') (hb : basisNamesOk d = true) :
    ∀ cv caps, E'.find? quotName = some (.indInfo cv caps) → caps.neverZero = false := by
  intro cv caps hf
  rcases find_push h hf with ⟨hm, hn⟩ | hf
  · cases d with
    | indDecl block nPd =>
      exfalso
      simp only [declConstants] at hm
      split at hm
      · next p hp =>
        rcases mem_blockConstants hm with ⟨_, _, he, hmem⟩ | ⟨_, _, _, _, he⟩ | ⟨_, _, -, _, _, _, _, _, he⟩
        · injection he with e1 e2
          subst e1
          obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hmem
          obtain ⟨b, hb', hbn⟩ := (readBlock_names hp).1 m hm'
          exact block_noQuot hb hb' (hbn.trans hn)
        · exact nomatch he
        · exact nomatch he
      · exact nomatch hm
    | axiomDecl cv' =>
      exfalso
      simp only [declConstants] at hm
      split at hm
      · rw [List.mem_singleton] at hm
        unfold quotAt at hm
        generalize quotLifted .sound cv' = b at hm
        cases b <;> exact nomatch hm
      · split at hm
        · exact nomatch hm
        · rw [List.mem_singleton] at hm; exact nomatch hm
    | quotDecl k cv' =>
      simp only [declConstants, List.mem_singleton] at hm
      unfold quotAt at hm
      generalize quotLifted k cv' = b at hm
      cases b <;> cases k <;> first
        | (change _ = ConstantInfo.indInfo _ _ at hm
           injection hm with _ hc
           subst hc; rfl)
        | exact nomatch hm
    | _ => simp only [declConstants, List.mem_singleton] at hm; exact nomatch hm
  · exact hE cv caps hf

/-- **The step keeps the fact of the stored constructors' types.** -/
theorem kind_ctorTele (hE : CtorTele E) (hQ : ∀ cv caps, E.find? quotName = some (.indInfo cv caps) → caps.neverZero = false)
    (h : checkDeclKind (pureOps .verified) pins E d = .ok E') : CtorTele E' := by
  refine hE.grow (fun n ci hf => find_kept h hf) fun c cv nP nF T h0 hc => ?_
  rcases find_push h hc with ⟨hm, -⟩ | h1
  · cases d with
    | indDecl block nPd =>
      refine .inl (block_teles h (fun c' hc' => ?_) hm)
      obtain ⟨hp, hnd, -⟩ := kind_pushes_fresh h
      rw [hp, find?_pushDelta, find?_reverse_of_nodup ConstantInfo.name c'.name hnd, find?_self_of_nodup hnd hc']
      rfl
    | axiomDecl cv' =>
      simp only [declConstants] at hm
      split at hm
      · rw [List.mem_singleton] at hm
        unfold quotAt at hm
        generalize quotLifted .sound cv' = b at hm
        cases b <;> exact nomatch hm
      · split at hm
        · exact nomatch hm
        · rw [List.mem_singleton] at hm; exact nomatch hm
    | quotDecl k cv' =>
      have hpre : quotPredsOk E.find? k = true := (declQuotRunOf h).2.1
      simp only [declConstants, List.mem_singleton] at hm
      unfold quotAt at hm
      generalize quotLifted k cv' = b at hm
      have hk : k = .ctor ∧ T = quotName := by
        cases b <;> cases k <;> first
          | (change _ = ConstantInfo.ctorInfo _ _ _ _ at hm
             injection hm with _ _ _ hT
             exact ⟨rfl, hT⟩)
          | exact nomatch hm
      obtain ⟨rfl, rfl⟩ := hk
      obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hpre
      exact .inr ⟨ci, find_kept h hci, fun cv caps he => hQ cv caps (he ▸ hci)⟩
    | _ => simp only [declConstants, List.mem_singleton] at hm; exact nomatch hm
  · rw [h0] at h1; exact nomatch h1

/-- **The step keeps the facts of an environment's names**, given the new environment's tables' own (`kind_headTabs`). -/
theorem kind_headEnv_of (hH : HeadEnv E) (hwf : EnvWF E) (hT : natTrioB E = true) (h : checkDeclKind (pureOps .verified) pins E d = .ok E')
    (hT' : natTrioB E' = true) (hb : basisNamesOk d = true)
    (tabs : NatKinds E' → ∀ t ∈ E'.tables, t.ctor ≠ natSuccName ∧
      ∃ cv caps, E'.find? t.structName = some (.indInfo cv caps) ∧ cv.levelParams.length = t.levelParams.length) : HeadEnv E' :=
  have hN := kind_natKinds hH.nat hwf hT h hT'
  { tab := kind_tabCtor hH.tab h
    ops := kind_headOps hH.ops h
    nat := hN
    tabs := tabs hN
    tele := kind_ctorTele hH.tele hH.quot h
    quot := kind_quot hH.quot h hb }

/-- **The step keeps the facts of an environment's names.** -/
theorem kind_headEnv (hH : HeadEnv E) (hwf : EnvWF E) (hT : natTrioB E = true) (h : checkDeclKind (pureOps .verified) pins E d = .ok E')
    (hT' : natTrioB E' = true) (hb : basisNamesOk d = true) : HeadEnv E' :=
  kind_headEnv_of hH hwf hT h hT' hb (kind_headTabs hH.tabs hwf hT h hT')

end ConLecheX86.Link.Kept
