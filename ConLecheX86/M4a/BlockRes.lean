-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4a.ConstRes
public import ConLecheX86.M2.KindRun
import ConLeche.Verify.Inductives.BlockShapeInv

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Link.Kept

/-! ## What is read off a term without a string literal has none -/

/-- Where no string literal counts as resolved, a resolved term holds none. -/
theorem noStrE_of_resolves {env : Env} (hk : strLitKept env = false) : ∀ {e : Expr}, resolves env e = true →
    noStrE e = true := by
  intro e
  induction e with
  | bvar | sort | const => intro _; rfl
  | lit l =>
    cases l with
    | natVal n | byteArrayVal b => intro _; rfl
    | strVal s => intro h; rw [resolves, hk] at h; exact nomatch h
  | fvar i ty ih => exact ih
  | app f a ihf iha =>
    simp only [noStrE, resolves, Bool.and_eq_true]
    exact fun h => ⟨ihf h.1, iha h.2⟩
  | lam ty b iht ihb | forallE ty b iht ihb =>
    simp only [noStrE, resolves, Bool.and_eq_true]
    exact fun h => ⟨iht h.1, ihb h.2⟩
  | letE ty v b iht ihv ihb =>
    simp only [noStrE, resolves, Bool.and_eq_true]
    exact fun h => ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj s i e ih =>
    simp only [noStrE, resolves, Bool.and_eq_true]
    exact fun h => ih h.2

theorem noStrE_liftLooseBVars (n : Nat) : ∀ (e : Expr) (c : Nat), noStrE (e.liftLooseBVars n c) = noStrE e := by
  intro e
  induction e with
  | bvar i => intro c; simp only [Expr.liftLooseBVars]; split <;> rfl
  | sort | const | lit | fvar => intro c; rfl
  | app f a ihf iha => intro c; simp only [Expr.liftLooseBVars, noStrE, ihf, iha]
  | lam ty b iht ihb | forallE ty b iht ihb => intro c; simp only [Expr.liftLooseBVars, noStrE, iht, ihb]
  | letE ty v b iht ihv ihb => intro c; simp only [Expr.liftLooseBVars, noStrE, iht, ihv, ihb]
  | proj s i e ih => intro c; simp only [Expr.liftLooseBVars, noStrE, ih]

theorem noStrE_instantiate1 {v : Expr} (hv : noStrE v = true) : ∀ {e : Expr} {d : Nat}, noStrE e = true →
    noStrE (e.instantiate1 v d) = true := by
  intro e
  induction e with
  | bvar i =>
    intro d _
    simp only [Expr.instantiate1]
    split
    · exact hv
    · split <;> rfl
  | sort | const | lit | fvar => intro d h; exact h
  | app f a ihf iha =>
    intro d; simp only [Expr.instantiate1, noStrE, Bool.and_eq_true]; exact fun h => ⟨ihf h.1, iha h.2⟩
  | lam ty b iht ihb | forallE ty b iht ihb =>
    intro d; simp only [Expr.instantiate1, noStrE, Bool.and_eq_true]; exact fun h => ⟨iht h.1, ihb h.2⟩
  | letE ty v b iht ihv ihb =>
    intro d; simp only [Expr.instantiate1, noStrE, Bool.and_eq_true]
    exact fun h => ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj s i e ih => intro d; simp only [Expr.instantiate1, noStrE]; exact ih

theorem noStrE_dropVars : ∀ (n : Nat) {e : Expr}, noStrE e = true → noStrE (e.dropVars n) = true
  | 0, _, h => h
  | n + 1, _, h => noStrE_dropVars n (noStrE_instantiate1 rfl h)

theorem noStrE_instantiateLift {vs : List Expr} (hv : ∀ v ∈ vs, noStrE v = true) : ∀ {e : Expr} {d : Nat},
    noStrE e = true → noStrE (e.instantiateLift vs d) = true := by
  intro e
  induction e with
  | bvar i =>
    intro d _
    simp only [Expr.instantiateLift]
    split
    · rfl
    · split
      · rw [noStrE_liftLooseBVars]; exact hv _ (List.getElem_mem _)
      · rfl
  | sort | const | lit | fvar => intro d h; exact h
  | app f a ihf iha =>
    intro d; simp only [Expr.instantiateLift, noStrE, Bool.and_eq_true]; exact fun h => ⟨ihf h.1, iha h.2⟩
  | lam ty b iht ihb | forallE ty b iht ihb =>
    intro d; simp only [Expr.instantiateLift, noStrE, Bool.and_eq_true]; exact fun h => ⟨iht h.1, ihb h.2⟩
  | letE ty v b iht ihv ihb =>
    intro d; simp only [Expr.instantiateLift, noStrE, Bool.and_eq_true]
    exact fun h => ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj s i e ih => intro d; simp only [Expr.instantiateLift, noStrE]; exact ih

theorem noStrE_stripPis : ∀ {n : Nat} {e r : Expr} {bs : List Expr}, e.stripPis n = some (bs, r) →
    noStrE e = true → noStrE r = true
  | 0, _, _, _, h, he => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact he
  | n + 1, .forallE ty b, _, _, h, he => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', r'⟩, h', heq⟩ := h
    simp only [Prod.mk.injEq] at heq
    simp only [noStrE, Bool.and_eq_true] at he
    rw [← heq.2]; exact noStrE_stripPis h' he.2

theorem noStrE_getAppArgs : ∀ {e : Expr}, noStrE e = true → ∀ a ∈ e.getAppArgs, noStrE a = true := by
  intro e
  induction e with
  | app f a ihf _ =>
    simp only [noStrE, Bool.and_eq_true, Expr.getAppArgs, List.mem_append, List.mem_singleton]
    intro h x hx
    rcases hx with hx | rfl
    · exact ihf h.1 x hx
    · exact h.2
  | _ => intro _ x hx; exact nomatch hx

theorem noStrE_structProjBodiesGo {T : Name} : ∀ {k i : Nat} {vs : List Expr} {e : Expr} {bs : List Expr},
    structProjBodiesGo T vs k i e = some bs → (∀ v ∈ vs, noStrE v = true) → noStrE e = true →
    ∀ b ∈ bs, noStrE b = true
  | 0, _, _, _, _, h, _, _, b, hb => by
    simp only [structProjBodiesGo, Option.some.injEq] at h
    subst h; exact nomatch hb
  | k + 1, i, vs, .forallE fdom body, bs, h, hv, he, b, hb => by
    simp only [structProjBodiesGo, Option.map_eq_some_iff] at h
    obtain ⟨bs', h', rfl⟩ := h
    simp only [noStrE, Bool.and_eq_true] at he
    rcases List.mem_cons.mp hb with rfl | hb
    · exact noStrE_instantiateLift hv he.1
    · refine noStrE_structProjBodiesGo h' (fun v hv' => ?_) he.2 b hb
      rcases List.mem_cons.mp hv' with rfl | hv'
      · rfl
      · exact hv v hv'

theorem noStrE_structProjBodies {T : Name} {nP nF : Nat} {cty : Expr} {bs : Array Expr}
    (h : structProjBodies T nP nF cty = some bs) (he : noStrE cty = true) : ∀ b ∈ bs, noStrE b = true := by
  unfold structProjBodies at h
  split at h
  · rename_i r hr
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨l, hl, rfl⟩ := h
    intro b hb
    refine noStrE_structProjBodiesGo hl (fun v hv => ?_) (noStrE_stripPis hr he) b (List.mem_toArray.mp hb)
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
    rfl
  · exact nomatch h

/-! ## What a block is read into -/

def noStrRec (c : ConstantInfo) : Prop :=
  noStrE c.toConstantVal.type = true ∧
    ∀ cv mI rP isK rules, c = .recInfo cv mI rP isK rules → ∀ r ∈ rules, noStrE r.rhs = true

theorem noStr_splitRecs : ∀ {block : List ConstantInfo}
    {rs : List (ConstantVal × Nat × Nat × Bool × List RecRule)}, blockSplitRecs block = some rs →
    (∀ c ∈ block, noStrRec c) →
    ∀ r ∈ rs, noStrE r.1.type = true ∧ ∀ q ∈ r.2.2.2.2, noStrE q.rhs = true
  | [], rs, h, _, r, hr => by
    simp only [blockSplitRecs, Option.some.injEq] at h
    subst h; exact nomatch hr
  | .recInfo cvR mI rP isK rules :: rest, rs, h, hb, r, hr => by
    simp only [blockSplitRecs, Option.map_eq_some_iff] at h
    obtain ⟨rs', h', rfl⟩ := h
    rcases List.mem_cons.mp hr with rfl | hr
    · have := hb _ List.mem_cons_self
      exact ⟨this.1, this.2 _ _ _ _ _ rfl⟩
    · exact noStr_splitRecs h' (fun c hc => hb c (List.mem_cons_of_mem _ hc)) r hr
  | .axiomInfo .. :: _, _, h, _, _, _ | .defnInfo .. :: _, _, h, _, _, _ | .thmInfo .. :: _, _, h, _, _, _
  | .indInfo .. :: _, _, h, _, _, _ | .ctorInfo .. :: _, _, h, _, _, _ => nomatch h

theorem noStr_splitCtors : ∀ {block : List ConstantInfo} {cs : List (ConstantVal × Nat × Nat)}
    {rs : List (ConstantVal × Nat × Nat × Bool × List RecRule)}, blockSplitCtors block = some (cs, rs) →
    (∀ c ∈ block, noStrRec c) →
    (∀ c ∈ cs, noStrE c.1.type = true) ∧
      ∀ r ∈ rs, noStrE r.1.type = true ∧ ∀ q ∈ r.2.2.2.2, noStrE q.rhs = true
  | .ctorInfo cvC nP nF _ :: rest, cs, rs, h, hb => by
    simp only [blockSplitCtors, Option.map_eq_some_iff] at h
    obtain ⟨⟨cs', rs'⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hc, hr⟩ := noStr_splitCtors h' fun c hc => hb c (List.mem_cons_of_mem _ hc)
    refine ⟨fun c hc' => ?_, hr⟩
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact (hb _ List.mem_cons_self).1
    · exact hc c hc'
  | [], cs, rs, h, hb | .recInfo .. :: _, cs, rs, h, hb | .axiomInfo .. :: _, cs, rs, h, hb
  | .defnInfo .. :: _, cs, rs, h, hb | .thmInfo .. :: _, cs, rs, h, hb | .indInfo .. :: _, cs, rs, h, hb => by
    simp only [blockSplitCtors] at h
    obtain ⟨rs', h', he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact ⟨fun c hc => (nomatch hc), noStr_splitRecs h' hb⟩

theorem noStr_split : ∀ {block : List ConstantInfo} {cvTs : List ConstantVal}
    {cs : List (ConstantVal × Nat × Nat)} {rs : List (ConstantVal × Nat × Nat × Bool × List RecRule)},
    blockSplit block = some (cvTs, cs, rs) → (∀ c ∈ block, noStrRec c) →
    (∀ cv ∈ cvTs, noStrE cv.type = true) ∧ (∀ c ∈ cs, noStrE c.1.type = true) ∧
      ∀ r ∈ rs, noStrE r.1.type = true ∧ ∀ q ∈ r.2.2.2.2, noStrE q.rhs = true
  | .indInfo cvT caps :: rest, cvTs, cs, rs, h, hb => by
    simp only [blockSplit, Option.map_eq_some_iff] at h
    obtain ⟨⟨cvTs', cs', rs'⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨hT, hcr⟩ := noStr_split h' fun c hc => hb c (List.mem_cons_of_mem _ hc)
    refine ⟨fun cv hcv => ?_, hcr⟩
    rcases List.mem_cons.mp hcv with rfl | hcv
    · exact (hb _ List.mem_cons_self).1
    · exact hT cv hcv
  | [], cvTs, cs, rs, h, hb | .recInfo .. :: _, cvTs, cs, rs, h, hb | .axiomInfo .. :: _, cvTs, cs, rs, h, hb
  | .defnInfo .. :: _, cvTs, cs, rs, h, hb | .thmInfo .. :: _, cvTs, cs, rs, h, hb
  | .ctorInfo .. :: _, cvTs, cs, rs, h, hb => by
    simp only [blockSplit] at h
    obtain ⟨⟨cs', rs'⟩, h', he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact ⟨fun cv hcv => (nomatch hcv), noStr_splitCtors h' hb⟩

/-- **A block without a string literal is read into a shape without one.** -/
theorem noStr_readBlock {nP : Nat} {block : List ConstantInfo} {p : BlockShape} (h : readBlock nP block = .ok p)
    (hb : ∀ c ∈ block, noStrRec c) :
    (∀ ms ∈ p.members, noStrE ms.declared.type = true ∧ ∀ c ∈ ms.ctors, noStrE c.1.type = true) ∧
      ∀ rc ∈ p.recs, noStrE rc.cvR.type = true ∧ ∀ q ∈ rc.rules, noStrE q.rhs = true := by
  have hd := readBlock_declared h
  obtain ⟨-, -, -, -, -, -, -, cvTs, cs, rs, nIdxs, hsp, -, -, -, -, -, hmem, hrecs⟩ := readBlock_inv h
  obtain ⟨hT, hc, hr⟩ := noStr_split hsp hb
  refine ⟨fun ms hms => ?_, fun rc hrc => ?_⟩
  · rw [hd ms hms]
    rw [hmem] at hms
    obtain ⟨h1, h2⟩ := blockMembers_mem hms
    refine ⟨hT _ h1, fun c hcg => ?_⟩
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp (mem_blockGroups h2 hcg)
    exact hc c' hc'
  · rw [hrecs] at hrc
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hrc
    exact hr r hr'

/-! ## What the block installs -/

theorem noStr_recFire {p : BlockShape} {rc : RecShape} (h : noStrE rc.cvR.type = true) {us : List Level}
    {pins : List Expr} (hf : recFire p rc = .nested us pins) : ∀ e ∈ pins, noStrE e = true := by
  unfold recFire at hf
  split at hf
  · exact nomatch hf
  · split at hf
    · rename_i dom body hs
      split at hf
      · simp only [RecRuleFire.nested.injEq] at hf
        obtain ⟨-, rfl⟩ := hf
        intro e he
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
        have hd := noStrE_stripPis hs h
        simp only [noStrE, Bool.and_eq_true] at hd
        exact noStrE_dropVars _ (noStrE_getAppArgs hd.1 a (List.mem_of_mem_take ha))
      · exact nomatch hf
    · exact nomatch hf

theorem noStr_blockRecs {p : BlockShape} : ∀ {l : List RecShape},
    (∀ rc ∈ l, noStrE rc.cvR.type = true ∧ ∀ q ∈ rc.rules, noStrE q.rhs = true) →
    ∀ c ∈ blockRecs p l, noStrC c = true
  | [], _, _, hc => nomatch hc
  | rc :: rest, h, c, hc => by
    simp only [blockRecs] at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · obtain ⟨h1, h2⟩ := h rc List.mem_cons_self
      simp only [noStrC, ConstantInfo.toConstantVal, h1, Bool.true_and, List.all_eq_true]
      intro r hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      simp only [noStrR, h2 q hq, Bool.true_and]
      split
      · rename_i us ps hf
        rw [List.all_eq_true]
        exact noStr_recFire h1 hf
      · rfl
    · exact noStr_blockRecs (fun rc' h' => h rc' (List.mem_cons_of_mem _ h')) c hc

theorem noStr_blockConstants {p : BlockShape}
    (hm : ∀ ms ∈ p.members, noStrE ms.declared.type = true ∧ ∀ c ∈ ms.ctors, noStrE c.1.type = true)
    (hr : ∀ rc ∈ p.recs, noStrE rc.cvR.type = true ∧ ∀ q ∈ rc.rules, noStrE q.rhs = true) :
    ∀ c ∈ blockConstants p, noStrC c = true := by
  intro c hc
  unfold blockConstants at hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · unfold blockFormers at hc
      obtain ⟨⟨cv, i⟩, hcv, rfl⟩ := List.mem_map.mp hc
      obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp (List.fst_mem_of_mem_zipIdx hcv)
      simp only [noStrC, ConstantInfo.toConstantVal, (hm ms hms).1, Bool.and_true]
    · unfold blockCtors at hc
      obtain ⟨g, hg, hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hg
      simp only [noStrC, ConstantInfo.toConstantVal, (hm ms hms).2 c' hc', Bool.and_true]
  · exact noStr_blockRecs hr c hc

theorem noStr_blockTables {p : BlockShape} : ∀ {l : List MemberShape} {Q : List ProjTable},
    blockTables p l = some Q → (∀ ms ∈ l, ∀ c ∈ ms.ctors, noStrE c.1.type = true) →
    ∀ t ∈ Q, ∀ b ∈ t.bodies, noStrE b = true
  | [], Q, h, _, t, ht => by
    simp only [blockTables, Option.some.injEq] at h
    subst h; exact nomatch ht
  | ms :: rest, Q, h, hl, t, ht => by
    have hrest := fun ms' h' => hl ms' (List.mem_cons_of_mem _ h')
    simp only [blockTables] at h
    split at h
    · rename_i c hc
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨bs, hbs, Q', hQ', rfl⟩ := h
      rcases List.mem_cons.mp ht with rfl | ht
      · refine noStrE_structProjBodies hbs (hl ms List.mem_cons_self c ?_)
        unfold MemberShape.structCtor? at hc
        split at hc
        · rename_i c' hcs
          split at hc
          · simp only [Option.some.injEq] at hc
            subst hc; rw [hcs]; exact List.mem_singleton.mpr rfl
          · exact nomatch hc
        · exact nomatch hc
      · exact noStr_blockTables hQ' hrest t ht
    · exact noStr_blockTables h hrest t ht

/-! ## The block's link -/

structure RecResT (env : Env) (c : ConstantInfo) : Prop where
  type : ResT env c.toConstantVal.type
  rules : ∀ cv mI rP isK rules, c = .recInfo cv mI rP isK rules → ∀ r ∈ rules, ResT env r.rhs

theorem pushDelta_inj {P : Env} {L L' : List ConstantInfo} {Q Q' : List ProjTable}
    (h : P.pushDelta L Q = P.pushDelta L' Q') : L = L' ∧ Q = Q' := by
  simp only [Env.pushDelta, Env.mk.injEq] at h
  exact ⟨List.reverse_inj.mp (List.append_cancel_right h.1), List.reverse_inj.mp (List.append_cancel_right h.2)⟩

/-- **What an accepted inductive block stores resolves with `Char.ofNat` asked at a string literal**, when its
records' types and rules do. -/
theorem blockRes {pins : List NatOpPinSet} {P : Env} {block : List ConstantInfo} {nP : Nat}
    {L : List ConstantInfo} {Q : List ProjTable} (hwf : EnvWF P)
    (h : checkDeclKind (pureOps .verified) pins P (.indDecl block nP) = .ok (P.pushDelta L Q))
    (hb : ∀ c ∈ block, RecResT (P.pushDelta L Q) c) :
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
    obtain ⟨hp, -, -⟩ := kind_pushes_fresh h
    obtain ⟨hL, hQ⟩ := pushDelta_inj hp
    have hb' : ∀ c ∈ block, noStrRec c := fun c hc =>
      ⟨noStrE_of_resolves hk (hb c hc).type, fun cv mI rP isK rules he r hr =>
        noStrE_of_resolves hk ((hb c hc).rules cv mI rP isK rules he r hr)⟩
    simp only [declConstants, declTables] at hL hQ
    split at hL
    · rename_i p hp'
      simp only [hp'] at hQ
      obtain ⟨hm, hr⟩ := noStr_readBlock hp' hb'
      refine ⟨fun c hc => constResT_of_noStr hwf' (hcm c hc) (noStr_blockConstants hm hr c (hL ▸ hc)),
        fun t ht b hbt => ?_⟩
      have hn : noStrE b = true := by
        rw [hQ] at ht
        cases hbT : blockTables p p.projMembers with
        | none => rw [hbT] at ht; exact nomatch ht
        | some Q' =>
          rw [hbT] at ht
          exact noStr_blockTables hbT (fun ms hms => (hm ms (mem_projMembers hms)).2) t ht b hbt
      obtain ⟨-, -, h3⟩ := hwf'.tables t (htm t ht)
      obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp hbt
      exact resolves_of_noStrE hn (h3 i b hi).2.2.1
    · rename_i e he
      simp only [he] at hQ
      subst hL; subst hQ
      exact ⟨fun c hc => (nomatch hc), fun t ht => (nomatch ht)⟩

end ConLecheX86.Link
