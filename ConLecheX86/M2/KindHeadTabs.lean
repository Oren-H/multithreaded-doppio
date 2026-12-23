-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M2.KindRun
public import ConLecheX86.M2.Defs
import ConLeche.Kernel.Install
import ConLeche.Verify.Cached.BlockPushes
import ConLeche.Verify.Inductives.BlockInv
import ConLeche.Verify.Inductives.DirectInv
import ConLeche.Verify.Inductives.BlockShapeInv
import ConLeche.Verify.Cached.Scoped
import ConLeche.Verify.Cached.StreamIndex
import ConLecheX86.M2.Facts

public section

namespace ConLecheX86.Link.Kept

open ConLeche ConLeche.Verify ConLeche.Semantics ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.Kept

variable {pins : List NatOpPinSet} {E E' : Env} {d : Declaration}

/-- In a list whose images are pairwise distinct, an element is known by its image. -/
private theorem eq_of_nodup_map {α β : Type} {f : α → β} {a b : α} :
    ∀ {L : List α}, (L.map f).Nodup → a ∈ L → b ∈ L → f a = f b → a = b
  | [], _, h, _, _ => nomatch h
  | x :: L, hn, ha, hb, he => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (he ▸ List.mem_map_of_mem hb') hn.1
    · exact absurd (he ▸ List.mem_map_of_mem ha') hn.1
    · exact eq_of_nodup_map hn.2 ha' hb' he

/-- In a list of constants with pairwise distinct names, each is the one found under its name. -/
private theorem find?_self {c : ConstantInfo} :
    ∀ {L : List ConstantInfo}, (L.map (·.name)).Nodup → c ∈ L → L.find? (·.name == c.name) = some c
  | [], _, h => nomatch h
  | x :: L, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with rfl | h
    · rw [List.find?_cons_of_pos (by simp)]
    · have hne : x.name ≠ c.name := fun he => hn.1 (he ▸ List.mem_map_of_mem h)
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact find?_self hn.2 h

/-- **What a block's table is read off**: a member with one constructor. -/
private theorem blockTables_member (p : BlockShape) :
    ∀ (L : List MemberShape) (Q : List ProjTable), blockTables p L = some Q → ∀ t ∈ Q,
      ∃ ms ∈ L, ∃ c, ms.ctors = [c] ∧ t.structName = ms.declared.name ∧ t.ctor = c.1.name ∧ t.levelParams = p.lps
  | [], Q, h, t, ht => by
    simp only [blockTables, Option.some.injEq] at h
    subst h; exact nomatch ht
  | ms :: rest, Q, h, t, ht => by
    have hrest : ∀ Qr, blockTables p rest = some Qr → t ∈ Qr → ∃ m ∈ ms :: rest, ∃ c, m.ctors = [c] ∧ t.structName = m.declared.name ∧
        t.ctor = c.1.name ∧ t.levelParams = p.lps := fun Qr hQr hr => by
      obtain ⟨m, hm, hx⟩ := blockTables_member p rest Qr hQr t hr
      exact ⟨m, List.mem_cons_of_mem _ hm, hx⟩
    cases hc : ms.structCtor? with
    | none => exact hrest Q (by rw [← blockTables_cons_none hc]; exact h) ht
    | some c =>
      obtain ⟨bodies, Qr, -, hQr, rfl⟩ := blockTables_cons_some hc h
      rcases List.mem_cons.mp ht with rfl | hr
      · refine ⟨ms, List.mem_cons_self, c, ?_, rfl, rfl, rfl⟩
        unfold MemberShape.structCtor? at hc
        split at hc
        · next c' hc' =>
          split at hc
          · obtain rfl := Option.some.inj hc; exact hc'
          · exact nomatch hc
        · exact nomatch hc
      · exact hrest Qr hQr hr

/-- The formers' names are the members'. -/
private theorem blockFormers_names (p : BlockShape) (r : Bool) :
    (blockFormers p r).map (·.name) = p.members.map (·.declared.name) := by
  unfold blockFormers
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, List.getElem?_zipIdx]
  cases p.members[i]? <;> rfl

/-- A constructor among a block's constants is a member's. -/
private theorem ctor_member {p : BlockShape} {cv : ConstantVal} {nP nF : Nat} {T : Name} (h : .ctorInfo cv nP nF T ∈ blockConstants p) :
    ∃ ms ∈ p.members, ∃ c ∈ ms.ctors, cv = c.1 ∧ T = ms.cvT.name := by
  unfold blockConstants at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · unfold blockFormers at h
      obtain ⟨_, -, he⟩ := List.mem_map.mp h
      exact nomatch he
    · unfold blockCtors BlockShape.ctorGroups at h
      obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp h
      obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hg
      obtain ⟨c, hc, he⟩ := List.mem_map.mp h
      injection he with h1 h2 h3 h4
      exact ⟨ms, hms, c, hc, h1.symm, h4.symm⟩
  · exfalso
    revert h
    generalize p.recs = l
    induction l with
    | nil => intro h; exact nomatch h
    | cons a l ih =>
      intro h
      unfold blockRecs at h
      rcases List.mem_cons.mp h with h | h
      · exact nomatch h
      · exact ih h

/-- `Nat.succ`'s type ends in `Nat`. -/
private theorem succ_family {cv : ConstantVal} {nP nF : Nat} {T : Name} (hn : cv.name = natSuccName) (hs : litShapeOk (.ctorInfo cv nP nF T) = true)
    (hc : CtorWF (.ctorInfo cv nP nF T)) : T = natName := by
  obtain ⟨us, hu⟩ := hc cv nP nF T rfl
  unfold litShapeOk at hs
  rw [show (ConstantInfo.ctorInfo cv nP nF T).name = natSuccName from hn] at hs
  simp (decide := true) only [↓reduceIte, natSuccOk, Bool.and_eq_true] at hs
  obtain ⟨-, hs⟩ := hs
  simp only [ConstantInfo.toConstantVal] at hs
  split at hs
  · next c1 c2 he =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    rw [he] at hu
    simp only [Expr.piResult, Expr.getAppFn, Expr.const.injEq] at hu
    exact hu.1.symm.trans hs.2
  · exact nomatch hs

/-- `Nat.zero`'s type is `Nat`. -/
private theorem zero_family {cv : ConstantVal} {nP nF : Nat} {T : Name} (hn : cv.name = natZeroName) (hs : litShapeOk (.ctorInfo cv nP nF T) = true)
    (hc : CtorWF (.ctorInfo cv nP nF T)) : T = natName := by
  obtain ⟨us, hu⟩ := hc cv nP nF T rfl
  unfold litShapeOk at hs
  rw [show (ConstantInfo.ctorInfo cv nP nF T).name = natZeroName from hn] at hs
  simp (decide := true) only [↓reduceIte, natZeroOk, Bool.and_eq_true, beq_iff_eq] at hs
  rw [show cv.type = _ from hs.2] at hu
  simp only [Expr.piResult, Expr.getAppFn, Expr.const.injEq] at hu
  exact hu.1.symm

theorem kind_headTabs
    (hE : ∀ t ∈ E.tables, t.ctor ≠ natSuccName ∧
      ∃ cv caps, E.find? t.structName = some (.indInfo cv caps) ∧ cv.levelParams.length = t.levelParams.length)
    (hwf : EnvWF E) (hT : natTrioB E = true) (h : checkDeclKind (pureOps .verified) pins E d = .ok E') (hT' : natTrioB E' = true)
    (hN : NatKinds E') :
    ∀ t ∈ E'.tables, t.ctor ≠ natSuccName ∧
      ∃ cv caps, E'.find? t.structName = some (.indInfo cv caps) ∧ cv.levelParams.length = t.levelParams.length := by
  obtain ⟨hp, hnd, hfr⟩ := kind_pushes_fresh h
  have hwf' := kind_envWF hwf h
  have hkeep : ∀ n ci, E.find? n = some ci → E'.find? n = some ci := fun n ci hf => by
    rw [hp, find?_pushDelta_of_not (fun c hc he => by rw [← he, hfr c hc] at hf; exact nomatch hf)]
    exact hf
  have hself : ∀ c ∈ declConstants d, E'.find? c.name = some c := fun c hc => by
    rw [hp, find?_pushDelta, find?_reverse_of_nodup ConstantInfo.name c.name hnd, find?_self hnd hc]
    rfl
  have hmem : ∀ c ∈ declConstants d, c ∈ E'.consts := fun c hc => by
    rw [hp]; exact List.mem_append_left _ (List.mem_reverse.mpr hc)
  intro t ht
  have ht' := ht
  rw [hp] at ht'
  simp only [Env.pushDelta, List.mem_append, List.mem_reverse] at ht'
  rcases ht' with hq | ho
  · cases d with
    | indDecl block nP =>
      simp only [declTables] at hq
      split at hq
      · next p hrb =>
        have hC : declConstants (.indDecl block nP) = blockConstants p := by simp only [declConstants, hrb]
        rw [hC] at hnd hself hmem hfr
        cases hQ : blockTables p p.projMembers with
        | none => rw [hQ] at hq; exact nomatch hq
        | some Q =>
          rw [hQ, Option.getD_some] at hq
          obtain ⟨ms, hms, c, hone, hsn, hcn, hlp⟩ := blockTables_member p _ Q hQ t hq
          have hmp := mem_projMembers hms
          have hdecl := readBlock_declared hrb ms hmp
          constructor
          ·
            intro hsucc
            have hcm : ConstantInfo.ctorInfo c.1 p.nP c.2 ms.cvT.name ∈ blockConstants p := by
              simp only [blockConstants, blockCtors, BlockShape.ctorGroups, List.mem_append]
              exact .inl (.inr (List.mem_flatMap.mpr ⟨(ms.cvT.name, ms.ctors), List.mem_map.mpr ⟨ms, hmp, rfl⟩,
                List.mem_map.mpr ⟨c, by rw [hone]; exact List.mem_singleton_self _, rfl⟩⟩))
            have hcname : c.1.name = natSuccName := hcn.symm.trans hsucc
            have hfam := succ_family hcname (hwf'.shapes _ (hmem _ hcm)) (hwf'.ctors _ (hmem _ hcm))
            have hs' : E'.find? natSuccName = some (.ctorInfo c.1 p.nP c.2 ms.cvT.name) := by
              have := hself _ hcm
              rwa [show (ConstantInfo.ctorInfo c.1 p.nP c.2 ms.cvT.name).name = natSuccName from hcname] at this
            have hs0 : E.find? natSuccName = none := by
              have := hfr _ hcm
              rwa [show (ConstantInfo.ctorInfo c.1 p.nP c.2 ms.cvT.name).name = natSuccName from hcname] at this
            obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.mp (natTrio_of_B hT' (.inr (.inr (by rw [hs']; rfl)))).2.1
            obtain ⟨cv0, nP0, nF0, T0, rfl⟩ := hN.2.1 c0 hc0
            have hz0 : E.find? natZeroName = none := by
              cases hz : E.find? natZeroName with
              | none => rfl
              | some z =>
                have := (natTrio_of_B hT (.inr (.inl (by rw [hz]; rfl)))).2.2
                rw [hs0] at this; exact nomatch this
            rw [hp, find?_pushDelta, hC, hz0, Option.or_none] at hc0
            have hz1 := List.mem_reverse.mp (List.mem_of_find?_eq_some hc0)
            have hz2 : cv0.name = natZeroName :=
              beq_iff_eq.mp (List.find?_some (p := fun x : ConstantInfo => x.name == natZeroName) hc0)
            have hfam0 := zero_family hz2 (hwf'.shapes _ (hmem _ hz1)) (hwf'.ctors _ (hmem _ hz1))
            obtain ⟨ms0, hms0, c1, hc1, rfl, hT0⟩ := ctor_member hz1
            have hnd1 : (p.members.map (·.declared.name)).Nodup := by
              rw [← blockFormers_names p (blockIsRec p)]
              unfold blockConstants at hnd
              rw [List.map_append, List.map_append, List.append_assoc] at hnd
              exact (List.nodup_append.mp hnd).1
            have he : ms0 = ms := eq_of_nodup_map hnd1 hms0 hmp (by
              rw [readBlock_declared hrb ms0 hms0, hdecl, ← hT0, hfam0, hfam])
            subst he
            rw [hone, List.mem_singleton] at hc1
            subst hc1
            rw [hcname] at hz2
            exact absurd hz2 (by decide)
          ·
            obtain ⟨i, hi⟩ := List.getElem?_of_mem hmp
            have hm : ConstantInfo.indInfo ms.declared (blockCapsAt p i (blockIsRec p)) ∈ blockConstants p := by
              simp only [blockConstants, blockFormers, List.mem_append]
              refine .inl (.inl (List.mem_map.mpr ⟨(ms.declared, i), ?_, rfl⟩))
              rw [List.mem_zipIdx_iff_getElem?]
              simp [hi]
            refine ⟨ms.declared, blockCapsAt p i (blockIsRec p), ?_, ?_⟩
            · have := hself _ hm
              rwa [show (ConstantInfo.indInfo ms.declared (blockCapsAt p i (blockIsRec p))).name = t.structName from hsn.symm] at this
            · rw [hdecl, hlp, (readBlock_inv hrb).2.2.2.1 ms hmp]
      · exact nomatch hq
    | _ => simp [declTables] at hq
  · obtain ⟨h1, cv, caps, h2, h3⟩ := hE t ho
    exact ⟨h1, cv, caps, hkeep _ _ h2, h3⟩

end ConLecheX86.Link.Kept
