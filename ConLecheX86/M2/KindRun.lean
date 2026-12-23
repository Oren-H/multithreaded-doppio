-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M2.Ext
import ConLeche.Kernel.Install
import ConLeche.Semantics.Bridge.Sound
import ConLeche.Semantics.Bridge.DeclRun
import ConLeche.Semantics.Inductives.DeclBlock
import ConLeche.Semantics.Bridge.Decl
import ConLeche.Semantics.Inductives.DeclBlockWF
import ConLeche.Verify.Cached.BlockPushes
import ConLeche.Verify.Extend.Inversions
import ConLeche.Verify.Inductives.BlockInv
import ConLeche.Verify.Inductives.DirectInv
import ConLeche.Verify.ExceptBind
import ConLeche.Verify.Inductives.BlockShapeInv
import ConLeche.Verify.Cached.Scoped
import ConLeche.Verify.Cached.StreamIndex

public section

namespace ConLecheX86.Link.Kept

open ConLeche ConLeche.Verify ConLeche.Semantics ConLeche.Cached ConLecheX86.Model

variable {pins : List NatOpPinSet} {E E' : Env} {d : Declaration}

private theorem kindRun_of (h : checkDeclKind (pureOps .verified) pins E d = .ok E') :
    DeclKindRun (DeclIndRunDispatchK E) E d E' := by
  cases d with
  | defnDecl cv value hint => exact declDefnRun_of h
  | thmDecl cv value => exact declThmRun_of h
  | opaqueDecl cv value => exact declOpaqueRun_of h
  | axiomDecl cv => exact declAxiomRun_of h
  | quotDecl k cv => exact declQuotRunOf h
  | indDecl block nP =>
    simp only [checkDeclKind] at h
    show DeclIndRunDispatchK E block nP E'
    unfold DeclIndRunDispatchK
    by_cases hok : indParamsOk nP block = true
    · rw [ite_eq_left hok] at h
      cases hdf : readBlock nP block with
      | error e => rw [hdf] at h; exact nomatch h
      | ok p =>
        rw [hdf] at h
        obtain ⟨env₁, h1, h2⟩ := exceptBind_ok h
        have he : env₁ = E' := by
          cases hr : blockReadsOk env₁.find? p with
          | error e => rw [hr] at h2; exact nomatch h2
          | ok u => rw [hr] at h2; exact Except.ok.inj h2
        subst he
        exact blockRun_of (readBlock_declared hdf) h1
    · rw [ite_eq_right hok] at h
      exact nomatch h

theorem kind_envWF (henv : EnvWF E) (h : checkDeclKind (pureOps .verified) pins E d = .ok E') : EnvWF E' :=
  declWFStepRun (fun {block nP _} hI => by
    unfold DeclIndRunDispatchK at hI
    split at hI
    · exact blockRun_envWF henv hI
    · exact hI.elim) henv (kindRun_of h)

theorem kind_pushes_fresh (h : checkDeclKind (pureOps .verified) pins E d = .ok E') :
    E' = E.pushDelta (declConstants d) (declTables d) ∧
      ((declConstants d).map (·.name)).Nodup ∧ ∀ c ∈ declConstants d, E.find? c.name = none := by
  suffices hs : E' = E.pushDelta (declConstants d) (declTables d) ∧
      FreshNames E ((declConstants d).map (·.name)) from
    ⟨hs.1, hs.2.1, fun c hc => hs.2.2 _ (List.mem_map_of_mem hc)⟩
  have hrun := kindRun_of h
  cases d with
  | defnDecl cv value hint =>
    obtain ⟨type', value', hcv, hvf, rfl, -, -⟩ := hrun
    obtain ⟨rfl, hfr⟩ := constantValRun_type hcv
    obtain rfl : value' = value := hvf.2.2.1
    exact ⟨rfl, freshNames_one hfr⟩
  | thmDecl cv value =>
    obtain ⟨-, type', value', hcv, -, -, rfl⟩ := hrun
    obtain ⟨rfl, hfr⟩ := constantValRun_type hcv
    exact ⟨rfl, freshNames_one hfr⟩
  | opaqueDecl cv value =>
    obtain ⟨-, type', value', hcv, -, rfl, -⟩ := hrun
    obtain ⟨rfl, hfr⟩ := constantValRun_type hcv
    exact ⟨rfl, freshNames_one hfr⟩
  | axiomDecl cv =>
    rcases hrun with ⟨hq, -, -, -, hfr, rfl⟩ | ⟨hqs, type', -, hcv, hdisj⟩
    · simp only [declConstants, declTables, ite_eq_left hq]
      exact ⟨rfl, freshNames_one (Option.isNone_iff_eq_none.mp hfr)⟩
    · obtain ⟨rfl, hfr⟩ := constantValRun_type hcv
      dsimp only at hdisj
      simp only [declConstants, declTables, ite_eq_right hqs]
      rcases hdisj with ⟨hstd, rfl⟩ | ⟨hn, -, rfl⟩ | ⟨hn, -, rfl⟩ |
          ⟨-, -, -, -, -, -, hs, rfl⟩
      · have hs : cv.name ≠ sorryAxName := fun he => by
          have : stdAxiomOk E cv = true := hstd
          rw [stdAxiomOk_sorry he] at this
          exact nomatch this
        rw [ite_eq_right hs]
        exact ⟨rfl, freshNames_one hfr⟩
      · have hs : cv.name ≠ sorryAxName := by rw [hn]; decide
        rw [ite_eq_right hs]
        exact ⟨rfl, freshNames_one hfr⟩
      · have hs : cv.name ≠ sorryAxName := by rcases hn with hn | hn <;> rw [hn] <;> decide
        rw [ite_eq_right hs]
        exact ⟨rfl, freshNames_one hfr⟩
      · rw [ite_eq_left hs]
        exact ⟨rfl, List.nodup_nil, fun _ h => nomatch h⟩
  | quotDecl k cv =>
    obtain ⟨-, -, -, hfr, rfl⟩ := hrun
    exact ⟨rfl, freshNames_one (Option.isNone_iff_eq_none.mp hfr)⟩
  | indDecl block nP =>
    simp only [DeclKindRun, DeclIndRunDispatchK] at hrun
    have hK := h
    simp only [checkDeclKind] at hK
    cases hbp : readBlock nP block with
    | error e => simp only [hbp] at hrun
    | ok p =>
      simp only [hbp] at hrun
      simp only [declConstants, declTables, hbp]
      by_cases hok : indParamsOk nP block = true
      · rw [ite_eq_left hok, hbp] at hK
        obtain ⟨E₁, hK1, hK2⟩ := exceptBind_ok hK
        have he : E₁ = E' := by
          cases hr : blockReadsOk E₁.find? p with
          | error e => rw [hr] at hK2; exact nomatch hK2
          | ok u => rw [hr] at hK2; exact Except.ok.inj hK2
        subst he
        exact ⟨checkBlock_pushes hK1, blockRun_fresh (readBlock_declared hbp) hrun⟩
      · rw [ite_eq_right hok] at hK
        exact nomatch hK

theorem envExt_of_kind (hS : StoredFactsT E) (h : checkDeclKind (pureOps .verified) pins E d = .ok E') :
    EnvExtT E E' := by
  obtain ⟨hp, -, hfr⟩ := kind_pushes_fresh h
  rw [hp]
  refine envExt_pushDelta hS hfr fun t ht => ?_
  obtain ⟨cv, caps, hm, hn⟩ := declTables_former ht
  have := hfr _ hm
  simp only [ConstantInfo.name, ConstantInfo.toConstantVal] at this
  rw [← hn]; exact this

private theorem declTables_ctor {t : ProjTable} (ht : t ∈ declTables d) :
    ∃ cv nP nF T, .ctorInfo cv nP nF T ∈ declConstants d ∧ cv.name = t.ctor := by
  cases d with
  | indDecl block nP =>
    simp only [declTables, declConstants] at ht ⊢
    split at ht
    · next p hp =>
      cases hQ : blockTables p p.projMembers with
      | none => rw [hQ] at ht; exact nomatch ht
      | some Q =>
        rw [hQ, Option.getD_some] at ht
        obtain ⟨ms, hms, c, hc, he⟩ := blockTables_ctor p _ Q hQ t ht
        refine ⟨c.1, p.nP, c.2, ms.cvT.name, ?_, he.symm⟩
        simp only [blockConstants, blockCtors, BlockShape.ctorGroups, List.mem_append]
        exact .inl (.inr (List.mem_flatMap.mpr ⟨(ms.cvT.name, ms.ctors),
          List.mem_map.mpr ⟨ms, mem_projMembers hms, rfl⟩, List.mem_map.mpr ⟨c, hc, rfl⟩⟩))
    · exact nomatch ht
  | _ => simp [declTables] at ht

/-- In a list of constants with pairwise distinct names, each is the one found under its name. -/
private theorem find?_self_of_nodup {c : ConstantInfo} :
    ∀ {L : List ConstantInfo}, (L.map (·.name)).Nodup → c ∈ L → L.find? (·.name == c.name) = some c
  | [], _, h => nomatch h
  | x :: L, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with rfl | h
    · rw [List.find?_cons_of_pos (by simp)]
    · have hne : x.name ≠ c.name := fun he => hn.1 (he ▸ List.mem_map_of_mem h)
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact find?_self_of_nodup hn.2 h

theorem kind_tabCtor (hE : TabCtor E) (h : checkDeclKind (pureOps .verified) pins E d = .ok E') : TabCtor E' := by
  obtain ⟨hp, hnd, hfr⟩ := kind_pushes_fresh h
  rw [hp]
  refine hE.push (fun n ci hf => ?_) fun t ht => ?_
  · rw [find?_pushDelta_of_not (fun c hc he => by rw [← he, hfr c hc] at hf; exact nomatch hf)]
    exact hf
  · obtain ⟨cv, nP, nF, T, hm, hn⟩ := declTables_ctor ht
    refine ⟨cv, nP, nF, T, ?_⟩
    have hf := find?_self_of_nodup hnd hm
    have he : (ConstantInfo.ctorInfo cv nP nF T).name = t.ctor := hn
    rw [he] at hf
    rw [find?_pushDelta, find?_reverse_of_nodup ConstantInfo.name t.ctor hnd, hf]
    rfl

end ConLecheX86.Link.Kept
