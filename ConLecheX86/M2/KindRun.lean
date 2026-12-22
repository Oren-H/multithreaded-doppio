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

public section

namespace ConLecheX86.Link.Kept

open ConLeche ConLeche.Verify ConLeche.Semantics ConLeche.Cached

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

end ConLecheX86.Link.Kept
