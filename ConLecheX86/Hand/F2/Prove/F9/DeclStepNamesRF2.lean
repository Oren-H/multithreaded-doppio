import ConLecheX86.Hand.Prove.F9.DeclStepNamesR
import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Compose.KeepsFlagsTheTier

open Kraken.X64

namespace ConLecheX86.Prove.Cap16.Names

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F11.Blk.ReadBlockLps (bind_ok pure_ok pure_err_ne)

section Ind

theorem checkIndDelta_namesRF2 {σ : Type} [Ind.IndCtx σ] {fe : EnvV} {block : List CInfoH} {nP : Nat}
    {L : List CInfoH} {Q : List ProjTableH} {s s' : σ}
    (h : (Ind.checkIndDeltaF2 fe block nP) s = .ok ((L, Q), s')) :
    ∀ c ∈ L, c.cv.name ∈ block.map (·.cv.name) := by
  unfold Ind.checkIndDeltaF2 at h
  obtain ⟨ok0, s1, -, h⟩ := bind_ok h
  cases ok0 with
  | false =>
    simp only [Bool.not_false, ite_true] at h
    cases h
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
    obtain ⟨rb, s2, hrb, h⟩ := bind_ok h
    cases rb with
    | error e =>
      dsimp only at h
      cases h
    | ok p =>
      dsimp only at h
      rw [ConLecheX86.Prove.F11.Drv.checkBlockDelta_eqF2 .verified fe block p] at h
      obtain ⟨pair, s3, hpair, h⟩ := bind_ok h
      obtain ⟨Q0, s4, -, hpair⟩ := bind_ok hpair
      obtain ⟨cs, s5, hcs, hpair⟩ := bind_ok hpair
      obtain ⟨hp2, -⟩ := pure_ok hpair
      subst hp2
      dsimp only at h
      obtain ⟨recs, s6, -, h⟩ := bind_ok h
      obtain ⟨_, s7, -, h⟩ := bind_ok h
      obtain ⟨rr, s8, -, h⟩ := bind_ok h
      cases rr with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h
        cases h
      | true =>
        simp only [ite_true] at h
        obtain ⟨_, s9, -, h⟩ := bind_ok h
        obtain ⟨hpq, -⟩ := pure_ok h
        rw [Prod.mk.injEq] at hpq
        obtain ⟨rfl, -⟩ := hpq
        intro c hc
        exact readBlock_namesF2 hrb _
          (ConLecheX86.Prove.F11.Drv.BlockConstNames.blockConstants_namesF2 hcs c hc)

variable {C : CoreI} {K : ColdI C}

theorem indArmH_namesRF2 {b : List CInfoH} {nP : Nat} {σ σ' : DS C}
    (h : indArmHRF2 C K b nP σ = .ok ((), σ')) : NamesIn (b.map (·.cv.name)) σ σ' := by
  letI : Ind.IndCtx C.CS := indCtxR C K
  unfold indArmHRF2 at h
  split at h
  next => cases h
  next L Q c' hdel =>
    dsimp only at h
    split at h
    next => cases h
    next σ₂ h2 =>
      cases h
      have hfold := foldInstall_names L (b.map (·.cv.name)) _ σ₂
        (fun c hc => checkIndDelta_namesRF2 hdel c hc) h2
      intro k c0 hc0
      exact hfold k c0 hc0

end Ind

section Step

variable {C : CoreI} {K : ColdI C}

theorem thmM_namesRF2 {cv : CValH} {v : Handle} {σ σ' : DS C} (h : thmMRF2 C K cv v σ = .ok ((), σ')) :
    NamesIn [cv.name] σ σ' := by
  unfold thmMRF2 at h
  split at h
  next => cases h
  next σ1 h1 =>
    split at h
    next => cases h
    next σ2 h2 =>
      split at h
      next => cases h
      next σ3 h3 =>
        have e2 : σ2.env = σ1.env := by
          unfold propMF2 at h2
          dsimp only at h2
          repeat' split at h2
          all_goals first | (cases h2; done) | (cases h2; rfl)
        refine NamesIn.trans (NamesIn.of_env_eq ?_) (installH_names h (by simp [CInfoH.cv]))
        rw [valueM_envR h3, e2, checkConstantValM_envR h1]

theorem kind_namesRF2 (hq : QuotNamesOK K) {r : DeclH} {σ σ' : DS C}
    (hwf : ∀ cv : CValH, (r = .axiomDecl cv ∨ ∃ k, r = .quotDecl k cv) →
      (C.store σ.core).WF ∨ ∀ q, K.quotPinHitH (C.store σ.core) q cv ≠ some true)
    (h : (kindPartsHRF2 C K (indArmHRF2 C K)).kind r σ = .ok ((), σ')) : NamesIn r.names σ σ' := by
  cases r with
  | axiomDecl cv =>
    simp only [KindParts.kind, kindPartsHRF2, DeclH.kindH] at h
    exact axiomM_namesR hq (hwf cv (.inl rfl)) h
  | defnDecl cv v hint =>
    simp only [KindParts.kind, kindPartsHRF2, DeclH.kindH] at h
    exact (NamesIn.of_env_eq rfl).trans (defnM_namesR (σ := markM C cv v σ) h)
  | thmDecl cv v =>
    simp only [KindParts.kind, kindPartsHRF2, DeclH.kindH] at h
    exact (NamesIn.of_env_eq rfl).trans (thmM_namesRF2 (σ := markM C cv v σ) h)
  | opaqueDecl cv v =>
    simp only [KindParts.kind, kindPartsHRF2, DeclH.kindH] at h
    exact (NamesIn.of_env_eq rfl).trans (opaqueM_namesR (σ := markM C cv v σ) h)
  | quotDecl k cv =>
    simp only [KindParts.kind, kindPartsHRF2, DeclH.kindH] at h
    exact quotM_names hq (hwf cv (.inr ⟨k, rfl⟩)) h
  | indDecl b nP =>
    simp only [KindParts.kind, kindPartsHRF2, DeclH.kindH] at h
    exact indArmH_namesRF2 h

theorem declStep_theParts_namesRF2 (hq : QuotNamesOK K) (hG : GateQuotOK K)
    {front : ByteArray → ByteArray → Except Exit (DS C × List DeclH)} {r : DeclH} {σ σ' : DS C}
    (hwf : (C.store σ.core).WF)
    (h : declStep (thePartsRF2 C K (indArmHRF2 C K) front) r σ = .ok ((), σ')) : NamesIn r.names σ σ' := by
  obtain ⟨σ₀, hg, hk, -, -, -⟩ := declStep_inv h
  refine NamesIn.trans (NamesIn.of_env_eq (pinC_env hg)) (kind_namesRF2 hq (fun cv hr => ?_) hk)
  obtain ⟨p, c', hrun, rfl⟩ := ConLecheX86.Link.pinC_ok hg
  exact hG _ _ _ _ _ _ _ _ _ cv hr hwf hrun

end Step

end ConLecheX86.Prove.Cap16.Names
