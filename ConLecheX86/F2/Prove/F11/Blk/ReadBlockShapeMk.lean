import ConLecheX86.Prove.F11.Blk.ElimLive110
import ConLecheX86.Prove.F11.Blk.RecsRules110
import ConLecheX86.F2.Models.AliasBlk

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F11.Blk.ReadBlockLpsMk

open ConLecheX86.Prove.F11.Blk.ReadBlockLps

variable {σ : Type} [IndCtx σ]

theorem readBlockShapeMk_lps {nPd : Nat} {block : List CInfoH} {s s' : σ} {p : BlockShape}
    (h : Ind.readBlockShapeMk nPd block s = .ok (.ok p, s')) : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps := by
  unfold Ind.readBlockShapeMk at h
  rcases hb : blockSplit block with _ | ⟨cvTs, cs, rs⟩
  · rw [hb] at h; exact (pure_err_ne h).elim
  rw [hb] at h
  rcases cvTs with _ | ⟨cvT0, cvTs'⟩
  · exact (pure_err_ne h).elim
  rcases rs with _ | ⟨⟨cvR0, r1, r2, r3, r4⟩, rs'⟩
  · exact (pure_err_ne h).elim
  dsimp only at h
  obtain ⟨r, s1, -, h⟩ := bind_ok h
  rcases r with e | ns
  · exact (pure_err_ne h).elim
  dsimp only at h
  cases htl : (cvT0 :: cvTs').all (fun c => c.levelParams == cvT0.levelParams)
  · simp only [htl, Bool.not_false, ite_true] at h
    exact (pure_err_ne h).elim
  simp only [htl, Bool.not_true, Bool.false_eq_true, ite_false] at h
  cases hcp : cs.all (fun c => c.2.1 == nPd)
  · simp only [hcp, Bool.not_false, ite_true] at h
    exact (pure_err_ne h).elim
  simp only [hcp, Bool.not_true, Bool.false_eq_true, ite_false] at h
  cases hcl : cs.all (fun c => c.1.levelParams == cvT0.levelParams)
  · simp only [hcl, Bool.not_false, ite_true] at h
    split at h <;> exact (pure_err_ne h).elim
  simp only [hcl, Bool.not_true, Bool.false_eq_true, ite_false] at h
  have key : ∀ (groups : List (List (CValH × Nat))) (recsL : List RecShape) (o : Option Handle) {sv' : Handle}
      {ip : Bool} {st : σ},
      (match o with
        | some elim => pure (.ok ⟨((((cvT0 :: cvTs').zip ns).zip groups).map fun a => ⟨a.1.1, a.1.1, a.1.2, a.2⟩),
            recsL, nPd, elim, sv', true, ip, none⟩)
        | none => do
          let anon ← internNNode .anonymous
          pure (.ok ⟨((((cvT0 :: cvTs').zip ns).zip groups).map fun a => ⟨a.1.1, a.1.1, a.1.2, a.2⟩),
            recsL, nPd, anon, sv', false, ip, none⟩) : AM σ (Except CheckError BlockShape)) st = .ok (.ok p, s') →
      ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps := by
    intro groups recsL o sv' ip st ho
    rcases o with _ | elim
    · obtain ⟨anon, s8, -, ho⟩ := bind_ok ho
      obtain ⟨hp, -⟩ := pure_ok ho
      cases hp
      exact members_lps cvT0 cvTs' ns groups htl
    · obtain ⟨hp, -⟩ := pure_ok ho
      cases hp
      exact members_lps cvT0 cvTs' ns groups htl
  obtain ⟨sv, s2, -, h⟩ := bind_ok h
  rcases sv with _ | q
  · dsimp only at h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    exact key _ _ _ h
  · dsimp only at h
    obtain ⟨d, s3, -, h⟩ := bind_ok h
    cases d <;> (try dsimp only at h) <;>
    · obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      exact key _ _ _ h

end ConLecheX86.Prove.F11.Blk.ReadBlockLpsMk

namespace ConLecheX86.Prove.F11.Blk.RecsMk

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2
open ConLecheX86.Prove.F11.Blk.ReadBlockLps (bind_ok pure_ok pure_err_ne)
open ConLecheX86.Prove.F11.Blk.PartRecs

variable {σ : Type} [IndCtx σ]

theorem readBlockShapeMk_recs_cv {nPd : Nat} {block : List CInfoH} {s s' : σ} {p : BlockShape}
    (h : Ind.readBlockShapeMk nPd block s = .ok (.ok p, s')) :
    ∀ rc ∈ p.recs, ∃ c ∈ block, c.cv = rc.cvR := by
  unfold Ind.readBlockShapeMk at h
  rcases hb : blockSplit block with _ | ⟨cvTs, cs, rs⟩
  · rw [hb] at h; exact (pure_err_ne h).elim
  rw [hb] at h
  rcases cvTs with _ | ⟨cvT0, cvTs'⟩
  · exact (pure_err_ne h).elim
  rcases rs with _ | ⟨⟨cvR0, a1, a2, a3, a4⟩, rs'⟩
  · exact (pure_err_ne h).elim
  dsimp only at h
  obtain ⟨r0, s1, -, h⟩ := bind_ok h
  rcases r0 with e | ns
  · exact (pure_err_ne h).elim
  dsimp only at h
  cases htl : (cvT0 :: cvTs').all (fun c => c.levelParams == cvT0.levelParams)
  · simp only [htl, Bool.not_false, ite_true] at h
    exact (pure_err_ne h).elim
  simp only [htl, Bool.not_true, Bool.false_eq_true, ite_false] at h
  cases hcp : cs.all (fun c => c.2.1 == nPd)
  · simp only [hcp, Bool.not_false, ite_true] at h
    exact (pure_err_ne h).elim
  simp only [hcp, Bool.not_true, Bool.false_eq_true, ite_false] at h
  cases hcl : cs.all (fun c => c.1.levelParams == cvT0.levelParams)
  · simp only [hcl, Bool.not_false, ite_true] at h
    split at h <;> exact (pure_err_ne h).elim
  simp only [hcl, Bool.not_true, Bool.false_eq_true, ite_false] at h
  have key : ∀ (groups : List (List (CValH × Nat))) (recsL : List RecShape) (o : Option Handle)
      {sv' : Handle} {ip : Bool} {st : σ},
      (match o with
        | some elim => pure (.ok ⟨((((cvT0 :: cvTs').zip ns).zip groups).map fun a => ⟨a.1.1, a.1.1, a.1.2, a.2⟩),
            recsL, nPd, elim, sv', true, ip, none⟩)
        | none => do
          let anon ← internNNode .anonymous
          pure (.ok ⟨((((cvT0 :: cvTs').zip ns).zip groups).map fun a => ⟨a.1.1, a.1.1, a.1.2, a.2⟩),
            recsL, nPd, anon, sv', false, ip, none⟩) : AM σ (Except CheckError BlockShape)) st
        = .ok (.ok p, s') → p.recs = recsL := by
    intro groups recsL o sv' ip st ho
    rcases o with _ | elim
    · obtain ⟨anon, s8, -, ho⟩ := bind_ok ho
      obtain ⟨hp, -⟩ := pure_ok ho
      cases hp
      rfl
    · obtain ⟨hp, -⟩ := pure_ok ho
      cases hp
      rfl
  have hmem := split_mem block hb
  obtain ⟨sv, s2, -, h⟩ := bind_ok h
  rcases sv with _ | q
  · dsimp only at h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨recsL, s7, hmap, h⟩ := bind_ok h
    rw [key _ _ _ h]
    intro rc hrc
    obtain ⟨r, hr, hcv⟩ := mapM_cvR_mem (f := _)
      (fun r rc0 sa sb hfr => by
        obtain ⟨tgt, st1, -, hfr⟩ := bind_ok hfr
        obtain ⟨hv, -⟩ := pure_ok hfr
        cases hv
        rfl) _ hmap rc hrc
    obtain ⟨c, hc, hccv⟩ := hmem r hr
    exact ⟨c, hc, by rw [hccv, hcv]⟩
  · dsimp only at h
    obtain ⟨d, s3, -, h⟩ := bind_ok h
    cases d <;> (try dsimp only at h) <;>
    · obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨recsL, s7, hmap, h⟩ := bind_ok h
      rw [key _ _ _ h]
      intro rc hrc
      obtain ⟨r, hr, hcv⟩ := mapM_cvR_mem (f := _)
        (fun r rc0 sa sb hfr => by
          obtain ⟨tgt, st1, -, hfr⟩ := bind_ok hfr
          obtain ⟨hv, -⟩ := pure_ok hfr
          cases hv
          rfl) _ hmap rc hrc
      obtain ⟨c, hc, hccv⟩ := hmem r hr
      exact ⟨c, hc, by rw [hccv, hcv]⟩

end ConLecheX86.Prove.F11.Blk.RecsMk

namespace ConLecheX86.Prove.F11.Blk.RulesMk

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2
open ConLecheX86.Prove.F11.Blk.ReadBlockLps (bind_ok pure_ok pure_err_ne)
open ConLecheX86.Prove.F11.Blk.PartRules

variable {σ : Type} [IndCtx σ]

theorem readBlockShapeMk_recs_rules {nPd : Nat} {block : List CInfoH} {s s' : σ} {p : BlockShape}
    (h : Ind.readBlockShapeMk nPd block s = .ok (.ok p, s')) :
    ∀ rc ∈ p.recs, ∃ c ∈ block, recRules c = rc.rules := by
  unfold Ind.readBlockShapeMk at h
  rcases hb : blockSplit block with _ | ⟨cvTs, cs, rs⟩
  · rw [hb] at h; exact (pure_err_ne h).elim
  rw [hb] at h
  rcases cvTs with _ | ⟨cvT0, cvTs'⟩
  · exact (pure_err_ne h).elim
  rcases rs with _ | ⟨⟨cvR0, a1, a2, a3, a4⟩, rs'⟩
  · exact (pure_err_ne h).elim
  dsimp only at h
  obtain ⟨r0, s1, -, h⟩ := bind_ok h
  rcases r0 with e | ns
  · exact (pure_err_ne h).elim
  dsimp only at h
  cases htl : (cvT0 :: cvTs').all (fun c => c.levelParams == cvT0.levelParams)
  · simp only [htl, Bool.not_false, ite_true] at h
    exact (pure_err_ne h).elim
  simp only [htl, Bool.not_true, Bool.false_eq_true, ite_false] at h
  cases hcp : cs.all (fun c => c.2.1 == nPd)
  · simp only [hcp, Bool.not_false, ite_true] at h
    exact (pure_err_ne h).elim
  simp only [hcp, Bool.not_true, Bool.false_eq_true, ite_false] at h
  cases hcl : cs.all (fun c => c.1.levelParams == cvT0.levelParams)
  · simp only [hcl, Bool.not_false, ite_true] at h
    split at h <;> exact (pure_err_ne h).elim
  simp only [hcl, Bool.not_true, Bool.false_eq_true, ite_false] at h
  have key : ∀ (groups : List (List (CValH × Nat))) (recsL : List RecShape) (o : Option Handle)
      {sv' : Handle} {ip : Bool} {st : σ},
      (match o with
        | some elim => pure (.ok ⟨((((cvT0 :: cvTs').zip ns).zip groups).map fun a => ⟨a.1.1, a.1.1, a.1.2, a.2⟩),
            recsL, nPd, elim, sv', true, ip, none⟩)
        | none => do
          let anon ← internNNode .anonymous
          pure (.ok ⟨((((cvT0 :: cvTs').zip ns).zip groups).map fun a => ⟨a.1.1, a.1.1, a.1.2, a.2⟩),
            recsL, nPd, anon, sv', false, ip, none⟩) : AM σ (Except CheckError BlockShape)) st
        = .ok (.ok p, s') → p.recs = recsL := by
    intro groups recsL o sv' ip st ho
    rcases o with _ | elim
    · obtain ⟨anon, s8, -, ho⟩ := bind_ok ho
      obtain ⟨hp, -⟩ := pure_ok ho
      cases hp
      rfl
    · obtain ⟨hp, -⟩ := pure_ok ho
      cases hp
      rfl
  have hmem := split_rules block hb
  obtain ⟨sv, s2, -, h⟩ := bind_ok h
  rcases sv with _ | q
  · dsimp only at h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨recsL, s7, hmap, h⟩ := bind_ok h
    rw [key _ _ _ h]
    intro rc hrc
    obtain ⟨r, hr, hcv⟩ := mapM_rules_mem (f := _)
      (fun r rc0 sa sb hfr => by
        obtain ⟨tgt, st1, -, hfr⟩ := bind_ok hfr
        obtain ⟨hv, -⟩ := pure_ok hfr
        cases hv
        rfl) _ hmap rc hrc
    obtain ⟨c, hc, hccv⟩ := hmem r hr
    exact ⟨c, hc, by rw [hccv, hcv]⟩
  · dsimp only at h
    obtain ⟨d, s3, -, h⟩ := bind_ok h
    cases d <;> (try dsimp only at h) <;>
    · obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨recsL, s7, hmap, h⟩ := bind_ok h
      rw [key _ _ _ h]
      intro rc hrc
      obtain ⟨r, hr, hcv⟩ := mapM_rules_mem (f := _)
        (fun r rc0 sa sb hfr => by
          obtain ⟨tgt, st1, -, hfr⟩ := bind_ok hfr
          obtain ⟨hv, -⟩ := pure_ok hfr
          cases hv
          rfl) _ hmap rc hrc
      obtain ⟨c, hc, hccv⟩ := hmem r hr
      exact ⟨c, hc, by rw [hccv, hcv]⟩

end ConLecheX86.Prove.F11.Blk.RulesMk

namespace ConLecheX86.Prove.F11.Blk.ElimMk

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Blk.ReadBlockLps (bind_ok pure_ok pure_err_ne)
open ConLecheX86.Prove.F11.Blk.Elim

variable {σ : Type} [IndCtx σ]

theorem readBlockShapeMk_elim {nPd : Nat} {block : List CInfoH} {s s' : σ} {p : BlockShape}
    (h : Ind.readBlockShapeMk nPd block s = .ok (.ok p, s')) :
    (∃ c ∈ block, p.elim ∈ c.cv.lps) ∨
      ∃ s0 : σ, (internNNode NodeN.anonymous : AM σ Handle) s0 = .ok (p.elim, s') := by
  unfold Ind.readBlockShapeMk at h
  rcases hb : blockSplit block with _ | ⟨cvTs, cs, rs⟩
  · rw [hb] at h; exact (pure_err_ne h).elim
  rw [hb] at h
  rcases cvTs with _ | ⟨cvT0, cvTs'⟩
  · exact (pure_err_ne h).elim
  rcases rs with _ | ⟨⟨cvR0, a1, a2, a3, a4⟩, rs'⟩
  · exact (pure_err_ne h).elim
  dsimp only at h
  obtain ⟨r0, s1, -, h⟩ := bind_ok h
  rcases r0 with e | ns
  · exact (pure_err_ne h).elim
  dsimp only at h
  cases htl : (cvT0 :: cvTs').all (fun c => c.levelParams == cvT0.levelParams)
  · simp only [htl, Bool.not_false, ite_true] at h
    exact (pure_err_ne h).elim
  simp only [htl, Bool.not_true, Bool.false_eq_true, ite_false] at h
  cases hcp : cs.all (fun c => c.2.1 == nPd)
  · simp only [hcp, Bool.not_false, ite_true] at h
    exact (pure_err_ne h).elim
  simp only [hcp, Bool.not_true, Bool.false_eq_true, ite_false] at h
  cases hcl : cs.all (fun c => c.1.levelParams == cvT0.levelParams)
  · simp only [hcl, Bool.not_false, ite_true] at h
    split at h <;> exact (pure_err_ne h).elim
  simp only [hcl, Bool.not_true, Bool.false_eq_true, ite_false] at h
  have key : ∀ (groups : List (List (CValH × Nat))) (recsL : List RecShape) (o : Option Handle)
      {sv' : Handle} {ip : Bool} {st : σ},
      (match o with
        | some elim => pure (.ok ⟨((((cvT0 :: cvTs').zip ns).zip groups).map fun a => ⟨a.1.1, a.1.1, a.1.2, a.2⟩),
            recsL, nPd, elim, sv', true, ip, none⟩)
        | none => do
          let anon ← internNNode .anonymous
          pure (.ok ⟨((((cvT0 :: cvTs').zip ns).zip groups).map fun a => ⟨a.1.1, a.1.1, a.1.2, a.2⟩),
            recsL, nPd, anon, sv', false, ip, none⟩) : AM σ (Except CheckError BlockShape)) st
        = .ok (.ok p, s') →
      (∃ e, o = some e ∧ p.elim = e) ∨
        ∃ s0 : σ, (internNNode NodeN.anonymous : AM σ Handle) s0 = .ok (p.elim, s') := by
    intro groups recsL o sv' ip st ho
    rcases o with _ | elim
    · obtain ⟨anon, s8, han, ho⟩ := bind_ok ho
      obtain ⟨hp, hs⟩ := pure_ok ho
      cases hp
      subst hs
      exact Or.inr ⟨st, han⟩
    · obtain ⟨hp, -⟩ := pure_ok ho
      cases hp
      exact Or.inl ⟨elim, rfl, rfl⟩
  obtain ⟨c0, hc0, hc0cv⟩ := PartRecs.split_mem block hb (cvR0, a1, a2, a3, a4) (List.mem_cons_self ..)
  have hlarge : ∀ e : Handle, (match cvR0.levelParams with
      | [] => none
      | elim :: relps => if relps == cvT0.levelParams && !cvT0.levelParams.contains elim then some elim
          else none) = some e → ∃ c ∈ block, e ∈ c.cv.lps := by
    intro e he
    refine ⟨c0, hc0, ?_⟩
    rw [hc0cv]
    show e ∈ cvR0.levelParams
    revert he
    cases cvR0.levelParams with
    | nil => intro he; cases he
    | cons a r =>
      intro he
      dsimp only at he
      split at he
      · cases he; exact List.mem_cons_self ..
      · cases he
  obtain ⟨sv, s2, -, h⟩ := bind_ok h
  rcases sv with _ | q
  · dsimp only at h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨recsL, s7, -, h⟩ := bind_ok h
    rcases key _ _ _ h with ⟨e, hoe, hpe⟩ | hin
    · rw [hpe]; exact Or.inl (hlarge e hoe)
    · exact Or.inr hin
  · dsimp only at h
    obtain ⟨d, s3, -, h⟩ := bind_ok h
    cases d <;> (try dsimp only at h) <;>
    · obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨recsL, s7, -, h⟩ := bind_ok h
      rcases key _ _ _ h with ⟨e, hoe, hpe⟩ | hin
      · rw [hpe]; exact Or.inl (hlarge e hoe)
      · exact Or.inr hin

end ConLecheX86.Prove.F11.Blk.ElimMk
