import ConLecheX86.Prove.F9.DeclStepNames
import ConLecheX86.F2.Models.AliasBlk

open Kraken.X64

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F11.Blk.ReadBlockLps (bind_ok pure_ok pure_err_ne)
open ConLecheX86.Prove.Cap16.Names (split_cv blockGroups_mem)

namespace ConLecheX86.Prove.Cap16.NamesMk

section Shape

variable {σ : Type} [Ind.IndCtx σ]

theorem readBlockShape_decl_ctorMk {nPd : Nat} {block : List CInfoH} {s s' : σ} {p : Ind.BlockShape}
    (h : Ind.readBlockShapeMk nPd block s = .ok (.ok p, s')) :
    (∀ ms ∈ p.members, ∃ c ∈ block, c.cv = ms.declared) ∧
      (∀ ct ∈ p.allCtors, ∃ c ∈ block, c.cv = ct.1) := by
  unfold Ind.readBlockShapeMk at h
  rcases hb : Ind.blockSplit block with _ | ⟨cvTs, cs, rs⟩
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
  have fin : ∀ (groups : List (List (CValH × Nat))),
      (∀ g ∈ groups, ∀ ct ∈ g, ct ∈ cs.map fun c => (c.1, c.2.2)) →
      p.members = ((((cvT0 :: cvTs').zip ns).zip groups).map fun a => ⟨a.1.1, a.1.1, a.1.2, a.2⟩) →
      (∀ ms ∈ p.members, ∃ c ∈ block, c.cv = ms.declared) ∧
        (∀ ct ∈ p.allCtors, ∃ c ∈ block, c.cv = ct.1) := by
    intro groups hgm hm
    obtain ⟨hT, hC, -⟩ := split_cv block hb
    constructor
    · intro ms hms
      rw [hm] at hms
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hms
      obtain ⟨⟨cvX, nX⟩, g⟩ := a
      exact hT cvX (List.of_mem_zip (List.of_mem_zip ha).1).1
    · intro ct hct
      simp only [Ind.BlockShape.allCtors, hm, List.mem_flatten, List.mem_map] at hct
      obtain ⟨g, ⟨ms, hms, rfl⟩, hin⟩ := hct
      obtain ⟨a, ha, rfl⟩ := hms
      obtain ⟨⟨cvX, nX⟩, gX⟩ := a
      have hgX : gX ∈ groups := (List.of_mem_zip ha).2
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 (hgm gX hgX ct hin)
      exact hC c0 hc0
  obtain ⟨sv, s2, -, h⟩ := bind_ok h
  rcases sv with _ | q
  · dsimp only at h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨groups, s7, hg, h⟩ := bind_ok h
    obtain ⟨recsL, s8, -, h⟩ := bind_ok h
    refine fin groups (blockGroups_mem hg) ?_
    rcases hlp : cvR0.levelParams with _ | ⟨el0, relps⟩
    · simp only [hlp] at h
      obtain ⟨anon, s9, -, h⟩ := bind_ok h
      obtain ⟨hp, -⟩ := pure_ok h
      cases hp
      rfl
    · simp only [hlp] at h
      cases hc : relps == cvT0.levelParams && !cvT0.levelParams.contains el0
      · simp only [hc, Bool.false_eq_true, ite_false, reduceIte] at h
        obtain ⟨anon, s9, -, h⟩ := bind_ok h
        obtain ⟨hp, -⟩ := pure_ok h
        cases hp
        rfl
      · simp only [hc, ite_true, reduceIte] at h
        obtain ⟨hp, -⟩ := pure_ok h
        cases hp
        rfl
  · dsimp only at h
    obtain ⟨d, s3, -, h⟩ := bind_ok h
    cases d <;> (try dsimp only at h) <;>
    · obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨groups, s7, hg, h⟩ := bind_ok h
      obtain ⟨recsL, s8, -, h⟩ := bind_ok h
      refine fin groups (blockGroups_mem hg) ?_
      rcases hlp : cvR0.levelParams with _ | ⟨el0, relps⟩
      · simp only [hlp] at h
        obtain ⟨anon, s9, -, h⟩ := bind_ok h
        obtain ⟨hp, -⟩ := pure_ok h
        cases hp
        rfl
      · simp only [hlp] at h
        cases hc : relps == cvT0.levelParams && !cvT0.levelParams.contains el0
        · simp only [hc, Bool.false_eq_true, ite_false, reduceIte] at h
          obtain ⟨anon, s9, -, h⟩ := bind_ok h
          obtain ⟨hp, -⟩ := pure_ok h
          cases hp
          rfl
        · simp only [hc, ite_true, reduceIte] at h
          obtain ⟨hp, -⟩ := pure_ok h
          cases hp
          rfl

end Shape

end ConLecheX86.Prove.Cap16.NamesMk
