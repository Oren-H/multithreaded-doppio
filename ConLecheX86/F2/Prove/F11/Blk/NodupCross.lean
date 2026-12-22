import ConLecheX86.F2.Prove.F11.Blk.RecsNodup
import ConLecheX86.Prove.F11.Blk.NodupCross

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L

namespace ConLecheX86.F2.Prove.F11.Blk.NodupCross

variable {σ : Type} [IndCtx σ]

/-- **`blockConstantsF2`' answer is the three groups, concatenated**, with each group's own run (record
`blockConstants_split`). -/
theorem blockConstants_split {p : BlockShape} {t t' : σ} {cs : List CInfoH}
    (h : (blockConstantsF2 p : AM σ (List CInfoH)) t = .ok (cs, t')) :
    ∃ (isRec : Bool) (F R : List CInfoH) (t₁ t₂ t₃ : σ),
      blockIsRec p t = .ok (isRec, t₁) ∧
      blockFormers p isRec t₁ = .ok (F, t₂) ∧
      blockRecsF2 p p.recs t₂ = .ok (R, t₃) ∧
      cs = F ++ blockCtors p ++ R := by
  unfold blockConstantsF2 at h
  try dsimp only at h
  obtain ⟨isRec, t₁, hir, h⟩ := bind_ok h
  try dsimp only at h
  obtain ⟨fs, t₂, hfs, h⟩ := bind_ok h
  try dsimp only at h
  obtain ⟨rs, t₃, hrs, h⟩ := bind_ok h
  try dsimp only at h
  exact ⟨isRec, fs, rs, t₁, t₂, t₃, hir, hfs, hrs, (pure_ok h).1⟩

theorem blockRecs_names {p : BlockShape} :
    ∀ (rcs : List RecShape) (t t' : σ) (R : List CInfoH),
      blockRecsF2 p rcs t = .ok (R, t') → R.map (·.cv.name) = rcs.map (·.cvR.name)
  | [], t, t', R, h => by
    simp only [blockRecsF2] at h
    rw [(pure_ok h).1]
    rfl
  | rc :: rcs, t, t', R, h => by
    simp only [blockRecsF2] at h
    obtain ⟨_, t₁, _, h⟩ := bind_ok h
    try dsimp only at h
    obtain ⟨rest, t₂, hrest, h⟩ := bind_ok h
    try dsimp only at h
    rw [(pure_ok h).1]
    simp only [List.map_cons, blockRecs_names rcs t₁ t₂ rest hrest]
    rfl

theorem recs_nodup {mode : ConLeche.CheckMode} {fe : EnvV} {block : List CInfoH} {p₀ : BlockShape}
    {Q : List ProjTableH} {s s' t t' : σ} {R : List CInfoH}
    (hb : ∀ l : List Handle, nameNodup l = true → l.Nodup)
    (hq : (ConLecheX86.F2.Prove.F11.Drv.checkBlockQ mode fe block p₀ : AM σ (List ProjTableH)) s = .ok (Q, s'))
    (hr : blockRecsF2 p₀ p₀.recs t = .ok (R, t')) :
    (R.map (·.cv.name)).Nodup := by
  rw [blockRecs_names p₀.recs t t' R hr]
  exact hb _ (ConLecheX86.F2.Prove.F11.Blk.RecsNodup.checkBlockQ_recs_nodup hq)

theorem checkBlockPass_post' {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {isRec : Bool}
    {t t' : σ} {q : BlockPass} (h : checkBlockPassOnceF2 mode fe p isRec t = .ok (q, t')) :
    ∃ (fe₁ : EnvV) (p₁ : BlockShape) (tb : σ),
      checkBlockIndsF2 mode fe p isRec t = .ok ((fe₁, p₁), tb) ∧ q.env1 = fe₁ ∧ q.p = p₁ := by
  unfold checkBlockPassOnceF2 at h
  obtain ⟨⟨fe₁, p₁⟩, t₁, hinds, h⟩ := bind_ok h
  try dsimp only at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  try dsimp only at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  try dsimp only at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  try dsimp only at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  try dsimp only at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  try dsimp only at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  try dsimp only at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  try dsimp only at h
  have hq : q = _ := (pure_ok h).1
  exact ⟨fe₁, p₁, t₁, hinds, by rw [hq], by rw [hq]⟩

/-- `checkBlockIndsF2`' answer view IS `consBlockInds`' answer, at the shape it returns (record
`checkBlockInds_cons`). -/
theorem checkBlockInds_cons {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {isRec : Bool}
    {t t' : σ} {fe₁ : EnvV} {p₁ : BlockShape}
    (h : checkBlockIndsF2 mode fe p isRec t = .ok ((fe₁, p₁), t')) :
    ∃ (ta tb : σ), consBlockInds p₁ isRec (p.members.map (·.declared)) 0 fe ta = .ok (fe₁, tb) := by
  unfold checkBlockIndsF2 at h
  cases hmem : p.members with
  | nil =>
    rw [hmem] at h
    try dsimp only at h
    exact (fail_ok h).elim
  | cons ms₀ rest =>
    rw [hmem] at h
    try dsimp only at h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    try dsimp only at h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    try dsimp only at h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    try dsimp only at h
    obtain ⟨p₂, ta, _, h⟩ := bind_ok h
    try dsimp only at h
    obtain ⟨fe₂, tb, hcons, h⟩ := bind_ok h
    try dsimp only at h
    have he : (fe₁, p₁) = (fe₂, p₂) := (pure_ok h).1
    have h1 : fe₁ = fe₂ := congrArg Prod.fst he
    have h2 : p₁ = p₂ := congrArg Prod.snd he
    refine ⟨ta, tb, ?_⟩
    rw [h1, h2]
    exact hcons

theorem checkBlockPass_cons {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {isRec : Bool}
    {t t' : σ} {q : BlockPass} (h : checkBlockPassOnceF2 mode fe p isRec t = .ok (q, t')) :
    ∃ (ta tb : σ),
      consBlockInds q.p isRec (p.members.map (·.declared)) 0 fe ta = .ok (q.env1, tb) := by
  obtain ⟨fe₁, p₁, _, hinds, he, hp⟩ := checkBlockPass_post' h
  obtain ⟨ta, tb, hc⟩ := checkBlockInds_cons hinds
  exact ⟨ta, tb, by rw [he, hp]; exact hc⟩

end ConLecheX86.F2.Prove.F11.Blk.NodupCross
