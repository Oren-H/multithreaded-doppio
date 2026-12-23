import ConLecheX86.F2.Prove.F11.Blk.RecsNodup
import ConLecheX86.Prove.F11.Blk.RecsNodup

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L

namespace ConLecheX86.F2.Prove.F11.Blk.PassElim

variable {σ : Type} [IndCtx σ]

/-- `BlockShape.withSort` keeps `elim`. -/
theorem withSort_elim {p : BlockShape} {hs : Handle} {t t' : σ} {p₁ : BlockShape}
    (h : (p.withSortF2 hs : AM σ BlockShape) t = .ok (p₁, t')) : p₁.elim = p.elim := by
  unfold BlockShape.withSortF2 at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  try dsimp only at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  try dsimp only at h
  rw [(pure_ok h).1]

/-- `checkBlockInds` returns `p.withSort s₀`, so the eliminator is the entry shape's. -/
theorem checkBlockInds_elim {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {isRec : Bool}
    {t t' : σ} {fe₁ : EnvV} {p₁ : BlockShape}
    (h : checkBlockIndsF2 mode fe p isRec t = .ok ((fe₁, p₁), t')) : p₁.elim = p.elim := by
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
    obtain ⟨p₂, _, hws, h⟩ := bind_ok h
    try dsimp only at h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    try dsimp only at h
    have he : (fe₁, p₁) = _ := (pure_ok h).1
    have hp : p₁ = p₂ := congrArg Prod.snd he
    rw [hp, ConLecheX86.F2.Prove.F11.Blk.PassElim.withSort_elim hws]

/-- **The pass's `q.p` has the entry shape's eliminator**. -/
theorem checkBlockPass_elim {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {isRec : Bool}
    {t t' : σ} {q : BlockPass}
    (h : checkBlockPassOnceF2 mode fe p isRec t = .ok (q, t')) : q.p.elim = p.elim := by
  unfold checkBlockPassOnceF2 at h
  obtain ⟨⟨fe₁, p₁⟩, _, hinds, h⟩ := bind_ok h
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
  rw [hq]
  exact ConLecheX86.F2.Prove.F11.Blk.PassElim.checkBlockInds_elim hinds

end ConLecheX86.F2.Prove.F11.Blk.PassElim
