import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailR2L
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Blk.RecsNodup

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L

namespace ConLecheX86.F2.Prove.F11.Blk.RecsNodup
open_if_ns ConLecheX86.Prove.F11.Blk.RecsNodup

variable {σ : Type} [IndCtx σ]

theorem targetRecPins_nodup {p : BlockShape} {block : List CInfoH} {s s' : σ} {u : Unit}
    (h : (targetRecPinsMkF2 p block : AM σ Unit) s = .ok (u, s')) :
    nameNodup (p.recs.map (·.cvR.name)) = true := by
  unfold targetRecPinsMkF2 at h
  try dsimp only at h
  have h := jp_unless_fail h
  try dsimp only at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  try dsimp only at h
  have h := jp_unless_fail h
  try dsimp only at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  try dsimp only at h
  have h := jp_unless_fail h
  try dsimp only at h
  cases hmem : p.members with
  | nil =>
    rw [hmem] at h
    try dsimp only at h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    try dsimp only at h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    try dsimp only at h
    have h := jp_unless_fail h
    try dsimp only at h
    exact (ConLecheX86.Prove.F11.Blk.RecsNodup.jp_unless_fail_cond h).1
  | cons ms rest =>
    rw [hmem] at h
    try dsimp only at h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    try dsimp only at h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    try dsimp only at h
    have h := jp_unless_fail h
    try dsimp only at h
    exact (ConLecheX86.Prove.F11.Blk.RecsNodup.jp_unless_fail_cond h).1

/-- **`genRecCheck` runs `targetRecPins` first**, so its acceptance carries the guard. -/
theorem genRecCheck_nodup {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {nb : Bool}
    {params : List Handle} {tbl : List NestCtorNf} {rd : ClassRead} {ms : List TargetMajor}
    {block : List CInfoH} {s s' : σ} {fe2 : EnvV} {out : List (CValH × TargetMajor × List Handle)}
    (h : genRecCheckF2 mode fe p nb params tbl rd ms block s = .ok ((fe2, out), s')) :
    nameNodup (p.recs.map (·.cvR.name)) = true := by
  unfold genRecCheckF2 at h
  obtain ⟨_, _, hpins, _⟩ := bind_ok h
  exact ConLecheX86.F2.Prove.F11.Blk.RecsNodup.targetRecPins_nodup hpins

/-- The same for `checkBlockRec`. -/
theorem checkBlockRec_nodup {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {nested : Bool}
    {params : List Handle} {tbl : List NestCtorNf} {rd : ClassRead} {ms : List TargetMajor}
    {block : List CInfoH} {s s' : σ} {fe2 : EnvV} {out : List (CValH × TargetMajor × List Handle)}
    (h : checkBlockRecF2 mode fe p nested params tbl rd ms block s = .ok ((fe2, out), s')) :
    nameNodup (p.recs.map (·.cvR.name)) = true :=
  ConLecheX86.F2.Prove.F11.Blk.RecsNodup.genRecCheck_nodup h

/-- **The tail's acceptance carries the guard.** `checkBlockTail` reaches `checkBlockRec` after three checks,
the constructor pushes' generation bump and a cache flush, all plain binds, and the shape it hands down is `q.p`. -/
theorem checkBlockTail_nodup {mode : ConLeche.CheckMode} {block : List CInfoH} {q : BlockPass}
    {Q : List ProjTableH} {s s' : σ} {fe₃ : EnvV}
    (h : checkBlockTailF2 mode block q Q s = .ok (fe₃, s')) :
    nameNodup (q.p.recs.map (·.cvR.name)) = true := by
  unfold checkBlockTailF2 at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, hrec, _⟩ := bind_ok h
  exact ConLecheX86.F2.Prove.F11.Blk.RecsNodup.checkBlockRec_nodup hrec

/-- `BlockShape.withSort` changes `resSort` and `isProp` and nothing else. -/
theorem withSort_recs {p : BlockShape} {hs : Handle} {t t' : σ} {p₁ : BlockShape}
    (h : (p.withSortF2 hs : AM σ BlockShape) t = .ok (p₁, t')) : p₁.recs = p.recs := by
  unfold BlockShape.withSortF2 at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  try dsimp only at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  try dsimp only at h
  rw [(pure_ok h).1]

/-- `checkBlockInds` returns `p.withSort s₀`, so the recursors are the entry shape's. -/
theorem checkBlockInds_recs {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {isRec : Bool}
    {t t' : σ} {fe₁ : EnvV} {p₁ : BlockShape}
    (h : checkBlockIndsF2 mode fe p isRec t = .ok ((fe₁, p₁), t')) : p₁.recs = p.recs := by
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
    rw [hp, ConLecheX86.F2.Prove.F11.Blk.RecsNodup.withSort_recs hws]

/-- The pass's `env1`/`p` are `checkBlockInds`' answer. -/
theorem checkBlockPass_recs {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {isRec : Bool}
    {t t' : σ} {q : BlockPass}
    (h : checkBlockPassOnceF2 mode fe p isRec t = .ok (q, t')) : q.p.recs = p.recs := by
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
  exact ConLecheX86.F2.Prove.F11.Blk.RecsNodup.checkBlockInds_recs hinds

theorem checkBlockQ_recs_nodup {mode : ConLeche.CheckMode} {fe : EnvV} {block : List CInfoH}
    {p₀ : BlockShape} {Q : List ProjTableH} {s s' : σ}
    (h : (ConLecheX86.F2.Prove.F11.Drv.checkBlockQ mode fe block p₀ : AM σ (List ProjTableH)) s = .ok (Q, s')) :
    nameNodup (p₀.recs.map (·.cvR.name)) = true := by
  unfold ConLecheX86.F2.Prove.F11.Drv.checkBlockQ at h
  try dsimp only at h
  obtain ⟨-, h⟩ := ConLecheX86.Prove.F11.Blk.RecsNodup.if_fail_else h
  try dsimp only at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  try dsimp only at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  try dsimp only at h
  obtain ⟨-, h⟩ := ConLecheX86.Prove.F11.Blk.RecsNodup.if_fail_else h
  try dsimp only at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  try dsimp only at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  try dsimp only at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  try dsimp only at h
  obtain ⟨_, _, hpass, h⟩ := bind_ok h
  try dsimp only at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  try dsimp only at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  try dsimp only at h
  obtain ⟨_, _, htail, _⟩ := bind_ok h
  have hr := ConLecheX86.F2.Prove.F11.Blk.RecsNodup.checkBlockPass_recs hpass
  have ht := ConLecheX86.F2.Prove.F11.Blk.RecsNodup.checkBlockTail_nodup htail
  rw [hr] at ht
  exact ht

end ConLecheX86.F2.Prove.F11.Blk.RecsNodup
