import ConLecheX86.F2.Prove.F11.Blk.ReadBlockCuts2
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockModel2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (lo32 hi32 TierI IArgs RsTgt)

namespace ConLecheX86.F2.Prove.F11.Blk.RbCut
open_if_ns ConLecheX86.Prove.F11.Blk.RbCut ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

/-- One step of `mRecs`. -/
def recStep {σ : Type} [IndCtx σ] (names : List Handle) (r : CValH × Nat × Nat × Bool × List RecRuleH) :
    AM σ RecShape := do
  let tgt ← recTargetOf names r.2.1 r.1.type
  pure (⟨r.1, r.2.2.1, r.2.1, tgt, r.2.2.2.2, r.2.2.2.1⟩ : RecShape)

theorem mRecs_eq {σ : Type} [IndCtx σ] (names : List Handle) (rs : List (CValH × Nat × Nat × Bool × List RecRuleH)) :
    (mRecs names rs : AM σ (List RecShape)) = rs.mapM (recStep names) := rfl

theorem mRecs_run {σ : Type} [IndCtx σ] (names : List Handle) (s : σ) :
    ∀ (rs : List (CValH × Nat × Nat × Bool × List RecRuleH)) (tg : Nat → Nat),
    (∀ j (hj : j < rs.length), recTargetOf names rs[j].2.1 rs[j].1.type s = .ok (tg j, s)) →
    (rs.mapM (recStep names) : AM σ (List RecShape)) s =
      .ok (rs.mapIdx fun j r => (⟨r.1, r.2.2.1, r.2.1, tg j, r.2.2.2.2, r.2.2.2.1⟩ : RecShape), s)
  | [], _, _ => rfl
  | r :: rs, tg, h => by
    have h0 : recTargetOf names r.2.1 r.1.type s = .ok (tg 0, s) := h 0 (by simp)
    have ih := mRecs_run names s rs (fun j => tg (j + 1)) (fun j hj => h (j + 1) (by simp; omega))
    have hst : (recStep names r : AM σ RecShape) s =
        .ok ((⟨r.1, r.2.2.1, r.2.1, tg 0, r.2.2.2.2, r.2.2.2.1⟩ : RecShape), s) := by
      unfold recStep; rw [RbmAux.bind_run h0]; rfl
    rw [List.mapM_cons, List.mapIdx_cons, RbmAux.bind_run hst, RbmAux.bind_run ih]
    rfl

variable {T : TierI}

theorem rsFields_of_upTo_at {a : IArgs T RbA} {rw : List (BitVec 64)} {recsL : List RecShape} {s s' : RState}
    (hblk : F1.Decl.BlockAt a.a.b.bw a.a.b.top a.a.o a.a.block) (hbtop : a.a.b.top ≤ a.a.b.bw.length)
    (hrhs : ∀ c ∈ a.a.block, ∀ ru ∈ recRules c, ru.rhs < 2 ^ 32) (hrs : RsUpTo a rw a.a.nR)
    (htg : ∀ j (hj : j < (recs a).length), @recTargetOf RState T.I (names a) (recs a)[j].2.1 (recs a)[j].1.type s =
      .ok ((lo32 rw (6 * j + 2)).toNat, s))
    (hm : (@mRecs RState T.I (names a) (recs a)) s = .ok (recsL, s'))
    {p : BlockShape} (hp : p.recs = recsL) : RsFields a.a.b p rw ∧ RsTgt p rw := by
  obtain ⟨hlen, hW⟩ := hrs
  have hnR : (recs a).length = a.a.nR := (parts_len hblk).2.2
  have hrun := @mRecs_run RState T.I (names a) s (recs a) (fun j => (lo32 rw (6 * j + 2)).toNat) htg
  rw [← @mRecs_eq RState T.I, hm] at hrun
  have hL : recsL = (recs a).mapIdx fun j r =>
      (⟨r.1, r.2.2.1, r.2.1, (lo32 rw (6 * j + 2)).toNat, r.2.2.2.2, r.2.2.2.1⟩ : RecShape) := by
    have := congrArg (fun e => match e with | .ok q => q.1 | .error _ => []) hrun
    simpa using this
  subst hp
  have hpl : p.recs.length = a.a.nR := by rw [hL, List.length_mapIdx, hnR]
  have hget : ∀ j (hj : j < p.recs.length), ∃ (hj' : j < (recs a).length), p.recs[j] =
      (⟨(recs a)[j].1, (recs a)[j].2.2.1, (recs a)[j].2.1, (lo32 rw (6 * j + 2)).toNat, (recs a)[j].2.2.2.2,
        (recs a)[j].2.2.2.1⟩ : RecShape) := by
    intro j hj
    refine ⟨by omega, ?_⟩
    simp only [hL, List.getElem_mapIdx]
  refine ⟨⟨by omega, fun j hj => ?_⟩, ⟨by omega, fun j hj => ?_⟩⟩
  · obtain ⟨hj', he⟩ := hget j hj
    have w := hW j (recs a)[j] (by omega) (List.getElem?_eq_getElem hj')
    rw [he]
    refine ⟨w.name, w.type, w.mI, w.rP, ?_, ?_, w.nrules, w.lps, ?_, w.isK⟩
    · rw [← w.mI]; exact BitVec.isLt _
    · rw [← w.rP]; exact BitVec.isLt _
    · have hm' := rec_at hblk (List.getElem?_eq_getElem hj')
      obtain ⟨-, -, -, -, -, hru⟩ := hm'
      have hend : a.a.o + recW (recs a) a.a.nT a.a.nC j + 4 + 2 * (recs a)[j].2.2.2.2.length ≤ a.a.b.top :=
        rec_end hblk (List.getElem?_eq_getElem hj')
      obtain ⟨d, hd, -, hdr⟩ := mem_rec hblk (List.getElem_mem hj')
      refine ⟨a.a.o + recW (recs a) a.a.nT a.a.nC j + 4, ?_, Nat.le_trans hend hbtop,
        fun rl hrl => hrhs d hd rl (by rw [hdr]; exact hrl), hru⟩
      rw [w.rules]
      apply BitVec.eq_of_toNat_eq
      simp only [recA, RbA.a, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  · obtain ⟨hj', he⟩ := hget j hj
    rw [he]

theorem rsFields_of_upTo {a : IArgs T RbA} {rw : List (BitVec 64)} {recsL : List RecShape}
    (hblk : F1.Decl.BlockAt a.a.b.bw a.a.b.top a.a.o a.a.block) (hbtop : a.a.b.top ≤ a.a.b.bw.length)
    (hrhs : ∀ c ∈ a.a.block, ∀ ru ∈ recRules c, ru.rhs < 2 ^ 32) (hrs : RsUpTo a rw a.a.nR)
    (hm : (@mRecs RState T.I (names a) (recs a)) a.σ = .ok (recsL, a.σ))
    {p : BlockShape} (hp : p.recs = recsL) : RsFields a.a.b p rw ∧ RsTgt p rw :=
  rsFields_of_upTo_at hblk hbtop hrhs hrs
    (fun j hj => (hrs.2 j (recs a)[j] (by have hnR : (recs a).length = a.a.nR := (parts_len hblk).2.2; omega)
      (List.getElem?_eq_getElem hj)).tgt) hm hp

theorem rsFields_of_upTo_ext {a : IArgs T RbA} {rw : List (BitVec 64)} {recsL : List RecShape} {s s' : RState}
    (hblk : F1.Decl.BlockAt a.a.b.bw a.a.b.top a.a.o a.a.block) (hbtop : a.a.b.top ≤ a.a.b.bw.length)
    (hrhs : ∀ c ∈ a.a.block, ∀ ru ∈ recRules c, ru.rhs < 2 ^ 32) (hrs : RsUpTo a rw a.a.nR)
    (hwf : (@IndCtx.store RState T.I a.σ).WF) (hwf' : (@IndCtx.store RState T.I s).WF)
    (hx : (@IndCtx.store RState T.I a.σ).Ext (@IndCtx.store RState T.I s))
    (hty : ∀ r ∈ recs a, ((@IndCtx.store RState T.I a.σ).viewE? r.1.type).isSome)
    (hm : (@mRecs RState T.I (names a) (recs a)) s = .ok (recsL, s'))
    {p : BlockShape} (hp : p.recs = recsL) : RsFields a.a.b p rw ∧ RsTgt p rw :=
  rsFields_of_upTo_at hblk hbtop hrhs hrs
    (fun j hj => @recTargetOf_ext RState T.I _ _ _ _ _ _ hwf hwf' hx (hty _ (List.getElem_mem hj))
      (hrs.2 j (recs a)[j] (by have hnR : (recs a).length = a.a.nR := (parts_len hblk).2.2; omega) (List.getElem?_eq_getElem hj)).tgt) hm hp

end ConLecheX86.F2.Prove.F11.Blk.RbCut
