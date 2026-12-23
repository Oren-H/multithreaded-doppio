import ConLecheX86.Prove.F11.Blk.RecsNodup
import ConLecheX86.M4b.Proof.Facts.Env

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L

namespace ConLecheX86.Prove.F11.Blk.NodupCross

/-- **Two groups.** A `Nodup` of each and a name difference across them is a `Nodup` of the concatenation. -/
theorem nodup_two {L R : List CInfoH}
    (hL : (L.map (·.cv.name)).Nodup) (hR : (R.map (·.cv.name)).Nodup)
    (hLR : ∀ a ∈ L, ∀ b ∈ R, a.cv.name ≠ b.cv.name) :
    ((L ++ R).map (·.cv.name)).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨hL, hR, ?_⟩
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
  exact hLR x hx y hy

/-- **The three groups of the block, in install order.** This is `Fresh.nodup`'s shape for
`blockConstants`' answer: the formers, then the constructors, then the recursors. -/
theorem nodup_three {F C R : List CInfoH}
    (hF : (F.map (·.cv.name)).Nodup)
    (hC : (C.map (·.cv.name)).Nodup)
    (hR : (R.map (·.cv.name)).Nodup)
    (hFC : ∀ a ∈ F, ∀ b ∈ C, a.cv.name ≠ b.cv.name)
    (hFR : ∀ a ∈ F, ∀ b ∈ R, a.cv.name ≠ b.cv.name)
    (hCR : ∀ a ∈ C, ∀ b ∈ R, a.cv.name ≠ b.cv.name) :
    ((F ++ C ++ R).map (·.cv.name)).Nodup := by
  refine nodup_two (nodup_two hF hC hFC) hR ?_
  intro a ha b hb
  rcases List.mem_append.mp ha with h1 | h1
  · exact hFR a h1 b hb
  · exact hCR a h1 b hb

variable {σ : Type} [IndCtx σ]

/-- **One push, inverted**: a miss at `fe.push ci` is a miss at `fe` and a name different from `ci`'s. -/
theorem push_miss {st : Store} {fe : EnvV} {ci : CInfoH} {n : Handle}
    (h : ((fe.push ci).findV st n).isSome = false) :
    ci.cv.name ≠ n ∧ (fe.findV st n).isSome = false := by
  rw [ConLecheX86.Link.Ind.Facts.EnvAux.findV_push] at h
  by_cases hc : ci.cv.name = n
  · simp [hc] at h
  · simp [hc] at h
    exact ⟨hc, by simp [h]⟩

/-- **One member's constructors**. -/
theorem consSumCtors_miss (nP : Nat) (T : Handle) :
    ∀ (cs : List (CValH × Nat)) (fe : EnvV) (st : Store) (n : Handle),
      ((consSumCtors nP T cs fe).findV st n).isSome = false →
        (fe.findV st n).isSome = false ∧ ∀ c ∈ cs, c.1.name ≠ n
  | [], _, _, _, h => ⟨h, by simp⟩
  | c :: cs, fe, st, n, h => by
    have ih := consSumCtors_miss nP T cs (fe.push (.ctorInfo c.1 nP c.2 T)) st n h
    obtain ⟨hne, hbase⟩ := push_miss ih.1
    refine ⟨hbase, ?_⟩
    intro c' hc'
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hne
    · exact ih.2 c' hc'

/-- **The whole block's constructors**, group by group. -/
theorem consBlockCtors_miss (nP : Nat) :
    ∀ (gs : List (Handle × List (CValH × Nat))) (fe : EnvV) (st : Store) (n : Handle),
      ((consBlockCtors nP gs fe).findV st n).isSome = false →
        (fe.findV st n).isSome = false ∧ ∀ g ∈ gs, ∀ c ∈ g.2, c.1.name ≠ n
  | [], _, _, _, h => ⟨h, by simp⟩
  | g :: gs, fe, st, n, h => by
    have ih := consBlockCtors_miss nP gs (consSumCtors nP g.1 g.2 fe) st n h
    obtain ⟨hbase, hne⟩ := consSumCtors_miss nP g.1 g.2 fe st n ih.1
    refine ⟨hbase, ?_⟩
    intro g' hg'
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact hne
    · exact ih.2 g' hg'

/-- **The formers**. They are consed AS DECLARED, so the
names here are `ms.declared.name`; `hdn` is what ties them to the `cvT` names the guard is written at. -/
theorem consBlockInds_miss {p₁ : BlockShape} {isRec : Bool} :
    ∀ (cvs : List CValH) (i : Nat) (fe fe₁ : EnvV) (t t' : σ),
      consBlockInds p₁ isRec cvs i fe t = .ok (fe₁, t') →
      ∀ (st : Store) (n : Handle), (fe₁.findV st n).isSome = false →
        (fe.findV st n).isSome = false ∧ ∀ cv ∈ cvs, cv.name ≠ n
  | [], _, fe, fe₁, _, _, h, _, _, hm => by
    unfold consBlockInds at h
    rw [(pure_ok h).1] at hm
    exact ⟨hm, by simp⟩
  | cv :: cvs, i, fe, fe₁, _, t', h, st, n, hm => by
    unfold consBlockInds at h
    obtain ⟨caps, t₁, _, h⟩ := bind_ok h
    try dsimp only at h
    obtain ⟨_, t₂, _, h⟩ := bind_ok h
    try dsimp only at h
    have ih := consBlockInds_miss cvs (i + 1) (fe.push (.indInfo cv caps)) fe₁ t₂ t' h st n hm
    obtain ⟨hne, hbase⟩ := push_miss ih.1
    refine ⟨hbase, ?_⟩
    intro cv' hcv'
    rcases List.mem_cons.mp hcv' with rfl | hcv'
    · exact hne
    · exact ih.2 cv' hcv'

end ConLecheX86.Prove.F11.Blk.NodupCross
