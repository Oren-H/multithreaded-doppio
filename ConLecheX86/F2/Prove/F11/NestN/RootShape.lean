import ConLecheX86.F2.Prove.F11.NestN.RootFlat

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.NestN

open ConLecheX86.Prove.F11.NestN (bind_run_ok_inv)

variable {σ : Type} [IndCtx σ]

/-- From any accumulator: the accumulator, then one group per member as long as its constructors. -/
theorem nestRoot_shape_gen (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx) (holes : List Handle) :
    ∀ (css : List (List (CValH × Nat))) (ns ns' : NestState) (outs0 outs : List (List (List NestFieldKind × Handle)))
      (s s' : σ),
      nestRootF2 mode fe ctx holes css ns outs0 s = .ok ((outs, ns'), s') →
      ∃ o, outs = outs0 ++ o ∧ o.map List.length = css.map List.length
  | [], ns, ns', outs0, outs, s, s', h => by
    simp only [nestRootF2] at h
    cases h
    exact ⟨[], by simp, by simp⟩
  | cs :: ctorss, ns, ns', outs0, outs, s, s', h => by
    rw [nestRootF2] at h
    obtain ⟨⟨o1, ns2⟩, s1, h1, h2⟩ := bind_run_ok_inv h
    have hl := nestCtors_length mode fe ctx true 0 [] (ctx.hiAt 0) ctx.lvls ctx.params ctx.names holes cs ns ns2 o1
      s s1 h1
    obtain ⟨o, ho, hm⟩ := nestRoot_shape_gen mode fe ctx holes ctorss ns2 ns' (outs0 ++ [o1]) outs s1 s' h2
    refine ⟨o1 :: o, by simp [ho], by simp [hm, hl]⟩

/-- **The shape of the root frame's outputs**: one group per member (`outs.length = css.length`), group `i` as long
as member `i`'s constructors. -/
theorem nestRoot_shape (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx) (holes : List Handle)
    (css : List (List (CValH × Nat))) (ns ns' : NestState) (outs : List (List (List NestFieldKind × Handle)))
    (s s' : σ) (h : nestRootF2 mode fe ctx holes css ns [] s = .ok ((outs, ns'), s')) :
    outs.map List.length = css.map List.length ∧ outs.length = css.length := by
  obtain ⟨o, ho, hm⟩ := nestRoot_shape_gen mode fe ctx holes css ns ns' [] outs s s' h
  simp only [List.nil_append] at ho
  subst ho
  exact ⟨hm, by simpa using congrArg List.length hm⟩

end ConLecheX86.F2.Prove.F11.NestN
