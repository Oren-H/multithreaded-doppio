import ConLecheX86.Prove.F11.NestN.RootFlat
import ConLecheX86.F2.Model2.Copy2

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.NestN

open ConLecheX86.Prove.F11.NestN (map_ite' map_dite' map_fail' ite_bind' dite_bind' fail_bind' bind_run_of_ok
  bind_run_ok_inv map_run_ok_inv map_run_of_ok)

variable {σ : Type} [IndCtx σ]

/-! ## `nestCtorsF2`: the accumulator is a prefix -/

theorem nestCtors_acc (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx) (root : Bool)
    (fuel : Nat) (prog : List NestHole) (hi : Nat) (us : Handle) (ds : List Handle)
    (names : List Handle) (holes : List Handle) (cs : List (CValH × Nat)) (ns : NestState)
    (outs : List (List NestFieldKind × Handle)) :
    (nestCtorsF2 mode fe ctx root fuel prog hi us ds names holes cs ns outs : AM σ _) =
      (fun r => (outs ++ r.1, r.2)) <$>
        nestCtorsF2 mode fe ctx root fuel prog hi us ds names holes cs ns [] := by
  induction cs generalizing ns outs with
  | nil => rw [nestCtorsF2, nestCtorsF2]; simp
  | cons c cs ih =>
    obtain ⟨cv, nF⟩ := c
    have ih2 : ∀ ns a x,
        (nestCtorsF2 mode fe ctx root fuel prog hi us ds names holes cs ns (a ++ [x]) : AM σ _) =
          (fun r => ((a ++ [x]) ++ r.1, r.2)) <$>
            nestCtorsF2 mode fe ctx root fuel prog hi us ds names holes cs ns [] :=
      fun ns a x => ih ns _
    rw [nestCtorsF2, nestCtorsF2]
    simp only [ih2, map_ite', map_bind, map_fail']
    split
    · rfl
    · congr 1; funext cty; congr 1; funext o
      cases o with
      | none => rfl
      | some crest =>
        simp only [map_ite', map_dite', map_bind, map_fail', Functor.map_map, List.nil_append,
          List.append_assoc]

theorem nestCtors_acc_ok_inv (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx)
    (root : Bool) (fuel : Nat) (prog : List NestHole) (hi : Nat) (us : Handle)
    (ds : List Handle) (names : List Handle) (holes : List Handle) (cs : List (CValH × Nat))
    (ns : NestState) (outs : List (List NestFieldKind × Handle)) (s : σ)
    (r : List (List NestFieldKind × Handle) × NestState) (s' : σ)
    (h : nestCtorsF2 mode fe ctx root fuel prog hi us ds names holes cs ns outs s = .ok (r, s')) :
    ∃ o, nestCtorsF2 mode fe ctx root fuel prog hi us ds names holes cs ns [] s =
      .ok ((o, r.2), s') ∧ r.1 = outs ++ o := by
  rw [nestCtors_acc] at h
  obtain ⟨⟨o, ns'⟩, h1, rfl⟩ := map_run_ok_inv h
  exact ⟨o, h1, rfl⟩

/-! ## `nestCtorsF2` over a concatenation -/

theorem nestCtors_append_eq (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx)
    (root : Bool) (fuel : Nat) (prog : List NestHole) (hi : Nat) (us : Handle)
    (ds : List Handle) (names : List Handle) (holes : List Handle)
    (cs1 cs2 : List (CValH × Nat)) (ns : NestState)
    (outs : List (List NestFieldKind × Handle)) :
    (nestCtorsF2 mode fe ctx root fuel prog hi us ds names holes (cs1 ++ cs2) ns outs : AM σ _) =
      nestCtorsF2 mode fe ctx root fuel prog hi us ds names holes cs1 ns outs >>= fun r =>
        nestCtorsF2 mode fe ctx root fuel prog hi us ds names holes cs2 r.2 r.1 := by
  induction cs1 generalizing ns outs with
  | nil =>
    rw [List.nil_append]
    conv => rhs; rw [nestCtorsF2]
    simp
  | cons c cs1 ih =>
    obtain ⟨cv, nF⟩ := c
    rw [List.cons_append, nestCtorsF2, nestCtorsF2]
    simp only [ih, ite_bind', bind_assoc, fail_bind']
    split
    · rfl
    · congr 1; funext cty; congr 1; funext o
      cases o with
      | none => rfl
      | some crest =>
        simp only [ite_bind', dite_bind', bind_assoc, fail_bind']

/-- A successful run over a concatenation, decomposed. -/
theorem nestCtors_append_inv (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx)
    (root : Bool) (fuel : Nat) (prog : List NestHole) (hi : Nat) (us : Handle)
    (ds : List Handle) (names : List Handle) (holes : List Handle)
    (cs1 cs2 : List (CValH × Nat)) (ns ns' : NestState)
    (outs o : List (List NestFieldKind × Handle)) (s s' : σ)
    (h : nestCtorsF2 mode fe ctx root fuel prog hi us ds names holes (cs1 ++ cs2) ns outs s =
      .ok ((o, ns'), s')) :
    ∃ o1 ns1 s1,
      nestCtorsF2 mode fe ctx root fuel prog hi us ds names holes cs1 ns outs s =
        .ok ((o1, ns1), s1) ∧
      nestCtorsF2 mode fe ctx root fuel prog hi us ds names holes cs2 ns1 o1 s1 =
        .ok ((o, ns'), s') := by
  rw [nestCtors_append_eq] at h
  obtain ⟨⟨o1, ns1⟩, s1, h1, h2⟩ := bind_run_ok_inv h
  exact ⟨o1, ns1, s1, h1, h2⟩

/-! ## `nestCtorsF2` returns one output per constructor -/

theorem nestCtors_length_map (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx)
    (root : Bool) (fuel : Nat) (prog : List NestHole) (hi : Nat) (us : Handle)
    (ds : List Handle) (names : List Handle) (holes : List Handle) (cs : List (CValH × Nat))
    (ns : NestState) (outs : List (List NestFieldKind × Handle)) :
    (fun r => r.1.length) <$>
        (nestCtorsF2 mode fe ctx root fuel prog hi us ds names holes cs ns outs : AM σ _) =
      (fun _ => outs.length + cs.length) <$>
        nestCtorsF2 mode fe ctx root fuel prog hi us ds names holes cs ns outs := by
  induction cs generalizing ns outs with
  | nil => rw [nestCtorsF2]; simp
  | cons c cs ih =>
    obtain ⟨cv, nF⟩ := c
    rw [nestCtorsF2]
    simp only [map_ite', map_bind, map_fail']
    split
    · rfl
    · congr 1; funext cty; congr 1; funext o
      cases o with
      | none => rfl
      | some crest =>
        simp only [ih, map_ite', map_dite', map_bind, map_fail', List.length_append,
          List.length_cons, List.length_nil, Nat.add_assoc, Nat.add_comm 1]

theorem nestCtors_length (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx)
    (root : Bool) (fuel : Nat) (prog : List NestHole) (hi : Nat) (us : Handle)
    (ds : List Handle) (names : List Handle) (holes : List Handle) (cs : List (CValH × Nat))
    (ns ns' : NestState) (o : List (List NestFieldKind × Handle)) (s s' : σ)
    (h : nestCtorsF2 mode fe ctx root fuel prog hi us ds names holes cs ns [] s =
      .ok ((o, ns'), s')) :
    o.length = cs.length := by
  have h1 := map_run_of_ok (g := fun r => r.1.length) h
  have h2 := map_run_of_ok (g := fun _ => ([] : List (List NestFieldKind × Handle)).length +
    cs.length) h
  rw [nestCtors_length_map] at h1
  rw [h1] at h2
  simpa using h2

/-! ## The root frame from one flat run -/

/-- The generalized form: `nestRootF2` from any accumulator `outs0`. -/
theorem nestRoot_of_flat_gen (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx)
    (holes : List Handle) (css : List (List (CValH × Nat))) :
    ∀ (ns ns' : NestState) (o : List (List NestFieldKind × Handle))
      (outs0 : List (List (List NestFieldKind × Handle))) (s s' : σ),
      nestCtorsF2 mode fe ctx true 0 [] (ctx.hiAt 0) ctx.lvls ctx.params ctx.names holes
          css.flatten ns [] s = .ok ((o, ns'), s') →
      ∃ outs, nestRootF2 mode fe ctx holes css ns outs0 s = .ok ((outs0 ++ outs, ns'), s') ∧
        outs.flatten = o ∧ outs.map List.length = css.map List.length := by
  induction css with
  | nil =>
    intro ns ns' o outs0 s s' h
    rw [List.flatten_nil, nestCtorsF2] at h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    refine ⟨[], ?_, rfl, rfl⟩
    rw [nestRootF2]
    simp [pure, StateT.pure, Except.pure]
  | cons cs css ih =>
    intro ns ns' o outs0 s s' h
    rw [List.flatten_cons] at h
    obtain ⟨o1, ns1, s1, h1, h2⟩ := nestCtors_append_inv mode fe ctx true 0 [] (ctx.hiAt 0)
      ctx.lvls ctx.params ctx.names holes cs css.flatten ns ns' [] o s s' h
    obtain ⟨o2, h3, ho⟩ := nestCtors_acc_ok_inv mode fe ctx true 0 [] (ctx.hiAt 0)
      ctx.lvls ctx.params ctx.names holes css.flatten ns1 o1 s1 (o, ns') s' h2
    obtain ⟨outs, hr, hf, hl⟩ := ih ns1 ns' o2 (outs0 ++ [o1]) s1 s' h3
    refine ⟨o1 :: outs, ?_, ?_, ?_⟩
    · rw [nestRootF2, bind_run_of_ok h1]
      simpa using hr
    · simp only [List.flatten_cons, hf]; exact ho.symm
    · simp only [List.map_cons, hl,
        nestCtors_length mode fe ctx true 0 [] (ctx.hiAt 0) ctx.lvls ctx.params ctx.names holes
          cs ns ns1 o1 s s1 h1]

/-- **The root frame from one flat run**: a successful `nestCtorsF2` over the concatenation of
every member's constructors, with an empty accumulator (what the machine code runs), gives a
successful `nestRootF2` (what the model runs) to the same walk state and the same state, with one
output per member, the members' outputs flattening to the flat output, each of the member's
length. -/
theorem nestRoot_of_flat (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx)
    (holes : List Handle) (css : List (List (CValH × Nat))) (ns ns' : NestState)
    (o : List (List NestFieldKind × Handle)) (s s' : σ)
    (h : nestCtorsF2 mode fe ctx true 0 [] (ctx.hiAt 0) ctx.lvls ctx.params ctx.names holes
      css.flatten ns [] s = .ok ((o, ns'), s')) :
    ∃ outs, nestRootF2 mode fe ctx holes css ns [] s = .ok ((outs, ns'), s') ∧
      outs.flatten = o ∧ outs.length = css.length ∧
      outs.map List.length = css.map List.length ∧
      ∀ i (h1 : i < outs.length) (h2 : i < css.length), outs[i].length = css[i].length := by
  obtain ⟨outs, hr, hf, hl⟩ := nestRoot_of_flat_gen mode fe ctx holes css ns ns' o [] s s' h
  have hlen : outs.length = css.length := by
    have := congrArg List.length hl
    simpa using this
  refine ⟨outs, by simpa using hr, hf, hlen, hl, ?_⟩
  intro i h1 h2
  have := congrArg (fun l => l[i]?) hl
  simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.map_some, Option.some.injEq] at this
  exact this

end ConLecheX86.F2.Prove.F11.NestN
