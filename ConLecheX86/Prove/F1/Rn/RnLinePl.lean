import ConLecheX86.Prove.F1.Rn.RnLineC

open Kraken.X64

open ConLeche ConLeche.Frontend ConLecheX86.Model.Renum
open ConLecheX86.Prove.F1.PgView ConLecheX86.Prove.F1.PgLine

namespace ConLecheX86.Prove.F1.Rn.RnLine

/-- A word of LREC after one part is replaced. -/
theorem wn_seg {T : List (BitVec 32)} {W : List (BitVec 64)} {a n : Nat} (h : a + n ≤ W.length) (j : Nat) :
    ConLecheX86.Prove.F1.PgLine.wn (segOut T W a n) j =
      if a ≤ j ∧ j < a + n then (wordOf T (W.getD j 0#64)).toNat else ConLecheX86.Prove.F1.PgLine.wn W j := by
  show ((segOut T W a n).getD j 0#64).toNat = _
  rw [segOut_getD h]
  split <;> rfl

theorem wd_seg {T : List (BitVec 32)} {W : List (BitVec 64)} {a n : Nat} (h : a + n ≤ W.length) (j : Nat) :
    ConLecheX86.Prove.F1.PgLine.wd (segOut T W a n) j =
      if a ≤ j ∧ j < a + n then wordOf T (W.getD j 0#64) else ConLecheX86.Prove.F1.PgLine.wd W j := segOut_getD h j

/-- The kinds with one group of numbers in LREC: the kind's code, the group's first word and length, the table. -/
def groups : List (Nat × Nat × Nat × Nat) :=
  [(1, 2, 1, 1), (2, 2, 1, 1), (6, 2, 1, 1), (3, 2, 1, 2), (8, 2, 1, 2), (4, 2, 2, 2), (5, 2, 2, 2), (10, 2, 2, 3),
    (11, 4, 2, 3), (12, 4, 2, 3), (13, 3, 3, 3)]

/-- **One group replaced**: LREC stands for the renumbered payload, its word 1 is unchanged. -/
theorem last_facts {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {pl : LinePayload}
    {idx : Option (IdxKey × Nat)} {m : RenMap} {T : TabImg} (hrec : RecAt base L wi pl idx) (hT : TabsOK m T)
    {a n k : Nat} (hg : (plCode pl, a, n, k) ∈ groups) :
    PlAt base L (segImg T wi false a n k) (segImg T wi false a n k).lr (renPl m pl) ∧
      ConLecheX86.Prove.F1.PgLine.wn (segImg T wi false a n k).lr 1 = ConLecheX86.Prove.F1.PgLine.wn wi.lr 1 ∧
      a + n ≤ wi.lr.length ∧ 1 ≤ k ∧ k ≤ 3 ∧ n ≤ 3 := by
  have hl := hrec.len
  have hw := hrec.words
  have w1 := fun j => hT.names.word (wi.lr.getD j 0#64)
  have w2 := fun j => hT.levels.word (wi.lr.getD j 0#64)
  have w3 := fun j => hT.exprs.word (wi.lr.getD j 0#64)
  have hb : a + n ≤ wi.lr.length ∧ 1 ≤ k ∧ k ≤ 3 ∧ n ≤ 3 ∧ 2 ≤ a := by
    simp only [groups, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hg
    omega
  refine ⟨?_, ?_, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩
  · cases pl with
    | absent => simp [groups, plCode] at hg
    | header => simp [groups, plCode] at hg
    | name r =>
      cases r <;> simp only [groups, plCode, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hg <;>
        simp only [PlAt] at hw <;> obtain ⟨rfl, rfl, rfl⟩ : a = 2 ∧ n = 1 ∧ k = 1 := by omega
      · obtain ⟨h0, h2, h4, hs⟩ := hw
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact (wn_seg hb.1 0).trans h0
        · exact (wn_seg hb.1 2).trans ((w1 2).trans (by rw [← h2]))
        · exact (wn_seg hb.1 4).trans h4
        · have : ConLecheX86.Prove.F1.PgLine.wd (segImg T wi false 2 1 1).lr 3 = ConLecheX86.Prove.F1.PgLine.wd wi.lr 3 :=
            wd_seg hb.1 3
          rw [this]; exact hs
      · obtain ⟨h0, h2, h3⟩ := hw
        exact ⟨(wn_seg hb.1 0).trans h0, (wn_seg hb.1 2).trans ((w1 2).trans (by rw [← h2])), (wn_seg hb.1 3).trans h3⟩
    | level r =>
      cases r with
      | succ u =>
        obtain ⟨rfl, rfl, rfl⟩ : a = 2 ∧ n = 1 ∧ k = 2 := by
          simp only [groups, plCode, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hg; omega
        obtain ⟨h0, h2⟩ := hw
        exact ⟨(wn_seg hb.1 0).trans h0, (wn_seg hb.1 2).trans ((w2 2).trans (by rw [← h2]))⟩
      | max u v =>
        obtain ⟨rfl, rfl, rfl⟩ : a = 2 ∧ n = 2 ∧ k = 2 := by
          simp only [groups, plCode, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hg; omega
        obtain ⟨h0, h2, h3⟩ := hw
        exact ⟨(wn_seg hb.1 0).trans h0, (wn_seg hb.1 2).trans ((w2 2).trans (by rw [← h2])),
          (wn_seg hb.1 3).trans ((w2 3).trans (by rw [← h3]))⟩
      | imax u v =>
        obtain ⟨rfl, rfl, rfl⟩ : a = 2 ∧ n = 2 ∧ k = 2 := by
          simp only [groups, plCode, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hg; omega
        obtain ⟨h0, h2, h3⟩ := hw
        exact ⟨(wn_seg hb.1 0).trans h0, (wn_seg hb.1 2).trans ((w2 2).trans (by rw [← h2])),
          (wn_seg hb.1 3).trans ((w2 3).trans (by rw [← h3]))⟩
      | param u =>
        obtain ⟨rfl, rfl, rfl⟩ : a = 2 ∧ n = 1 ∧ k = 1 := by
          simp only [groups, plCode, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hg; omega
        obtain ⟨h0, h2⟩ := hw
        exact ⟨(wn_seg hb.1 0).trans h0, (wn_seg hb.1 2).trans ((w1 2).trans (by rw [← h2]))⟩
    | expr r =>
      cases r with
      | sort u =>
        obtain ⟨rfl, rfl, rfl⟩ : a = 2 ∧ n = 1 ∧ k = 2 := by
          simp only [groups, plCode, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hg; omega
        obtain ⟨h0, h2⟩ := hw
        exact ⟨(wn_seg hb.1 0).trans h0, (wn_seg hb.1 2).trans ((w2 2).trans (by rw [← h2]))⟩
      | app u v =>
        obtain ⟨rfl, rfl, rfl⟩ : a = 2 ∧ n = 2 ∧ k = 3 := by
          simp only [groups, plCode, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hg; omega
        obtain ⟨h0, h2, h3⟩ := hw
        exact ⟨(wn_seg hb.1 0).trans h0, (wn_seg hb.1 2).trans ((w3 2).trans (by rw [← h2])),
          (wn_seg hb.1 3).trans ((w3 3).trans (by rw [← h3]))⟩
      | lam u bi ty bd =>
        obtain ⟨rfl, rfl, rfl⟩ : a = 4 ∧ n = 2 ∧ k = 3 := by
          simp only [groups, plCode, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hg; omega
        obtain ⟨h0, h2, h3, h4, h5⟩ := hw
        exact ⟨(wn_seg hb.1 0).trans h0, (wn_seg hb.1 2).trans h2, (wn_seg hb.1 3).trans h3,
          (wn_seg hb.1 4).trans ((w3 4).trans (by rw [← h4])), (wn_seg hb.1 5).trans ((w3 5).trans (by rw [← h5]))⟩
      | forallE u bi ty bd =>
        obtain ⟨rfl, rfl, rfl⟩ : a = 4 ∧ n = 2 ∧ k = 3 := by
          simp only [groups, plCode, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hg; omega
        obtain ⟨h0, h2, h3, h4, h5⟩ := hw
        exact ⟨(wn_seg hb.1 0).trans h0, (wn_seg hb.1 2).trans h2, (wn_seg hb.1 3).trans h3,
          (wn_seg hb.1 4).trans ((w3 4).trans (by rw [← h4])), (wn_seg hb.1 5).trans ((w3 5).trans (by rw [← h5]))⟩
      | letE u ty v bd nd =>
        obtain ⟨rfl, rfl, rfl⟩ : a = 3 ∧ n = 3 ∧ k = 3 := by
          simp only [groups, plCode, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hg; omega
        obtain ⟨h0, h2, h3, h4, h5, h6⟩ := hw
        exact ⟨(wn_seg hb.1 0).trans h0, (wn_seg hb.1 2).trans h2, (wn_seg hb.1 3).trans ((w3 3).trans (by rw [← h3])),
          (wn_seg hb.1 4).trans ((w3 4).trans (by rw [← h4])), (wn_seg hb.1 5).trans ((w3 5).trans (by rw [← h5])),
          (wn_seg hb.1 6).trans h6⟩
      | _ => simp [groups, plCode] at hg
    | decl d => cases d <;> simp [groups, plCode] at hg
  · exact (wn_seg hb.1 1).trans (by rw [ite_eq_right (by omega)])

/-- **The kinds with a name first** (a constant, a projection, a declaration but the inductive block): what follows the
name. The name's word is replaced first (`wi1`); then a constant's list of levels, a projection's structure, or a
declaration's list of level parameters. `rest` is the last group: for a declaration the type and the value. -/
theorem nameWord {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {pl : LinePayload}
    {idx : Option (IdxKey × Nat)} {T : TabImg} (hrec : RecAt base L wi pl idx) (j : Nat) :
    ConLecheX86.Prove.F1.PgLine.wn (segImg T wi false 2 1 1).lr j =
      if j = 2 then (wordOf T.names (wi.lr.getD 2 0#64)).toNat else ConLecheX86.Prove.F1.PgLine.wn wi.lr j := by
  have hl := hrec.len
  refine (wn_seg (by omega) j).trans ?_
  by_cases hj : j = 2
  · subst hj; rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left rfl]; rfl
  · rw [ite_eq_right (by omega), ite_eq_right hj]

/-- A constant: the name's word, then the list of levels. -/
theorem const_facts {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {n : Nat} {us : List Nat}
    {idx : Option (IdxKey × Nat)} {m : RenMap} {T : TabImg} (hrec : RecAt base L wi (.expr (.const n us)) idx)
    (hT : TabsOK m T) :
    ∃ o, wi.lr.getD 3 0#64 = wi.c.LA.b + BitVec.ofNat 64 (8 * o) ∧ (wi.lr.getD 4 0#64).toNat = us.length ∧
      o + us.length ≤ wi.c.LA.W.length ∧
      PlAt base L (segImg T (segImg T wi false 2 1 1) true o us.length 2)
        (segImg T (segImg T wi false 2 1 1) true o us.length 2).lr (renPl m (.expr (.const n us))) := by
  have hl := hrec.len
  obtain ⟨h0, h2, h3⟩ := hrec.words
  have h3' := h3
  obtain ⟨hc, hv, o, ho, hon, hwin⟩ := h3'
  have hok := hrec.ok.1.1
  refine ⟨o, ho, hc, by omega, ?_, ?_, ?_⟩
  · exact (nameWord hrec 0).trans h0
  · exact (nameWord hrec 2).trans ((hT.names.word _).trans (by rw [← h2]))
  · have e3 : ConLecheX86.Prove.F1.PgLine.wd (segImg T wi false 2 1 1).lr 3 = ConLecheX86.Prove.F1.PgLine.wd wi.lr 3 :=
      (wd_seg (by omega) 3).trans (by rw [ite_eq_right (by omega)])
    have e4 : ConLecheX86.Prove.F1.PgLine.wn (segImg T wi false 2 1 1).lr 4 = ConLecheX86.Prove.F1.PgLine.wn wi.lr 4 := nameWord hrec 4
    show NatsAt _ (ConLecheX86.Prove.F1.PgLine.wd (segImg T wi false 2 1 1).lr 3)
      (ConLecheX86.Prove.F1.PgLine.wn (segImg T wi false 2 1 1).lr 4) _
    rw [e3, e4]
    exact natsAt_seg hT.levels h3 ho (by rw [hc]; exact hon) hok rfl rfl (by rw [hc]; rfl) hwin

/-- A projection: the name's word, then the structure's. -/
theorem proj_facts {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {n i s : Nat}
    {idx : Option (IdxKey × Nat)} {m : RenMap} {T : TabImg} (hrec : RecAt base L wi (.expr (.proj n i s)) idx)
    (hT : TabsOK m T) :
    PlAt base L (segImg T (segImg T wi false 2 1 1) false 4 1 3) (segImg T (segImg T wi false 2 1 1) false 4 1 3).lr
      (renPl m (.expr (.proj n i s))) := by
  have hl := hrec.len
  have hl1 : (segImg T wi false 2 1 1).lr.length = 12 := (segOut_length (by omega)).trans hl
  obtain ⟨h0, h2, h3, h4⟩ := hrec.words
  have w := fun j => wn_seg (T := tabOf T 3) (W := (segImg T wi false 2 1 1).lr) (a := 4) (n := 1) (by omega) j
  have g4 : (segImg T wi false 2 1 1).lr.getD 4 0#64 = wi.lr.getD 4 0#64 :=
    (wd_seg (by omega) 4).trans (by rw [ite_eq_right (by omega)])
  refine ⟨(w 0).trans ?_, (w 2).trans ?_, (w 3).trans ?_, (w 4).trans ?_⟩
  · rw [ite_eq_right (by omega)]; exact (nameWord hrec 0).trans h0
  · rw [ite_eq_right (by omega)]; exact (nameWord hrec 2).trans ((hT.names.word _).trans (by rw [← h2]))
  · rw [ite_eq_right (by omega)]; exact (nameWord hrec 3).trans h3
  · rw [ite_eq_left (by omega), g4]; exact (hT.exprs.word _).trans (by rw [← h4])

/-- LREC and the list buffer after a declaration's name, level parameters and `c` expression numbers are replaced. -/
def declImg (T : TabImg) (wi : LImg) (o n c : Nat) : LImg :=
  segImg T (segImg T (segImg T wi false 2 1 1) true o n 1) false 5 c 3

/-- **A declaration but the inductive block**: the name's word, the list of level parameters, then the type's word and,
for a definition, a theorem and an opaque constant, the value's. -/
theorem decl_facts {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {d : DeclRec}
    {idx : Option (IdxKey × Nat)} {m : RenMap} {T : TabImg} (hrec : RecAt base L wi (.decl d) idx)
    (hT : TabsOK m T) (hne : plCode (.decl d) ≠ 22) :
    ∃ o n, wi.lr.getD 3 0#64 = wi.c.LA.b + BitVec.ofNat 64 (8 * o) ∧ (wi.lr.getD 4 0#64).toNat = n ∧
      o + n ≤ wi.c.LA.W.length ∧
      ∀ c, c = (if plCode (.decl d) = 17 ∨ plCode (.decl d) = 21 then 1 else 2) →
        PlAt base L (declImg T wi o n c) (declImg T wi o n c).lr (renPl m (.decl d)) := by
  have hl := hrec.len
  have hl1 : (segImg T wi false 2 1 1).lr.length = 12 := (segOut_length (by omega)).trans hl
  have hok := hrec.ok.1.1
  have main : ∀ {cv : CVRec}, CVAt wi wi.lr cv → ∀ {c : Nat}, 1 ≤ c → c ≤ 2 →
      ∃ o, wi.lr.getD 3 0#64 = wi.c.LA.b + BitVec.ofNat 64 (8 * o) ∧ (wi.lr.getD 4 0#64).toNat = cv.levelParams.length ∧
        o + cv.levelParams.length ≤ wi.c.LA.W.length ∧
        CVAt (declImg T wi o cv.levelParams.length c) (declImg T wi o cv.levelParams.length c).lr
          (cvIds m.names.word m.exprs.word cv) ∧
        (∀ j, j ≠ 2 → (j < 5 ∨ 5 + c ≤ j) → (declImg T wi o cv.levelParams.length c).lr.getD j 0#64 = wi.lr.getD j 0#64) ∧
        (c = 2 → ConLecheX86.Prove.F1.PgLine.wn (declImg T wi o cv.levelParams.length c).lr 6 =
          m.exprs.word (ConLecheX86.Prove.F1.PgLine.wn wi.lr 6)) := by
    intro cv hcv c hc1 hc2
    obtain ⟨h2, h3, h5⟩ := hcv
    have h3' := h3
    obtain ⟨hcn, hv, o, ho, hon, hwin⟩ := h3'
    have g : ∀ j, (declImg T wi o cv.levelParams.length c).lr.getD j 0#64 =
        if 5 ≤ j ∧ j < 5 + c then wordOf T.exprs ((segImg T wi false 2 1 1).lr.getD j 0#64)
        else (segImg T wi false 2 1 1).lr.getD j 0#64 := fun j => wd_seg (by
          show 5 + c ≤ (segImg T wi false 2 1 1).lr.length; omega) j
    have g1 : ∀ j, j ≠ 2 → (segImg T wi false 2 1 1).lr.getD j 0#64 = wi.lr.getD j 0#64 := fun j hj =>
      (wd_seg (by omega) j).trans (by rw [ite_eq_right (by omega)])
    have keep : ∀ j, j ≠ 2 → (j < 5 ∨ 5 + c ≤ j) →
        (declImg T wi o cv.levelParams.length c).lr.getD j 0#64 = wi.lr.getD j 0#64 := fun j hj hj' => by
      rw [g j, ite_eq_right (by omega), g1 j hj]
    refine ⟨o, ho, hcn, by omega, ⟨?_, ?_, ?_⟩, keep, ?_⟩
    · show ((declImg T wi o cv.levelParams.length c).lr.getD 2 0#64).toNat = _
      rw [g 2, ite_eq_right (by omega)]
      exact (nameWord hrec 2).trans ((hT.names.word _).trans (by show _ = m.names.word cv.name; rw [← h2]))
    · show NatsAt _ ((declImg T wi o cv.levelParams.length c).lr.getD 3 0#64)
        ((declImg T wi o cv.levelParams.length c).lr.getD 4 0#64).toNat _
      rw [keep 3 (by omega) (by omega), keep 4 (by omega) (by omega)]
      exact natsAt_seg hT.names h3 ho (by show o + ConLecheX86.Prove.F1.PgLine.wn wi.lr 4 ≤ _; rw [hcn]; exact hon) hok rfl rfl
        (by show _ = segOut T.names wi.c.LA.W o (ConLecheX86.Prove.F1.PgLine.wn wi.lr 4); rw [hcn]; rfl) hwin
    · show ((declImg T wi o cv.levelParams.length c).lr.getD 5 0#64).toNat = _
      rw [g 5, ite_eq_left (by omega), g1 5 (by omega)]
      exact (hT.exprs.word _).trans (by show _ = m.exprs.word cv.type; rw [← h5])
    · intro e
      show ((declImg T wi o cv.levelParams.length c).lr.getD 6 0#64).toNat = _
      rw [g 6, ite_eq_left (by omega), g1 6 (by omega)]
      exact hT.exprs.word _
  have kn : ∀ {A B : List (BitVec 64)} {j : Nat}, A.getD j 0#64 = B.getD j 0#64 →
      ConLecheX86.Prove.F1.PgLine.wn A j = ConLecheX86.Prove.F1.PgLine.wn B j := fun h => congrArg BitVec.toNat h
  cases d with
  | ax cv u =>
    obtain ⟨h0, hcv, h6⟩ := hrec.words
    obtain ⟨o, a1, a2, a3, a4, a5, -⟩ := main hcv (c := 1) (by omega) (by omega)
    refine ⟨o, _, a1, a2, a3, fun c hc => ?_⟩
    obtain rfl : c = 1 := hc
    exact ⟨(kn (a5 0 (by omega) (by omega))).trans h0, a4, (kn (a5 6 (by omega) (by omega))).trans h6⟩
  | defn cv v h st =>
    obtain ⟨h0, hcv, h6, h7, h8, h10, h9⟩ := hrec.words
    obtain ⟨o, a1, a2, a3, a4, a5, a6⟩ := main hcv (c := 2) (by omega) (by omega)
    refine ⟨o, _, a1, a2, a3, fun c hc => ?_⟩
    obtain rfl : c = 2 := hc
    refine ⟨(kn (a5 0 (by omega) (by omega))).trans h0, a4, (a6 rfl).trans (by rw [h6]), (kn (a5 7 (by omega) (by omega))).trans h7,
      (kn (a5 8 (by omega) (by omega))).trans h8, (kn (a5 10 (by omega) (by omega))).trans h10, ?_⟩
    rw [show ConLecheX86.Prove.F1.PgLine.wd (declImg T wi o cv.levelParams.length 2).lr 9 = ConLecheX86.Prove.F1.PgLine.wd wi.lr 9
      from a5 9 (by omega) (by omega)]
    exact h9
  | thm cv v =>
    obtain ⟨h0, hcv, h6⟩ := hrec.words
    obtain ⟨o, a1, a2, a3, a4, a5, a6⟩ := main hcv (c := 2) (by omega) (by omega)
    refine ⟨o, _, a1, a2, a3, fun c hc => ?_⟩
    obtain rfl : c = 2 := hc
    exact ⟨(kn (a5 0 (by omega) (by omega))).trans h0, a4, (a6 rfl).trans (by rw [h6])⟩
  | opaq cv v u =>
    obtain ⟨h0, hcv, h6, h7⟩ := hrec.words
    obtain ⟨o, a1, a2, a3, a4, a5, a6⟩ := main hcv (c := 2) (by omega) (by omega)
    refine ⟨o, _, a1, a2, a3, fun c hc => ?_⟩
    obtain rfl : c = 2 := hc
    exact ⟨(kn (a5 0 (by omega) (by omega))).trans h0, a4, (a6 rfl).trans (by rw [h6]), (kn (a5 7 (by omega) (by omega))).trans h7⟩
  | quot cv kd =>
    obtain ⟨h0, hcv, h7, h6⟩ := hrec.words
    obtain ⟨o, a1, a2, a3, a4, a5, -⟩ := main hcv (c := 1) (by omega) (by omega)
    refine ⟨o, _, a1, a2, a3, fun c hc => ?_⟩
    obtain rfl : c = 1 := hc
    refine ⟨(kn (a5 0 (by omega) (by omega))).trans h0, a4, (kn (a5 7 (by omega) (by omega))).trans h7, ?_⟩
    rw [show ConLecheX86.Prove.F1.PgLine.wd (declImg T wi o cv.levelParams.length 1).lr 6 = ConLecheX86.Prove.F1.PgLine.wd wi.lr 6
      from a5 6 (by omega) (by omega)]
    exact h6
  | ind ts cs rs => exact absurd rfl hne

end ConLecheX86.Prove.F1.Rn.RnLine
