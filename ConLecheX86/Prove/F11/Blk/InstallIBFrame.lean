import ConLecheX86.Prove.F11.Blk.InstallIBCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Blk.IIns

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Blk

/-- **The words of the splice, one index at a time**: below the window the old words, in it `nw`, above it the
old words again. Everything in this section follows from it. -/
theorem splice_getElem? (dws nw : List (BitVec 64)) (i : Nat) (hn : nw.length = 8)
    (hlen : 9 + 8 * i ≤ dws.length) (k : Nat) :
    (dws.take (1 + 8 * i) ++ nw ++ dws.drop (9 + 8 * i))[k]? =
      if k < 1 + 8 * i then dws[k]? else if k < 9 + 8 * i then nw[k - (1 + 8 * i)]? else dws[k]? := by
  have hA : (dws.take (1 + 8 * i)).length = 1 + 8 * i := by
    rw [List.length_take]; omega
  have hAn : (dws.take (1 + 8 * i) ++ nw).length = 9 + 8 * i := by
    rw [List.length_append, hA, hn]; omega
  by_cases hk : k < 9 + 8 * i
  · rw [List.getElem?_append_left (by omega : k < (dws.take (1 + 8 * i) ++ nw).length)]
    by_cases hk1 : k < 1 + 8 * i
    · rw [List.getElem?_append_left (by omega : k < (dws.take (1 + 8 * i)).length),
        List.getElem?_take_of_lt hk1, ite_eq_left hk1]
    · rw [List.getElem?_append_right (by omega : (dws.take (1 + 8 * i)).length ≤ k), hA,
        ite_eq_right hk1, ite_eq_left hk]
  · rw [List.getElem?_append_right (by omega : (dws.take (1 + 8 * i) ++ nw).length ≤ k), hAn,
      List.getElem?_drop, ite_eq_right (by omega : ¬ k < 1 + 8 * i), ite_eq_right hk]
    congr 1
    omega

/-- **The splice keeps the length of the DL words** (`MidOK`'s first conjunct survives). -/
theorem splice_length (dws nw : List (BitVec 64)) (i : Nat) (hn : nw.length = 8)
    (hlen : 9 + 8 * i ≤ dws.length) :
    (dws.take (1 + 8 * i) ++ nw ++ dws.drop (9 + 8 * i)).length = dws.length := by
  rw [List.length_append, List.length_append, List.length_take, List.length_drop, hn]
  omega

theorem dlDesc_congr_outside {dws dws' : List (BitVec 64)} (i j : Nat) (hj : j ≠ i)
    (h : ∀ k, (k < 1 + 8 * i ∨ 9 + 8 * i ≤ k) → dws'[k]? = dws[k]?) :
    dlDesc dws' j = dlDesc dws j := by
  apply List.ext_getElem?
  intro k
  simp only [dlDesc, List.getElem?_take, List.getElem?_drop]
  by_cases hk : k < 8
  · rw [ite_eq_left hk, ite_eq_left hk]
    rcases Nat.lt_or_ge j i with hji | hji
    · exact h _ (Or.inl (by omega))
    · exact h _ (Or.inr (by omega))
  · rw [ite_eq_right hk, ite_eq_right hk]

theorem dlDesc_splice_ne (dws nw : List (BitVec 64)) (i j : Nat) (hn : nw.length = 8)
    (hlen : 9 + 8 * i ≤ dws.length) (hj : j ≠ i) :
    dlDesc (dws.take (1 + 8 * i) ++ nw ++ dws.drop (9 + 8 * i)) j = dlDesc dws j := by
  refine dlDesc_congr_outside i j hj (fun k hk => ?_)
  rw [splice_getElem? dws nw i hn hlen]
  rcases hk with hk | hk
  · rw [ite_eq_left hk]
  · rw [ite_eq_right (by omega : ¬ k < 1 + 8 * i), ite_eq_right (by omega : ¬ k < 9 + 8 * i)]

/-- **The descriptor the iteration writes is the words it wrote**: `dlDesc dws' i = nw`. -/
theorem dlDesc_splice_self (dws nw : List (BitVec 64)) (i : Nat) (hn : nw.length = 8)
    (hlen : 9 + 8 * i ≤ dws.length) :
    dlDesc (dws.take (1 + 8 * i) ++ nw ++ dws.drop (9 + 8 * i)) i = nw := by
  apply List.ext_getElem?
  intro k
  simp only [dlDesc, List.getElem?_take, List.getElem?_drop]
  by_cases hk : k < 8
  · rw [ite_eq_left hk, splice_getElem? dws nw i hn hlen,
      ite_eq_right (by omega : ¬ 1 + 8 * i + k < 1 + 8 * i), ite_eq_left (by omega : 1 + 8 * i + k < 9 + 8 * i)]
    congr 1
    omega
  · rw [ite_eq_right hk]
    exact (List.getElem?_eq_none (by omega)).symm

theorem runIn_wr_mono {b : Blk} {R : RO} {W W' : WR} (hW : ∀ e ∈ W, e ∈ W') {A : BitVec 64}
    {ws : List (BitVec 64)} (h : RunIn b R W A ws) : RunIn b R W' A ws := by
  rcases h with h | h | ⟨e, he, o, h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨e, hW e he, o, h1, h2, h3⟩)

theorem listIn_wr_mono {b : Blk} {R : RO} {W W' : WR} (hW : ∀ e ∈ W, e ∈ W') {L : BitVec 64}
    {hs : List Handle} (h : ListIn b R W L hs) : ListIn b R W' L hs := by
  rcases h with h | h | ⟨e, he, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨e, hW e he, h1, h2⟩)

theorem tableIn_wr_mono {b : Blk} {R : RO} {W W' : WR} (hW : ∀ e ∈ W, e ∈ W') {T : BitVec 64} {c : CInfoH}
    {t : ProjTableH} (h : TableIn b R W T c t) : TableIn b R W' T c t := by
  obtain ⟨tw, hr, h2⟩ := h
  exact ⟨tw, runIn_wr_mono hW hr, h2⟩

theorem rulesIn_wr_mono {b : Blk} {R : RO} {W W' : WR} (hW : ∀ e ∈ W, e ∈ W') {A : BitVec 64}
    {rules : List RecRuleH} (h : RulesIn b R W A rules) : RulesIn b R W' A rules := by
  obtain ⟨rw, hr, h2⟩ := h
  exact ⟨rw, runIn_wr_mono hW hr, h2⟩

theorem fireIn_wr_mono {b : Blk} {R : RO} {W W' : WR} (hW : ∀ e ∈ W, e ∈ W') {F : BitVec 64}
    {f : RecRuleFireH} (h : FireIn b R W F f) : FireIn b R W' F f := by
  cases f with
  | plain => exact False.elim h
  | levels lvls => obtain ⟨fw, hr, h2⟩ := h; exact ⟨fw, runIn_wr_mono hW hr, h2⟩
  | nested lvls pins => obtain ⟨fw, hr, h2⟩ := h; exact ⟨fw, runIn_wr_mono hW hr, h2⟩

theorem descAtG_wr_mono {b : Blk} {R : RO} {W W' : WR} (hW : ∀ e ∈ W, e ∈ W') {dw : List (BitVec 64)}
    {c : CInfoH} (h : DescAtG b R W dw c) : DescAtG b R W' dw c := by
  cases c with
  | indInfo cv caps =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    exact ⟨h0, h1, h2, h3, listIn_wr_mono hW h4, h5, h6, h7, listIn_wr_mono hW h8,
      listIn_wr_mono hW h9⟩
  | ctorInfo cv nP nF T =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    exact ⟨h0, h1, h2, h3, listIn_wr_mono hW h4, h5, h6, h7, h8⟩
  | recInfo cv mI rP isK rules =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    refine ⟨h0, h1, h2, h3, listIn_wr_mono hW h4, h5, h6, h7, h8,
      fun hr => rulesIn_wr_mono hW (h9 hr), ?_⟩
    rcases h10 with ⟨ha, hb⟩ | ⟨f, hf0, hf1, hf2⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨f, hf0, fireIn_wr_mono hW hf1, hf2⟩
  | axiomInfo cv => exact False.elim h
  | defnInfo cv v hint => exact False.elim h
  | thmInfo cv => exact False.elim h

theorem descAtE_wr_mono {b : Blk} {R : RO} {W W' : WR} (hW : ∀ e ∈ W, e ∈ W') {dw : List (BitVec 64)}
    {tb : Option ProjTableH} {c : CInfoH} (h : DescAtE b R W dw tb c) : DescAtE b R W' dw tb c := by
  refine ⟨descAtG_wr_mono hW h.1, ?_⟩
  have h2 := h.2
  cases tb with
  | none => cases c <;> exact h2
  | some t =>
    cases c with
    | indInfo cv caps => exact ⟨h2.1, tableIn_wr_mono hW h2.2⟩
    | axiomInfo cv => exact h2
    | defnInfo cv v hint => exact h2
    | thmInfo cv => exact h2
    | ctorInfo cv nP nF T => exact h2
    | recInfo cv mI rP isK rules => exact h2

namespace NoWrExtend

end NoWrExtend

/-- The table list `dlTbs es n` of a cut does not depend on `n` below `n`: entry `j` is `es[j]` or `none`
whatever the count is. -/
theorem dlTbs_getElem_congr (es : List (Option ProjTableH)) (n n' j : Nat) (hj : j < n) (hj' : j < n') :
    (dlTbs es n)[j]'(by simpa using hj) = (dlTbs es n')[j]'(by simpa using hj') := by
  by_cases hl : j < es.length
  · rw [dlTbs_getElem es n j hj hl, dlTbs_getElem es n' j hj' hl]
  · rw [dlTbs_getElem_none es n j hj (by omega), dlTbs_getElem_none es n' j hj' (by omega)]

theorem desc_step {b : Blk} {R : RO} {W W' : WR} (hW : ∀ e ∈ W, e ∈ W')
    {dws nw : List (BitVec 64)} {es : List (Option ProjTableH)} {cs : List CInfoH} {c : CInfoH}
    (hn8 : nw.length = 8) (hlen : 9 + 8 * cs.length ≤ dws.length)
    (hold : ∀ j (hj : j < cs.length) (hj' : j < (dlTbs es cs.length).length),
      DescAtE b R W (dlDesc dws j) ((dlTbs es cs.length)[j]'hj') (cs[j]'hj))
    (hnew : DescAtE b R W' nw ((dlTbs es (cs.length + 1))[cs.length]'(by simp)) c) :
    ∀ j (hj : j < (cs ++ [c]).length) (hj' : j < (dlTbs es (cs ++ [c]).length).length),
      DescAtE b R W' (dlDesc (dws.take (1 + 8 * cs.length) ++ nw ++ dws.drop (9 + 8 * cs.length)) j)
        ((dlTbs es (cs ++ [c]).length)[j]'hj') ((cs ++ [c])[j]'hj) := by
  intro j hj hj'
  have hjl : j < cs.length + 1 := by simpa using hj
  by_cases hjc : j < cs.length
  · rw [dlDesc_splice_ne dws nw cs.length j hn8 hlen (by omega),
      List.getElem_append_left hjc,
      show ((dlTbs es (cs ++ [c]).length)[j]'hj') = ((dlTbs es cs.length)[j]'(by simpa using hjc)) from
        dlTbs_getElem_congr es _ _ j (by simpa using hj') hjc]
    exact descAtE_wr_mono hW (hold j hjc (by simpa using hjc))
  · have hje : j = cs.length := by omega
    subst hje
    rw [dlDesc_splice_self dws nw cs.length hn8 hlen,
      show ((cs ++ [c])[cs.length]'hj) = c from by
        rw [List.getElem_append_right (Nat.le_refl _)]; simp,
      show ((dlTbs es (cs ++ [c]).length)[cs.length]'hj')
          = ((dlTbs es (cs.length + 1))[cs.length]'(by simp)) from
        dlTbs_getElem_congr es _ _ cs.length (by simp) (Nat.lt_succ_self _)]
    exact hnew

theorem fireE_wr_mono {b : Blk} {R : RO} {W W' : WR} (hW : ∀ e ∈ W, e ∈ W') {dw : List (BitVec 64)}
    {fv : RecRuleFireH} {c : CInfoH} (h : FireE b R W dw fv c) : FireE b R W' dw fv c := by
  cases c with
  | recInfo cv mI rP isK rules =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, h2⟩
    rcases h1 with h1 | ⟨h6, hf⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h6, fireIn_wr_mono hW hf⟩
  | _ => trivial

theorem fire_step {b : Blk} {R : RO} {W W' : WR} (hW : ∀ e ∈ W, e ∈ W')
    {dws nw : List (BitVec 64)} {cs : List CInfoH} {c : CInfoH} {fvs : List RecRuleFireH} {fv : RecRuleFireH}
    (hn8 : nw.length = 8) (hlen : 9 + 8 * cs.length ≤ dws.length) (hfl : fvs.length = cs.length)
    (hold : ∀ j (hj : j < cs.length) (hj' : j < fvs.length),
      FireE b R W (dlDesc dws j) (fvs[j]'hj') (cs[j]'hj))
    (hnew : FireE b R W' nw fv c) :
    ∀ j (hj : j < (cs ++ [c]).length) (hj' : j < (fvs ++ [fv]).length),
      FireE b R W' (dlDesc (dws.take (1 + 8 * cs.length) ++ nw ++ dws.drop (9 + 8 * cs.length)) j)
        ((fvs ++ [fv])[j]'hj') ((cs ++ [c])[j]'hj) := by
  intro j hj hj'
  have hjl : j < cs.length + 1 := by simpa using hj
  by_cases hjc : j < cs.length
  · rw [dlDesc_splice_ne dws nw cs.length j hn8 hlen (by omega),
      List.getElem_append_left hjc, List.getElem_append_left (by omega : j < fvs.length)]
    exact fireE_wr_mono hW (hold j hjc (by omega))
  · have hje : j = cs.length := by omega
    subst hje
    rw [dlDesc_splice_self dws nw cs.length hn8 hlen,
      show ((cs ++ [c])[cs.length]'hj) = c from by
        rw [List.getElem_append_right (Nat.le_refl _)]; simp,
      show ((fvs ++ [fv])[cs.length]'hj') = fv from by
        rw [List.getElem_append_right (by omega)]; simp [hfl]]
    exact hnew

/-- An address and two offsets. -/
theorem wr_ofs_add (o : BitVec 64) (c d : Nat) :
    o + BitVec.ofNat 64 c + BitVec.ofNat 64 d = o + BitVec.ofNat 64 (c + d) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **The cells of an append are the two runs.** -/
theorem words64_append (a : BitVec 64) : ∀ (xs ys : List (BitVec 64)),
    (a ↦₆₄* (xs ++ ys)) = (a ↦₆₄* xs) ∗ ((a + BitVec.ofNat 64 (8 * xs.length)) ↦₆₄* ys)
  | [], _ => by
    simp only [List.nil_append, pointsToWords64_nil, emp_sepConj, List.length_nil, Nat.mul_zero]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  | x :: xs, ys => by
    rw [List.cons_append, pointsToWords64_cons, pointsToWords64_cons,
      words64_append (a + 8#64) xs ys, sepConj_assoc]
    have e : a + 8#64 + BitVec.ofNat 64 (8 * xs.length)
        = a + BitVec.ofNat 64 (8 * (x :: xs).length) := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, wr_ofs_add,
        show 8 + 8 * xs.length = 8 * (x :: xs).length from by simp only [List.length_cons]; omega]
    rw [e]

theorem wrLay_cells : ∀ (W : WR) (base : BitVec 64) (ws : List (BitVec 64)),
    WRLay base W ws → (base ↦₆₄* ws) = WRCells W
  | [], base, ws, h => by
    obtain rfl : ws = [] := h
    simp [WRCells]
  | (a, es) :: rest, base, ws, h => by
    obtain ⟨rfl, tl, rfl, hrest⟩ := h
    rw [words64_append, WRCells, wrLay_cells rest _ tl hrest]

end ConLecheX86.Prove.F11.Blk.IIns
