import ConLecheX86.Prove.F1.ObjC

open Kraken.X64

namespace ConLecheX86.Prove.F1.Obj

open ConLecheX86.Prove.F1 ConLeche ConLeche.Frontend

/-- An area kept whole below its old top (`Keep` with no exception). -/
abbrev Area.Grows (A A' : Area) : Prop := A.Keep A' (fun _ => False)

/-- The three areas kept whole below their old tops. -/
def Cells.Grows (c c' : Cells) : Prop := c.LA.Grows c'.LA ∧ c.IA.Grows c'.IA ∧ c.RA.Grows c'.RA

/-- A callee's `Keep` from cells with a higher top, read from a lower top below which no word is an exception. -/
theorem Area.Keep.grows_of {A A' B : Area} {X : Nat → Prop} (h : A.Keep A' X) (hb : B.b = A.b) (hw : B.W = A.W)
    (hn : B.n ≤ A.n) (hx : ∀ j, j < B.n → ¬ X j) : B.Grows A' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.trans hb.symm, by rw [h2, hw], by omega, fun j hj _ => ?_⟩
  rw [h4 j (by omega) (hx j hj), hw]

/-! ## Words, lists and blocks under growth -/

/-- A word below the old top, read with any default, is kept. -/
theorem getD_grows {A A' : Area} (hn : A.n ≤ A.W.length) (hg : A.Grows A') {j : Nat} (hj : j < A.n)
    (d : BitVec 64) : A'.W.getD j d = A.W.getD j d := by
  have h := hg.2.2.2 j hj (fun h => h)
  have h1 : j < A'.W.length := by rw [hg.2.1]; omega
  have h2 : j < A.W.length := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some] at h ⊢
  exact h

/-- A list below the old top stays below the new one. -/
theorem listIn_grows {A A' : Area} {w : Nat} {ptr cnt : BitVec 64} {o : Nat} (hg : A.Grows A')
    (h : ListIn A.b A.n w ptr cnt o) : ListIn A'.b A'.n w ptr cnt o := by
  obtain ⟨h1, h2⟩ := h
  have := hg.2.2.1
  exact ⟨by rw [hg.1]; exact h1, by omega⟩

/-- A LISTBUF list that lies below LISTBUF's old top is kept. -/
theorem listAt_grows {f : Rsv} {LA LA' : Area} {ptr cnt : BitVec 64} {xs : List Nat} (hok : LA.OK)
    (hg : LA.Grows LA') (hl : ListAt f LA.b LA.W ptr cnt xs) (hin : ∃ lo, ListIn LA.b LA.n 1 ptr cnt lo) :
    ListAt f LA'.b LA'.W ptr cnt xs := by
  obtain ⟨hc, off, hp, hlen, hj⟩ := hl
  obtain ⟨lo, hp', hlo⟩ := hin
  obtain ⟨hn, h64⟩ := hok
  have hoff : off = lo := by
    rw [hp] at hp'
    have e := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp hp')
    simp only [BitVec.toNat_ofNat] at e
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
    omega
  subst hoff
  refine ⟨hc, off, by rw [hg.1]; exact hp, by rw [hg.2.1]; exact hlen, fun j hjx => ?_⟩
  rw [hj j hjx]
  simp only [wn]
  rw [getD_grows hn hg (by omega)]

/-- A NAT-list field below LISTBUF's top, its two words below INDBUF's old top: kept. -/
theorem natListBelow_grows {LA LA' IA IA' : Area} {o f : Nat} (hgL : LA.Grows LA') (hIn : IA.n ≤ IA.W.length)
    (hgI : IA.Grows IA') (hf : o + f + 1 < IA.n) (h : NatListBelow LA IA.W o f) : NatListBelow LA' IA'.W o f := by
  obtain ⟨lo, h⟩ := h
  refine ⟨lo, ?_⟩
  rw [getD_grows hIn hgI (by omega : o + f < IA.n), getD_grows hIn hgI (by omega : o + f + 1 < IA.n)]
  exact listIn_grows hgL h

theorem tyBlk_grows {LA LA' IA IA' : Area} {o : Nat} {t : IndTypeRec} (hLok : LA.OK) (hIn : IA.n ≤ IA.W.length)
    (hgL : LA.Grows LA') (hgI : IA.Grows IA') (ho : o + 20 ≤ IA.n) (h : TyBlk LA IA o t) : TyBlk LA' IA' o t := by
  obtain ⟨hty, n1, n3, n8⟩ := h
  have G : ∀ j, j < 20 → ∀ d, IA'.W.getD (o + j) d = IA.W.getD (o + j) d :=
    fun j hj d => getD_grows hIn hgI (by omega) d
  have G0 : ∀ d, IA'.W.getD o d = IA.W.getD o d := fun d => getD_grows hIn hgI (by omega) d
  refine ⟨?_, natListBelow_grows hgL hIn hgI (by omega) n1, natListBelow_grows hgL hIn hgI (by omega) n3,
    natListBelow_grows hgL hIn hgI (by omega) n8⟩
  obtain ⟨a0, a1, a3, a5, a7, a8, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩ := hty
  obtain ⟨l1, n1⟩ := n1
  obtain ⟨l3, n3⟩ := n3
  obtain ⟨l8, n8⟩ := n8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [wn, G0, G 1 (by omega), G 2 (by omega), G 3 (by omega), G 4 (by omega), G 5 (by omega),
    G 7 (by omega), G 8 (by omega), G 9 (by omega), G 10 (by omega), G 11 (by omega), G 12 (by omega),
    G 13 (by omega), G 14 (by omega), G 15 (by omega), G 16 (by omega), G 17 (by omega), G 18 (by omega),
    G 19 (by omega)]
  all_goals first
    | assumption
    | exact listAt_grows hLok hgL a1 ⟨l1, n1⟩
    | exact listAt_grows hLok hgL a3 ⟨l3, n3⟩
    | exact listAt_grows hLok hgL a8 ⟨l8, n8⟩

theorem ctBlk_grows {LA LA' IA IA' : Area} {o : Nat} {c : IndCtorRec} (hLok : LA.OK) (hIn : IA.n ≤ IA.W.length)
    (hgL : LA.Grows LA') (hgI : IA.Grows IA') (ho : o + 10 ≤ IA.n) (h : CtBlk LA IA o c) : CtBlk LA' IA' o c := by
  obtain ⟨hct, n4⟩ := h
  have G : ∀ j, j < 10 → ∀ d, IA'.W.getD (o + j) d = IA.W.getD (o + j) d :=
    fun j hj d => getD_grows hIn hgI (by omega) d
  have G0 : ∀ d, IA'.W.getD o d = IA.W.getD o d := fun d => getD_grows hIn hgI (by omega) d
  refine ⟨?_, natListBelow_grows hgL hIn hgI (by omega) n4⟩
  obtain ⟨a0, a0', a1, a2, a3, a4, a6, a7, a8, a9⟩ := hct
  obtain ⟨l4, n4⟩ := n4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [wn, G0, G 1 (by omega), G 2 (by omega), G 3 (by omega), G 4 (by omega), G 5 (by omega),
    G 6 (by omega), G 7 (by omega), G 8 (by omega), G 9 (by omega)]
  all_goals first
    | assumption
    | exact listAt_grows hLok hgL a4 ⟨l4, n4⟩

theorem ruAt_grows {RA RA' : Area} {o : Nat} {r : RuleRec} (hRn : RA.n ≤ RA.W.length) (hg : RA.Grows RA')
    (ho : o + 4 ≤ RA.n) (h : RuAt RA.W o r) : RuAt RA'.W o r := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  all_goals simp only [wn, getD_grows hRn hg (by omega : o + 1 < RA.n), getD_grows hRn hg (by omega : o + 2 < RA.n),
    getD_grows hRn hg (by omega : o + 3 < RA.n)]
  all_goals assumption

theorem rcBlk_grows {LA LA' IA IA' RA RA' : Area} {o : Nat} {r : IndRecRec} (hLok : LA.OK)
    (hIn : IA.n ≤ IA.W.length) (hRn : RA.n ≤ RA.W.length) (hgL : LA.Grows LA') (hgI : IA.Grows IA')
    (hgR : RA.Grows RA') (ho : o + 15 ≤ IA.n) (h : RcBlk LA IA RA o r) : RcBlk LA' IA' RA' o r := by
  obtain ⟨hrc, n1, n5, orr, hin, hcnt, hru⟩ := h
  have G : ∀ j, j < 15 → ∀ d, IA'.W.getD (o + j) d = IA.W.getD (o + j) d :=
    fun j hj d => getD_grows hIn hgI (by omega) d
  refine ⟨?_, natListBelow_grows hgL hIn hgI (by omega) n1, natListBelow_grows hgL hIn hgI (by omega) n5, orr,
    ?_, ?_, ?_⟩
  · obtain ⟨a1, a3, a4, a5, a7, a8, a9, a10, a11, a14⟩ := hrc
    obtain ⟨l1, n1⟩ := n1
    obtain ⟨l5, n5⟩ := n5
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [wn, G 1 (by omega), G 2 (by omega), G 3 (by omega), G 4 (by omega), G 5 (by omega),
      G 6 (by omega), G 7 (by omega), G 8 (by omega), G 9 (by omega), G 10 (by omega), G 11 (by omega),
      G 14 (by omega)]
    all_goals first
      | assumption
      | exact listAt_grows hLok hgL a1 ⟨l1, n1⟩
      | exact listAt_grows hLok hgL a5 ⟨l5, n5⟩
  · rw [G 12 (by omega), G 13 (by omega)]
    exact listIn_grows hgR hin
  · simp only [wn, G 13 (by omega)]
    exact hcnt
  · intro i hi
    have hb := hin.2
    simp only [wn] at hcnt
    rw [hcnt] at hb
    exact ruAt_grows hRn hgR (by omega) (hru i hi)

theorem indBlk_grows {LA LA' IA IA' RA RA' : Area} {o : Nat} {ts : List IndTypeRec} {cs : List IndCtorRec}
    {rs : List IndRecRec} (hLok : LA.OK) (hIn : IA.n ≤ IA.W.length) (hRn : RA.n ≤ RA.W.length)
    (hgL : LA.Grows LA') (hgI : IA.Grows IA') (hgR : RA.Grows RA') (ho : o + 10 ≤ IA.n)
    (h : IndBlk LA IA RA o ts cs rs) : IndBlk LA' IA' RA' o ts cs rs := by
  have G : ∀ j, j < 10 → ∀ d, IA'.W.getD (o + j) d = IA.W.getD (o + j) d :=
    fun j hj d => getD_grows hIn hgI (by omega) d
  obtain ⟨⟨ot, hint, hct, hty⟩, ⟨oc, hinc, hcc, hctr⟩, ⟨orr, hinr, hcr, hrc⟩⟩ := h
  simp only [wn] at hct hcc hcr
  refine ⟨⟨ot, ?_, ?_, ?_⟩, ⟨oc, ?_, ?_, ?_⟩, ⟨orr, ?_, ?_, ?_⟩⟩
  · rw [G 8 (by omega), G 9 (by omega)]; exact listIn_grows hgI hint
  · simp only [wn, G 9 (by omega)]; exact hct
  · intro i hi
    have hb := hint.2
    rw [hct] at hb
    exact tyBlk_grows hLok hIn hgL hgI (by omega) (hty i hi)
  · rw [G 3 (by omega), G 4 (by omega)]; exact listIn_grows hgI hinc
  · simp only [wn, G 4 (by omega)]; exact hcc
  · intro i hi
    have hb := hinc.2
    rw [hcc] at hb
    exact ctBlk_grows hLok hIn hgL hgI (by omega) (hctr i hi)
  · rw [G 6 (by omega), G 7 (by omega)]; exact listIn_grows hgI hinr
  · simp only [wn, G 7 (by omega)]; exact hcr
  · intro i hi
    have hb := hinr.2
    rw [hcr] at hb
    exact rcBlk_grows hLok hIn hRn hgL hgI hgR (by omega) (hrc i hi)

/-- **A block survives growth**: at cells `c'` that keep every area of `c` below its old top, a block of `c`
whose own words lie below its area's top stands for the same object. -/
theorem blockAt_grows {k : Nat} {c c' : Cells} {o : Nat} {r : ObjRec} (hok : c.OK)
    (hb : BlockAt k c.LA c.IA c.RA o r) (ho : o + blockWords k ≤ (areaOf k c).n) (hg : c.Grows c') :
    BlockAt k c'.LA c'.IA c'.RA o r := by
  obtain ⟨hLok, hIok, hRok⟩ := hok
  obtain ⟨gL, gI, gR⟩ := hg
  cases r with
  | ty t =>
    obtain ⟨rfl, h⟩ := hb
    exact ⟨rfl, tyBlk_grows hLok hIok.1 gL gI ho h⟩
  | ct t =>
    obtain ⟨rfl, h⟩ := hb
    exact ⟨rfl, ctBlk_grows hLok hIok.1 gL gI ho h⟩
  | rc t =>
    obtain ⟨rfl, h⟩ := hb
    exact ⟨rfl, rcBlk_grows hLok hIok.1 hRok.1 gL gI gR ho h⟩
  | ru t =>
    obtain ⟨rfl, h⟩ := hb
    exact ⟨rfl, ruAt_grows hRok.1 gR ho h⟩
  | ind ts cs rs =>
    obtain ⟨rfl, h⟩ := hb
    exact ⟨rfl, indBlk_grows hLok hIok.1 hRok.1 gL gI gR ho h⟩

/-! ## Blocks of kinds 1-4 under a change of INDBUF outside their own words -/

/-- A NAT-list field whose two words agree: kept, LISTBUF grown. -/
theorem natListBelow_own {LA LA' : Area} {IW IW' : List (BitVec 64)} {o f : Nat} (hgL : LA.Grows LA')
    (h0 : ∀ d, IW'.getD (o + f) d = IW.getD (o + f) d) (h1 : ∀ d, IW'.getD (o + f + 1) d = IW.getD (o + f + 1) d)
    (h : NatListBelow LA IW o f) : NatListBelow LA' IW' o f := by
  obtain ⟨lo, h⟩ := h
  refine ⟨lo, ?_⟩
  rw [h0, h1]
  exact listIn_grows hgL h

theorem tyBlk_own {LA LA' IA IA' : Area} {o : Nat} {t : IndTypeRec} (hLok : LA.OK) (hgL : LA.Grows LA')
    (G : ∀ j, j < 20 → ∀ d, IA'.W.getD (o + j) d = IA.W.getD (o + j) d) (h : TyBlk LA IA o t) :
    TyBlk LA' IA' o t := by
  obtain ⟨hty, n1, n3, n8⟩ := h
  have G0 : ∀ d, IA'.W.getD o d = IA.W.getD o d := fun d => by simpa using G 0 (by omega) d
  refine ⟨?_, natListBelow_own hgL (G 1 (by omega)) (G 2 (by omega)) n1,
    natListBelow_own hgL (G 3 (by omega)) (G 4 (by omega)) n3,
    natListBelow_own hgL (G 8 (by omega)) (G 9 (by omega)) n8⟩
  obtain ⟨a0, a1, a3, a5, a7, a8, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩ := hty
  obtain ⟨l1, n1⟩ := n1
  obtain ⟨l3, n3⟩ := n3
  obtain ⟨l8, n8⟩ := n8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [wn, G0, G 1 (by omega), G 2 (by omega), G 3 (by omega), G 4 (by omega), G 5 (by omega),
    G 7 (by omega), G 8 (by omega), G 9 (by omega), G 10 (by omega), G 11 (by omega), G 12 (by omega),
    G 13 (by omega), G 14 (by omega), G 15 (by omega), G 16 (by omega), G 17 (by omega), G 18 (by omega),
    G 19 (by omega)]
  all_goals first
    | assumption
    | exact listAt_grows hLok hgL a1 ⟨l1, n1⟩
    | exact listAt_grows hLok hgL a3 ⟨l3, n3⟩
    | exact listAt_grows hLok hgL a8 ⟨l8, n8⟩

theorem ctBlk_own {LA LA' IA IA' : Area} {o : Nat} {c : IndCtorRec} (hLok : LA.OK) (hgL : LA.Grows LA')
    (G : ∀ j, j < 10 → ∀ d, IA'.W.getD (o + j) d = IA.W.getD (o + j) d) (h : CtBlk LA IA o c) :
    CtBlk LA' IA' o c := by
  obtain ⟨hct, n4⟩ := h
  have G0 : ∀ d, IA'.W.getD o d = IA.W.getD o d := fun d => by simpa using G 0 (by omega) d
  refine ⟨?_, natListBelow_own hgL (G 4 (by omega)) (G 5 (by omega)) n4⟩
  obtain ⟨a0, a0', a1, a2, a3, a4, a6, a7, a8, a9⟩ := hct
  obtain ⟨l4, n4⟩ := n4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [wn, G0, G 1 (by omega), G 2 (by omega), G 3 (by omega), G 4 (by omega), G 5 (by omega),
    G 6 (by omega), G 7 (by omega), G 8 (by omega), G 9 (by omega)]
  all_goals first
    | assumption
    | exact listAt_grows hLok hgL a4 ⟨l4, n4⟩

theorem rcBlk_own {LA LA' IA IA' RA RA' : Area} {o : Nat} {r : IndRecRec} (hLok : LA.OK)
    (hRn : RA.n ≤ RA.W.length) (hgL : LA.Grows LA') (hgR : RA.Grows RA')
    (G : ∀ j, j < 15 → ∀ d, IA'.W.getD (o + j) d = IA.W.getD (o + j) d) (h : RcBlk LA IA RA o r) :
    RcBlk LA' IA' RA' o r := by
  obtain ⟨hrc, n1, n5, orr, hin, hcnt, hru⟩ := h
  refine ⟨?_, natListBelow_own hgL (G 1 (by omega)) (G 2 (by omega)) n1,
    natListBelow_own hgL (G 5 (by omega)) (G 6 (by omega)) n5, orr, ?_, ?_, ?_⟩
  · obtain ⟨a1, a3, a4, a5, a7, a8, a9, a10, a11, a14⟩ := hrc
    obtain ⟨l1, n1⟩ := n1
    obtain ⟨l5, n5⟩ := n5
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [wn, G 1 (by omega), G 2 (by omega), G 3 (by omega), G 4 (by omega), G 5 (by omega),
      G 6 (by omega), G 7 (by omega), G 8 (by omega), G 9 (by omega), G 10 (by omega), G 11 (by omega),
      G 14 (by omega)]
    all_goals first
      | assumption
      | exact listAt_grows hLok hgL a1 ⟨l1, n1⟩
      | exact listAt_grows hLok hgL a5 ⟨l5, n5⟩
  · rw [G 12 (by omega), G 13 (by omega)]
    exact listIn_grows hgR hin
  · simp only [wn, G 13 (by omega)]
    exact hcnt
  · intro i hi
    have hb := hin.2
    simp only [wn] at hcnt
    rw [hcnt] at hb
    exact ruAt_grows hRn hgR (by omega) (hru i hi)

/-- **A block of kind 1-4 survives a change of INDBUF outside its own words**: LISTBUF and RULEBUF grown, INDBUF
agreeing on the block's own words only (kinds 1-3 read INDBUF only there; a RULE block reads only RULEBUF). -/
theorem blockAt_own {k : Nat} {LA LA' IA IA' RA RA' : Area} {o : Nat} {r : ObjRec} (hk : k ≠ 5)
    (hb : BlockAt k LA IA RA o r) (hLok : LA.OK) (hgL : LA.Grows LA') (hRn : RA.n ≤ RA.W.length)
    (hgR : RA.Grows RA') (h4 : k = 4 → o + 4 ≤ RA.n)
    (hI : ∀ j, j < blockWords k → ∀ d, IA'.W.getD (o + j) d = IA.W.getD (o + j) d) :
    BlockAt k LA' IA' RA' o r := by
  cases r with
  | ty t =>
    obtain ⟨rfl, h⟩ := hb
    exact ⟨rfl, tyBlk_own hLok hgL hI h⟩
  | ct t =>
    obtain ⟨rfl, h⟩ := hb
    exact ⟨rfl, ctBlk_own hLok hgL hI h⟩
  | rc t =>
    obtain ⟨rfl, h⟩ := hb
    exact ⟨rfl, rcBlk_own hLok hRn hgL hgR hI h⟩
  | ru t =>
    obtain ⟨rfl, h⟩ := hb
    exact ⟨rfl, ruAt_grows hRn hgR (h4 rfl) h⟩
  | ind ts cs rs =>
    obtain ⟨rfl, -⟩ := hb
    exact absurd rfl hk

end ConLecheX86.Prove.F1.Obj
