import ConLecheX86.Prove.F1.Rn.RnLineC
import ConLecheX86.Prove.F1.ValBase
import X86WP.Heap.Store
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model.Renum ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.PgView ConLecheX86.Prove.F1.PgLine ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F1 (end_mem)

namespace ConLecheX86.Prove.F1.Rn.RnLine

variable [XHost]

omit [XHost] in
/-- An end's memory: all but the caller's frame dropped. -/
theorem drop5 {m : DataMem} {a b c d e R : SepProp} (h : m ⊨ a ∗ b ∗ c ∗ d ∗ e ∗ R) : m ⊨ anyHeap ∗ R := by
  refine SepProp.Satisfies.mono ?_ h
  rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
  exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

omit [XHost] in
/-- LREC's word 1 set: the words of the payload are untouched. -/
theorem plAt_set1 {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {pl : LinePayload} {v : BitVec 64}
    (h : PlAt base L wi wi.lr pl) :
    PlAt base L { wi with lr := wi.lr.set 1 v } (wi.lr.set 1 v) pl := by
  have g : ∀ j, j ≠ 1 → (wi.lr.set 1 v).getD j 0#64 = wi.lr.getD j 0#64 := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj), ← List.getD_eq_getElem?_getD]
  have g0 := g 0 (by decide); have g2 := g 2 (by decide); have g3 := g 3 (by decide); have g4 := g 4 (by decide)
  have g5 := g 5 (by decide); have g6 := g 6 (by decide); have g7 := g 7 (by decide); have g8 := g 8 (by decide)
  have g9 := g 9 (by decide); have g10 := g 10 (by decide)
  cases pl with
  | absent => exact ⟨by rw [show ConLecheX86.Prove.F1.PgLine.wn (wi.lr.set 1 v) 0 = ConLecheX86.Prove.F1.PgLine.wn wi.lr 0 from congrArg BitVec.toNat g0]; exact h.1,
      fun j h1 h2 => by rw [show ConLecheX86.Prove.F1.PgLine.wd (wi.lr.set 1 v) j = ConLecheX86.Prove.F1.PgLine.wd wi.lr j from g j (by omega)]; exact h.2 j h1 h2⟩
  | header => show ConLecheX86.Prove.F1.PgLine.wn (wi.lr.set 1 v) 0 = 23; rw [show ConLecheX86.Prove.F1.PgLine.wn (wi.lr.set 1 v) 0 = ConLecheX86.Prove.F1.PgLine.wn wi.lr 0 from congrArg BitVec.toNat g0]; exact h
  | name r => cases r <;> simpa only [PlAt, ConLecheX86.Prove.F1.PgLine.wn, ConLecheX86.Prove.F1.PgLine.wd, StrAt, g0, g2, g3, g4] using h
  | level r => cases r <;> simpa only [PlAt, ConLecheX86.Prove.F1.PgLine.wn, ConLecheX86.Prove.F1.PgLine.wd, g0, g2, g3] using h
  | expr r => cases r <;> simpa only [PlAt, ConLecheX86.Prove.F1.PgLine.wn, ConLecheX86.Prove.F1.PgLine.wd, StrAt, NatsAt, BytesAt, g0, g2, g3, g4, g5, g6] using h
  | decl d =>
    cases d with
    | ind ts cs rs =>
      obtain ⟨h1, h2, h3, h4⟩ := h
      refine ⟨by rw [show ConLecheX86.Prove.F1.PgLine.wn (wi.lr.set 1 v) 0 = ConLecheX86.Prove.F1.PgLine.wn wi.lr 0 from congrArg BitVec.toNat g0]; exact h1,
        by rw [List.length_set]; exact h2, ?_, ?_⟩
      · rw [List.set_set]; exact h3
      · rw [List.set_set]; exact h4
    | _ => simpa only [PlAt, CVAt, ConLecheX86.Prove.F1.PgLine.wn, ConLecheX86.Prove.F1.PgLine.wd, StrAt, NatsAt, g0, g2, g3, g4, g5, g6, g7, g8, g9, g10] using h

/-- The tables with the word at `i` of the key's kind set. -/
def setTab (T : TabImg) (key : IdxKey) (i : Nat) (w : BitVec 32) : TabImg :=
  match key with
  | .in => { T with names := T.names.set i w }
  | .il => { T with levels := T.levels.set i w }
  | .ie => { T with exprs := T.exprs.set i w }

/-- The key's table. -/
def keyTab (T : TabImg) : IdxKey → List (BitVec 32)
  | .in => T.names
  | .il => T.levels
  | .ie => T.exprs

/-- LREC after the line's own number is replaced. -/
def setLr1 (wi : LImg) (v : BitVec 64) : LImg := { wi with lr := wi.lr.set 1 v }

omit [XHost] in
theorem reworded_ok {wi wi1 : LImg} (h : wi.c.OK) (hrw : Reworded wi wi1) : wi1.c.OK := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := h
  have e := hrw.eq
  have l1 := hrw.LA; have l2 := hrw.IA; have l3 := hrw.RA
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [l1, show wi1.c.LA.n = wi.c.LA.n by rw [e]; rfl]; exact a1
  · rw [l1, show wi1.c.LA.b = wi.c.LA.b by rw [e]; rfl]; exact a2
  · rw [l2, show wi1.c.IA.n = wi.c.IA.n by rw [e]; rfl]; exact a3
  · rw [l2, show wi1.c.IA.b = wi.c.IA.b by rw [e]; rfl]; exact a4
  · rw [l3, show wi1.c.RA.n = wi.c.RA.n by rw [e]; rfl]; exact a5
  · rw [l3, show wi1.c.RA.b = wi.c.RA.b by rw [e]; rfl]; exact a6

omit [XHost] in
/-- **What holds at the return of a line that binds a number.** -/
theorem ret_facts {x : RnArgs} {wi1 : LImg} (hrec : RecAt x.base x.L x.wi x.pl x.idx) (hT : TabsOK x.m x.T)
    (hpl : PlAt x.base x.L wi1 wi1.lr (renPl x.m x.pl)) (hrw : Reworded x.wi wi1) {key : IdxKey} {i : Nat}
    (hi : x.idx = some (key, i)) (hlt : i < tabLen) (hn : (kindOf x.m key).next ≤ tabLen)
    (h0 : (keyTab x.T key).getD i 0#32 = 0#32) {v : BitVec 64} {w : BitVec 32}
    (hv : v.toNat = (kindOf x.m key).next) (hw : w.toNat = (kindOf x.m key).next + 1) :
    RecAt x.base x.L (setLr1 wi1 v) (renPl x.m x.pl) (renIdx x.m x.idx) ∧ FreeIdx x.m x.idx ∧
      TabsOK (after x.m x.idx) (setTab x.T key i w) ∧ Reworded x.wi (setLr1 wi1 v) := by
  have hl12 : wi1.lr.length = 12 := hrw.lr.trans hrec.len
  have hko : wi1.c.OK := reworded_ok hrec.ok hrw
  refine ⟨⟨plAt_set1 hpl, fun _ => ?_, ?_, ?_, ?_, hko⟩, ?_, ?_, ⟨?_, ?_, hrw.LA, hrw.IA, hrw.RA⟩⟩
  · show ((wi1.lr.set 1 v).getD 1 0#64).toNat = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), hi]; exact hv
  · rw [idxCode_renIdx, plCode_renPl]; exact hrec.code
  · rw [plCode_renPl]; exact hrec.ne
  · show (wi1.lr.set 1 v).length = 12; rw [List.length_set]; exact hl12
  · rw [hi]
    cases key
    · exact (hT.names.free_iff hlt).mpr h0
    · exact (hT.levels.free_iff hlt).mpr h0
    · exact (hT.exprs.free_iff hlt).mpr h0
  · rw [hi]
    cases key
    · exact ⟨hT.names.bind hlt hn hw, hT.levels, hT.exprs⟩
    · exact ⟨hT.names, hT.levels.bind hlt hn hw, hT.exprs⟩
    · exact ⟨hT.names, hT.levels, hT.exprs.bind hlt hn hw⟩
  · conv => lhs; unfold setLr1; rw [hrw.eq]
    rfl
  · show (wi1.lr.set 1 v).length = _; rw [List.length_set]; exact hrw.lr

set_option maxHeartbeats 1000000 in
/-- Region `bind`: the line's own number is free and is bound to the next dense number of its kind; a declaration has
none. -/
theorem r_bind {k0 : Nat} (hk : XInfixAt code k0) (dc : Nat) (x : RnArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (wi1 : LImg) :
    (cuts dc x R ra t).Region (lineC.Outcome (dc + 16) x R ra t) (.bind wi1) := by
  xenter hk
  obtain ⟨hcall, hne22, hpl, hidx, hrw⟩ := hpre
  obtain ⟨hsp, h14, h15, hdf, hkept, hbx⟩ := callFacts hcall
  obtain ⟨hregs, hargs, hacc, hal, hstk, hdc⟩ := hcall
  have hargs0 := hargs
  obtain ⟨hdi0, hrec, hne23, hT, hcnt⟩ := hargs0
  have hacc0 := hacc
  obtain ⟨⟨hS, hLA, hIA, hRA⟩, hTn, hTl, hTe⟩ := hacc0
  have hc : wn wi1.lr 0 = plCode x.pl := (plAt_code_pj hpl).trans (plCode_renPl _ _)
  have hcode := hrec.code
  have hcls := cls_cases (plCode x.pl)
  have hl12 : wi1.lr.length = 12 := hrw.lr.trans hrec.len
  have hLn : x.T.names.length = 1048576 := hT.names.len
  have hLl : x.T.levels.length = 1048576 := hT.levels.len
  have hLe : x.T.exprs.length = 1048576 := hT.exprs.len
  have hLR : WrOK s.regs.rbx.toBitVec (8 * 12) := by rw [hbx]; exact hS.sub 1280 96 (by omega)
  have hS' : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hS
  have t1 : tabAt s.regs.r14.toBitVec 1 = s.regs.r14.toBitVec + 54525952#64 := rfl
  have t2 : tabAt s.regs.r14.toBitVec 2 = s.regs.r14.toBitVec + 58720256#64 := rfl
  have t3 : tabAt s.regs.r14.toBitVec 3 = s.regs.r14.toBitVec + 62914560#64 := rfl
  rw [← h14, t1] at hTn
  rw [← h14, t2] at hTl
  rw [← h14, t3] at hTe
  unfold tabLen at hTn hTl hTe
  simp only [Mem, RecCells, TabCells, IdCells]
  rw [← hbx, ← h14, t1, t2, t3]
  have ub : ∀ {a b : BitVec 64}, a.ult b = true → a.toNat < b.toNat := fun h => by
    simpa only [BitVec.ult, decide_eq_true_eq] using h
  have nb : ∀ {a b : BitVec 64}, a.ult b = false → b.toNat ≤ a.toNat := fun h => by
    simpa only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] using h
  have hc0 : (wi1.lr.getD 0 0#64).toNat = plCode x.pl := hc
  have dec : ∀ {st : MachineData}, st.regs.r14 = s.regs.r14 → st.regs.r15 = s.regs.r15 → st.df = false →
      st.dmem ⊨ anyHeap ∗ R → (lineC.Outcome (dc + 16) x R ra t) ⟨st, Kraken.Labels.label! "cl_decline"⟩ :=
    fun e1 e2 e3 hm => Or.inr ⟨⟨GiveUp.decline, e1.trans h14, e2.trans h15, e3, ⟨rfl, rfl, rfl, rfl⟩⟩, hm⟩
  have rej : ∀ {st : MachineData}, st.regs.r14 = s.regs.r14 → st.regs.r15 = s.regs.r15 → st.df = false →
      st.dmem ⊨ anyHeap ∗ R → (lineC.Outcome (dc + 16) x R ra t) ⟨st, Kraken.Labels.label! "cl_reject"⟩ :=
    fun e1 e2 e3 hm => Or.inr ⟨⟨GiveUp.reject, e1.trans h14, e2.trans h15, e3, ⟨rfl, rfl, rfl, rfl⟩⟩, hm⟩
  xrun hk
  · rename_i c1 c2 c3 c4
    have g0 := nb c3; rw [hc0] at g0; simp only [BitVec.toNat_ofNat] at g0
    have g1 : plCode x.pl ≠ 24 := by
      intro e
      have : wi1.lr.getD 0 0#64 = 24#64 := BitVec.eq_of_toNat_eq (hc0.trans e)
      rw [this] at c4; cases c4
    have hi : x.idx = none := by
      rcases hx : x.idx with _ | ⟨_ | _ | _, i⟩
      · rfl
      · rw [hx] at hcode; have := hcls.1 hcode.symm; omega
      · rw [hx] at hcode; have := hcls.2.1 hcode.symm; omega
      · rw [hx] at hcode; have := hcls.2.2.1 hcode.symm; omega
    xcut (.ret wi1 x.T)
    · refine ⟨?_, hal, hstk, hdc, ⟨hpl, ?_, ?_, ?_, hl12, reworded_ok hrec.ok hrw⟩, ?_, ?_, hrw⟩
      · obtain ⟨-, rbp, r12, r13, -, -, -, -, -⟩ := hregs
        exact ⟨hsp, rbp, r12, r13, h14, h15, hdf, hkept, hbx⟩
      · rw [hi]; intro h; cases h
      · rw [idxCode_renIdx, plCode_renPl]; exact hrec.code
      · rw [plCode_renPl]; exact hrec.ne
      · rw [hi]; trivial
      · rw [hi]; exact hT
    · simp only [Mem, RecCells, TabCells, IdCells]
      rw [← hbx, ← h14, t1, t2, t3]
      xsep hm
  · xend; exact dec rfl rfl hdf (drop5 hm)
  · xend; exact dec rfl rfl hdf (drop5 hm)
  · rename_i b1 b2 b3 _ _
    have hw1b : (wi1.lr.getD 1 0#64).toNat < 1048576 := ub b2
    have hi4 : (wi1.lr.getD 1 0#64 * 4#64).toNat = 4 * (wi1.lr.getD 1 0#64).toNat := RnIds.mul4_toNat (by omega)
    obtain ⟨B1, hB1⟩ : ∃ B, s.regs.r14.toBitVec + 54525952#64 = B := ⟨_, rfl⟩
    rw [hB1] at hTn ⊢
    xrun hk
    · xend; exact rej rfl rfl hdf (drop5 hm)
    · have hq : (wi1.lr.getD 1 0#64 * 4#64).toNat / 4 = (wi1.lr.getD 1 0#64).toNat := by rw [hi4]; omega
      rename_i bz
      have hzero : x.T.names.getD (wi1.lr.getD 1 0#64).toNat 0#32 = 0#32 := by rw [← hq]; exact bz
      obtain ⟨i, hi, hiw⟩ : ∃ i, x.idx = some (.in, i) ∧ (wi1.lr.getD 1 0#64).toNat = i := by
        have g1 := ub b1; rw [hc0] at g1; simp only [BitVec.toNat_ofNat] at g1
        rcases hx : x.idx with _ | ⟨_ | _ | _, i⟩
        · rw [hx] at hcode; have := hcls.2.2.2 hcode.symm; omega
        · exact ⟨i, rfl, (hidx (by rw [hx]; rfl)).trans (by rw [hx]; rfl)⟩
        · rw [hx] at hcode; have := hcls.2.1 hcode.symm; omega
        · rw [hx] at hcode; have := hcls.2.2.1 hcode.symm; omega
      have hnn : (BitVec.ofNat 64 x.ids.nn).toNat = x.m.names.next := by
        rw [BitVec.toNat_ofNat, hcnt.names]
        have := hT.names.next; unfold tabLen at this
        exact Nat.mod_eq_of_lt (by omega)
      have hnle : x.m.names.next ≤ tabLen := by have := nb b3; rw [hnn] at this; exact this
      have hw32 : (BitVec.setWidth 32 (BitVec.ofNat 64 x.ids.nn + 1#64)).toNat = x.m.names.next + 1 := by
        unfold tabLen at hnle
        rw [BitVec.toNat_setWidth, BitVec.toNat_add, hnn]
        show (x.m.names.next + 1) % 2 ^ 64 % 2 ^ 32 = _
        omega
      xcut (.ret (setLr1 wi1 (BitVec.ofNat 64 x.ids.nn))
        (setTab x.T .in (wi1.lr.getD 1 0#64).toNat (BitVec.setWidth 32 (BitVec.ofNat 64 x.ids.nn + 1#64))))
      · refine ⟨?_, hal, hstk, hdc, ret_facts (key := .in) hrec hT hpl hrw (hi.trans (by rw [hiw])) hw1b hnle hzero hnn hw32⟩
        obtain ⟨-, rbp, r12, r13, -, -, -, -, -⟩ := hregs
        exact ⟨hsp, rbp, r12, r13, h14, h15, hdf, hkept, hbx⟩
      · simp only [Mem, RecCells, TabCells, IdCells, setLr1, setTab]
        rw [← hbx, ← h14, t1, t2, t3, hB1]
        rw [hq] at hm
        xsep hm
  · xend; exact dec rfl rfl hdf (drop5 hm)
  · xend; exact dec rfl rfl hdf (drop5 hm)
  · rename_i b0 b1 b2 b3 _ _
    have hw1b : (wi1.lr.getD 1 0#64).toNat < 1048576 := ub b2
    have hi4 : (wi1.lr.getD 1 0#64 * 4#64).toNat = 4 * (wi1.lr.getD 1 0#64).toNat := RnIds.mul4_toNat (by omega)
    obtain ⟨B1, hB1⟩ : ∃ B, s.regs.r14.toBitVec + 58720256#64 = B := ⟨_, rfl⟩
    rw [hB1] at hTl ⊢
    xrun hk
    · xend; exact rej rfl rfl hdf (drop5 hm)
    · have hq : (wi1.lr.getD 1 0#64 * 4#64).toNat / 4 = (wi1.lr.getD 1 0#64).toNat := by rw [hi4]; omega
      rename_i bz
      have hzero : x.T.levels.getD (wi1.lr.getD 1 0#64).toNat 0#32 = 0#32 := by rw [← hq]; exact bz
      obtain ⟨i, hi, hiw⟩ : ∃ i, x.idx = some (.il, i) ∧ (wi1.lr.getD 1 0#64).toNat = i := by
        have g0 := nb b0; rw [hc0] at g0; simp only [BitVec.toNat_ofNat] at g0
        have g1 := ub b1; rw [hc0] at g1; simp only [BitVec.toNat_ofNat] at g1
        rcases hx : x.idx with _ | ⟨_ | _ | _, i⟩
        · rw [hx] at hcode; have := hcls.2.2.2 hcode.symm; omega
        · rw [hx] at hcode; have := hcls.1 hcode.symm; omega
        · exact ⟨i, rfl, (hidx (by rw [hx]; rfl)).trans (by rw [hx]; rfl)⟩
        · rw [hx] at hcode; have := hcls.2.2.1 hcode.symm; omega
      have hnn : (BitVec.ofNat 64 x.ids.nl).toNat = x.m.levels.next := by
        rw [BitVec.toNat_ofNat, hcnt.levels]
        have := hT.levels.next; unfold tabLen at this
        exact Nat.mod_eq_of_lt (by omega)
      have hnle : x.m.levels.next ≤ tabLen := by have := nb b3; rw [hnn] at this; exact this
      have hw32 : (BitVec.setWidth 32 (BitVec.ofNat 64 x.ids.nl + 1#64)).toNat = x.m.levels.next + 1 := by
        unfold tabLen at hnle
        rw [BitVec.toNat_setWidth, BitVec.toNat_add, hnn]
        show (x.m.levels.next + 1) % 2 ^ 64 % 2 ^ 32 = _
        omega
      xcut (.ret (setLr1 wi1 (BitVec.ofNat 64 x.ids.nl))
        (setTab x.T .il (wi1.lr.getD 1 0#64).toNat (BitVec.setWidth 32 (BitVec.ofNat 64 x.ids.nl + 1#64))))
      · refine ⟨?_, hal, hstk, hdc, ret_facts (key := .il) hrec hT hpl hrw (hi.trans (by rw [hiw])) hw1b hnle hzero hnn hw32⟩
        obtain ⟨-, rbp, r12, r13, -, -, -, -, -⟩ := hregs
        exact ⟨hsp, rbp, r12, r13, h14, h15, hdf, hkept, hbx⟩
      · simp only [Mem, RecCells, TabCells, IdCells, setLr1, setTab]
        rw [← hbx, ← h14, t1, t2, t3, hB1]
        rw [hq] at hm
        xsep hm
  · xend; exact dec rfl rfl hdf (drop5 hm)
  · xend; exact dec rfl rfl hdf (drop5 hm)
  · rename_i c0 b0 b1 b2 b3 _ _
    have hw1b : (wi1.lr.getD 1 0#64).toNat < 1048576 := ub b2
    have hi4 : (wi1.lr.getD 1 0#64 * 4#64).toNat = 4 * (wi1.lr.getD 1 0#64).toNat := RnIds.mul4_toNat (by omega)
    obtain ⟨B1, hB1⟩ : ∃ B, s.regs.r14.toBitVec + 62914560#64 = B := ⟨_, rfl⟩
    rw [hB1] at hTe ⊢
    xrun hk
    · xend; exact rej rfl rfl hdf (drop5 hm)
    · have hq : (wi1.lr.getD 1 0#64 * 4#64).toNat / 4 = (wi1.lr.getD 1 0#64).toNat := by rw [hi4]; omega
      rename_i bz
      have hzero : x.T.exprs.getD (wi1.lr.getD 1 0#64).toNat 0#32 = 0#32 := by rw [← hq]; exact bz
      obtain ⟨i, hi, hiw⟩ : ∃ i, x.idx = some (.ie, i) ∧ (wi1.lr.getD 1 0#64).toNat = i := by
        have g2 := nb c0; rw [hc0] at g2; simp only [BitVec.toNat_ofNat] at g2
        have g0 := nb b0; rw [hc0] at g0; simp only [BitVec.toNat_ofNat] at g0
        have g1 := ub b1; rw [hc0] at g1; simp only [BitVec.toNat_ofNat] at g1
        rcases hx : x.idx with _ | ⟨_ | _ | _, i⟩
        · rw [hx] at hcode; have := hcls.2.2.2 hcode.symm; omega
        · rw [hx] at hcode; have := hcls.1 hcode.symm; omega
        · rw [hx] at hcode; have := hcls.2.1 hcode.symm; omega
        · exact ⟨i, rfl, (hidx (by rw [hx]; rfl)).trans (by rw [hx]; rfl)⟩
      have hnn : (BitVec.ofNat 64 x.ids.ne).toNat = x.m.exprs.next := by
        rw [BitVec.toNat_ofNat, hcnt.exprs]
        have := hT.exprs.next; unfold tabLen at this
        exact Nat.mod_eq_of_lt (by omega)
      have hnle : x.m.exprs.next ≤ tabLen := by have := nb b3; rw [hnn] at this; exact this
      have hw32 : (BitVec.setWidth 32 (BitVec.ofNat 64 x.ids.ne + 1#64)).toNat = x.m.exprs.next + 1 := by
        unfold tabLen at hnle
        rw [BitVec.toNat_setWidth, BitVec.toNat_add, hnn]
        show (x.m.exprs.next + 1) % 2 ^ 64 % 2 ^ 32 = _
        omega
      xcut (.ret (setLr1 wi1 (BitVec.ofNat 64 x.ids.ne))
        (setTab x.T .ie (wi1.lr.getD 1 0#64).toNat (BitVec.setWidth 32 (BitVec.ofNat 64 x.ids.ne + 1#64))))
      · refine ⟨?_, hal, hstk, hdc, ret_facts (key := .ie) hrec hT hpl hrw (hi.trans (by rw [hiw])) hw1b hnle hzero hnn hw32⟩
        obtain ⟨-, rbp, r12, r13, -, -, -, -, -⟩ := hregs
        exact ⟨hsp, rbp, r12, r13, h14, h15, hdf, hkept, hbx⟩
      · simp only [Mem, RecCells, TabCells, IdCells, setLr1, setTab]
        rw [← hbx, ← h14, t1, t2, t3, hB1]
        rw [hq] at hm
        xsep hm
  · xend; exact dec rfl rfl hdf (drop5 hm)
  · xend; exact dec rfl rfl hdf (drop5 hm)
  · rename_i c1 c0 b0 b1 b2 b3 _ _
    have hw1b : (wi1.lr.getD 1 0#64).toNat < 1048576 := ub b2
    have hi4 : (wi1.lr.getD 1 0#64 * 4#64).toNat = 4 * (wi1.lr.getD 1 0#64).toNat := RnIds.mul4_toNat (by omega)
    obtain ⟨B1, hB1⟩ : ∃ B, s.regs.r14.toBitVec + 62914560#64 = B := ⟨_, rfl⟩
    rw [hB1] at hTe ⊢
    xrun hk
    · xend; exact rej rfl rfl hdf (drop5 hm)
    · have hq : (wi1.lr.getD 1 0#64 * 4#64).toNat / 4 = (wi1.lr.getD 1 0#64).toNat := by rw [hi4]; omega
      rename_i bz
      have hzero : x.T.exprs.getD (wi1.lr.getD 1 0#64).toNat 0#32 = 0#32 := by rw [← hq]; exact bz
      obtain ⟨i, hi, hiw⟩ : ∃ i, x.idx = some (.ie, i) ∧ (wi1.lr.getD 1 0#64).toNat = i := by
        have g1 : plCode x.pl = 24 := by rw [← hc0, b1]; rfl
        rcases hx : x.idx with _ | ⟨_ | _ | _, i⟩
        · rw [hx] at hcode; have := hcls.2.2.2 hcode.symm; omega
        · rw [hx] at hcode; have := hcls.1 hcode.symm; omega
        · rw [hx] at hcode; have := hcls.2.1 hcode.symm; omega
        · exact ⟨i, rfl, (hidx (by rw [hx]; rfl)).trans (by rw [hx]; rfl)⟩
      have hnn : (BitVec.ofNat 64 x.ids.ne).toNat = x.m.exprs.next := by
        rw [BitVec.toNat_ofNat, hcnt.exprs]
        have := hT.exprs.next; unfold tabLen at this
        exact Nat.mod_eq_of_lt (by omega)
      have hnle : x.m.exprs.next ≤ tabLen := by have := nb b3; rw [hnn] at this; exact this
      have hw32 : (BitVec.setWidth 32 (BitVec.ofNat 64 x.ids.ne + 1#64)).toNat = x.m.exprs.next + 1 := by
        unfold tabLen at hnle
        rw [BitVec.toNat_setWidth, BitVec.toNat_add, hnn]
        show (x.m.exprs.next + 1) % 2 ^ 64 % 2 ^ 32 = _
        omega
      xcut (.ret (setLr1 wi1 (BitVec.ofNat 64 x.ids.ne))
        (setTab x.T .ie (wi1.lr.getD 1 0#64).toNat (BitVec.setWidth 32 (BitVec.ofNat 64 x.ids.ne + 1#64))))
      · refine ⟨?_, hal, hstk, hdc, ret_facts (key := .ie) hrec hT hpl hrw (hi.trans (by rw [hiw])) hw1b hnle hzero hnn hw32⟩
        obtain ⟨-, rbp, r12, r13, -, -, -, -, -⟩ := hregs
        exact ⟨hsp, rbp, r12, r13, h14, h15, hdf, hkept, hbx⟩
      · simp only [Mem, RecCells, TabCells, IdCells, setLr1, setTab]
        rw [← hbx, ← h14, t1, t2, t3, hB1]
        rw [hq] at hm
        xsep hm

end ConLecheX86.Prove.F1.Rn.RnLine
