import ConLecheX86.Prove.F11.Blk.CrecCuts
import ConLecheX86.Prove.F11.Blk.CrecRRecFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open X86WP.Loop
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.Store (pack fld)
open ConLecheX86.Prove.F11.G2
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecOK ListAt listWords crecSize c5Of kindOf tableAt
  tableWords AgreeBelow)
open ConLecheX86.Prove.Env.Halves (halves join32)
open ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11.Blk.CrecMakeCode

namespace ConLecheX86.Prove.F11.Blk.CrecAny

variable [XHost]

/-! ## The places of three blocks, and a load from the source stated before its run -/

theorem ctorse_at {k : Nat} (hk : XInfixAt code k) :
    XInfixAt b11 (k + b0.length + b1.length + b2.length + b3.length + b4.length + b5.length + b6.length + b7.length +
      b8.length + b9.length + b10.length) :=
  X86WP.infix_append_left (X86WP.infix_append_right (X86WP.infix_append_right (X86WP.infix_append_right
      (X86WP.infix_append_right (X86WP.infix_append_right (X86WP.infix_append_right (X86WP.infix_append_right
      (X86WP.infix_append_right (X86WP.infix_append_right (X86WP.infix_append_right (X86WP.infix_append_right (show
      XInfixAt (b0 ++ (b1 ++ (b2 ++ (b3 ++ (b4 ++ (b5 ++ (b6 ++ (b7 ++ (b8 ++ (b9 ++ (b10 ++ (b11 ++ (b12 ++ b13 ++ b14 ++
      b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23))))))))))))) k from hk))))))))))))

theorem pte_at {k : Nat} (hk : XInfixAt code k) :
    XInfixAt b13 (k + b0.length + b1.length + b2.length + b3.length + b4.length + b5.length + b6.length + b7.length +
      b8.length + b9.length + b10.length + b11.length + b12.length) :=
  X86WP.infix_append_left (X86WP.infix_append_right (X86WP.infix_append_right (X86WP.infix_append_right
      (X86WP.infix_append_right (X86WP.infix_append_right (X86WP.infix_append_right (X86WP.infix_append_right
      (X86WP.infix_append_right (X86WP.infix_append_right (X86WP.infix_append_right (X86WP.infix_append_right
      (X86WP.infix_append_right (X86WP.infix_append_right (show XInfixAt (b0 ++ (b1 ++ (b2 ++ (b3 ++ (b4 ++ (b5 ++ (b6 ++
      (b7 ++ (b8 ++ (b9 ++ (b10 ++ (b11 ++ (b12 ++ (b13 ++ (b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++
      b23))))))))))))))) k from hk))))))))))))))

private theorem wpS_srcI {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P S F : SepProp}
    {ea : BitVec 64} {w : Width} {v : w.type} (hr : RdFrom S ea w v) (h : P ⊢ S ∗ F)
    (k : X86WP.MemRd (Satisfies P) ea w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k (MemRd.of_rdFrom h hr)

omit [XHost] in
theorem listOut_length (ws : List (BitVec 64)) (h : cntW ws + 1 ≤ 2 * ws.length) :
    (listOut ws).length = 2 * lw2 (cntW ws) := by
  unfold listOut
  split <;> simp only [List.length_append, List.length_take, ConLecheX86.Prove.Env.Halves.length_halves,
    List.length_cons, List.length_nil, lw2] <;> omega

omit [XHost] in
theorem tabOut_length (g : CmG) (h : 4 + nFld g ≤ 2 * g.tw.length) :
    (tabOut g).length = 4 + rnd2 (nFld g) := by
  unfold tabOut
  split <;> simp only [List.length_append, List.length_take, List.length_drop,
    ConLecheX86.Prove.Env.Halves.length_halves, List.length_cons, List.length_nil, rnd2] <;> omega

omit [XHost] in
theorem outA_length_ind (x : CmE) (ar : Bool) (g : CmG) (hkd : kindB x = 4)
    (hbL : cntW g.lw + 1 ≤ 2 * g.lw.length) (hbA : cntW g.aw + 1 ≤ 2 * g.aw.length)
    (hbC : cntW g.cw + 1 ≤ 2 * g.cw.length) (hbT : hasTab x ar = true → 4 + nFld g ≤ 2 * g.tw.length) :
    (outA x ar g).length = 2 * (szA x ar g - 6) := by
  unfold outA szA tailOut szOf
  simp only [hkd, ite_true]
  rw [List.length_append, List.length_append, List.length_append, listOut_length _ hbL, listOut_length _ hbA,
    listOut_length _ hbC]
  by_cases hT : hasTab x ar = true
  · rw [if_pos hT, if_pos hT, tabOut_length g (hbT hT)]; simp only [rnd2]; omega
  · rw [if_neg hT, if_neg hT]; simp only [List.length_nil]; omega

omit [XHost] in
theorem nLAC_le (x : CmE) (ar : Bool) (g : CmG) (hkd : kindB x = 4) : nLAC g ≤ (outA x ar g).length := by
  show (listOut g.lw).length + (listOut g.aw).length + (listOut g.cw).length ≤ (tailOut x ar g (aTop x.e ar)).length
  unfold tailOut
  simp only [hkd, ite_true, List.length_append]
  omega

omit [XHost] in
theorem frA_length (x : CmE) (ar : Bool) : (frA x ar).length = 2 * ((wsA x ar).length - (oA x ar + 6)) := by
  unfold frA
  rw [ConLecheX86.Prove.Env.Halves.length_halves, List.length_drop]

omit [XHost] in
theorem restA_length (x : CmE) (ar : Bool) (g : CmG) (b j : Nat) (h1 : b + j ≤ (outA x ar g).length)
    (h2 : (outA x ar g).length ≤ (frA x ar).length) : (restA x ar g b j).length = (frA x ar).length - b := by
  unfold restA
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

/-- A store of the next tail cell: the list at `r9` with `j` cells written gets `j + 1`. -/
theorem restA_set (x : CmE) (ar : Bool) (g : CmG) (b j : Nat) (h1 : b + j < (outA x ar g).length)
    (h2 : (outA x ar g).length ≤ (frA x ar).length) (v : BitVec 32) (hv : v = (outA x ar g).getD (b + j) 0#32) :
    (restA x ar g b j).set j v = restA x ar g b (j + 1) := by
  unfold restA
  have e : ∀ n, (frA x ar).drop (b + n) = ((frA x ar).drop b).drop n := fun n => by rw [List.drop_drop]
  rw [e, e, hv]
  have hv' : (outA x ar g).getD (b + j) 0#32 = ((outA x ar g).drop b).getD j 0#32 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [hv']
  exact ConLecheX86.Prove.Env.InstallCv.set_step _ _ _ _ (by simp only [List.length_drop]; omega)
    (by simp only [List.length_drop]; omega)

omit [XHost] in
theorem listOut_getD (ws : List (BitVec 64)) (j : Nat) (hj : j ≤ cntW ws) (h : cntW ws + 1 ≤ 2 * ws.length) :
    (listOut ws).getD j 0#32 = (halves ws).getD j 0#32 := by
  unfold listOut
  have hl : j < ((halves ws).take (cntW ws + 1)).length := by
    simp only [List.length_take, ConLecheX86.Prove.Env.Halves.length_halves]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hl, List.getElem?_take_of_lt (by omega),
    ← List.getD_eq_getElem?_getD]

omit [XHost] in
theorem listOut_pad (ws : List (BitVec 64)) (he : cntW ws % 2 = 0) (h : cntW ws + 1 ≤ 2 * ws.length) :
    (listOut ws).getD (cntW ws + 1) 0#32 = 0#32 := by
  unfold listOut
  have hl : ((halves ws).take (cntW ws + 1)).length = cntW ws + 1 := by
    simp only [List.length_take, ConLecheX86.Prove.Env.Halves.length_halves]; omega
  rw [if_pos he, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.sub_self]
  rfl

omit [XHost] in
theorem outA_getD_ctors (x : CmE) (ar : Bool) (g : CmG) (hkd : kindB x = 4) (j : Nat)
    (hj : j < (listOut g.cw).length) :
    (outA x ar g).getD (nLA g + j) 0#32 = (listOut g.cw).getD j 0#32 := by
  show (tailOut x ar g (aTop x.e ar)).getD ((listOut g.lw).length + (listOut g.aw).length + j) 0#32 = _
  unfold tailOut
  simp only [hkd, ite_true]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by
    simp only [List.length_append]; omega), List.getElem?_append_right (by simp only [List.length_append]; omega)]
  simp only [List.length_append, Nat.add_sub_cancel_left]

omit [XHost] in
theorem outA_getD_tab (x : CmE) (ar : Bool) (g : CmG) (hkd : kindB x = 4) (hT : hasTab x ar = true) (j : Nat) :
    (outA x ar g).getD (nLAC g + j) 0#32 = (tabOut g).getD j 0#32 := by
  show (tailOut x ar g (aTop x.e ar)).getD
    ((listOut g.lw).length + (listOut g.aw).length + (listOut g.cw).length + j) 0#32 = _
  unfold tailOut
  simp only [hkd, ite_true, hT]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by
    simp only [List.length_append]; omega)]
  simp only [List.length_append, Nat.add_sub_cancel_left]

omit [XHost] in
/-- The list at `r9` after its `j` cells: the cells, and the next list at `r9 + 4 X` (`X.toNat = j`). -/
theorem split_r9 (x : CmE) (ar : Bool) (g : CmG) (r X : BitVec 64) (b j : Nat) (hX : X.toNat = j)
    (hbj : b + j ≤ (outA x ar g).length) :
    (r ↦₃₂* restA x ar g b j) =
      ((r ↦₃₂* ((outA x ar g).drop b).take j) ∗ ((r + X * 4#64) ↦₃₂* restA x ar g (b + j) 0)) := by
  unfold restA
  have hlen : (((outA x ar g).drop b).take j).length = j := by
    simp only [List.length_take, List.length_drop]; omega
  rw [X86WP.Heap.WordList.words32_append, hlen, X86WP.Heap.WordList.ix4_addr0, hX]
  simp only [List.take_zero, List.nil_append, Nat.add_zero]

omit [XHost] in
theorem tab_of (x : CmE) (ar : Bool) (hT : hasTab x ar = true) : ar = true ∧ dwW x 6 ≠ 0#64 := by
  unfold hasTab at hT
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hT
  exact ⟨hT.1.2, hT.2⟩

omit [XHost] in
theorem tab_intro (x : CmE) (ar : Bool) (hkd : kindB x = 4) (har : ar = true) (h6 : dwW x 6 ≠ 0#64) :
    hasTab x ar = true := by
  unfold hasTab
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  exact ⟨⟨hkd, har⟩, h6⟩

omit [XHost] in
theorem area_true {ar : Bool} {t : MachineData} (h : AreaArg ar t) (hne : BitVec.setWidth 32 t.regs.rdi.toBitVec ≠ 0#32) :
    ar = true := by
  cases ar with
  | true => rfl
  | false =>
    exfalso; apply hne
    apply BitVec.eq_of_toNat_eq
    exact h

omit [XHost] in
theorem area_ne {ar : Bool} {t : MachineData} (h : AreaArg ar t) (har : ar = true) :
    BitVec.setWidth 32 t.regs.rdi.toBitVec ≠ 0#32 := by
  subst har
  intro h0
  apply h
  rw [h0]; rfl

omit [XHost] in
theorem room_bounds (x : CmE) (ar : Bool) (h : AreaRoomOK x.e ar) :
    (wsA x ar).length < 2 ^ 32 ∧ (bA x ar).toNat + 8 * (wsA x ar).length ≤ 2 ^ 64 := by
  cases ar with
  | true => exact ⟨h.2.1, h.2.2.2⟩
  | false =>
    refine ⟨?_, Nat.le_of_lt h.2.2⟩
    show x.e.rws.length < 2 ^ 32
    rw [h.2.1]; unfold cOvlRecW; decide

omit [XHost] in
theorem frameM_eq (Rf : SepProp) (ra : Int64) (P : SepProp) (s : MachineData) :
    frameM Rf ra P s = Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (P ∗ Rf)) := by
  unfold frameM
  rw [BitVec.sub_zero, X86WP.Heap.memRegion_zero, SepProp.emp_sepConj]

omit [XHost] in
theorem heap_words32_eq (a : BitVec 64) (vs : List (BitVec 32)) :
    X86WP.Heap.pointsToWords32 a vs = ConLecheX86.Prove.Store.pointsToWords32 a vs := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih =>
    rw [X86WP.Heap.pointsToWords32_cons, ConLecheX86.Prove.Store.pointsToWords32_cons, ih]

@[local xside] theorem MemWr.of_hwords32_in_64 {P F : SepProp} {a ea : BitVec 64} {vs : List (BitVec 32)}
    {off : Nat} {v : BitVec 64} (h : P ⊢ (X86WP.Heap.pointsToWords32 a vs) ∗ F) (hk : (ea - a).toNat = off)
    (hal : off % 4 = 0) (hoff : off / 4 + 1 < vs.length) :
    X86WP.MemWr (Satisfies P) ea .W64 v
      (Satisfies ((X86WP.Heap.pointsToWords32 a
        ((vs.set (off / 4) (v.extractLsb' 0 32)).set (off / 4 + 1) (v.extractLsb' 32 32))) ∗ F)) := by
  rw [heap_words32_eq] at h ⊢
  exact ConLecheX86.Prove.Store.MemWr.of_words32_in_64 h hk hal hoff

omit [XHost] in
theorem outA_len_split (x : CmE) (ar : Bool) (g : CmG) (hkd : kindB x = 4) :
    (outA x ar g).length = nLA g + (listOut g.cw).length + (if hasTab x ar then (tabOut g).length else 0) := by
  show (tailOut x ar g (aTop x.e ar)).length = _
  unfold tailOut
  simp only [hkd, ite_true, List.length_append]
  split <;> simp

omit [XHost] in
theorem nFld_eq (g : CmG) (h : 0 < g.tw.length) :
    nFld g = (BitVec.setWidth 64 (BitVec.setWidth 32 (g.tw.getD 0 0#64 >>> 32))).toNat := by
  have := (halves_getD g.tw 0 h).2
  simp only [Nat.mul_zero, Nat.zero_add] at this
  unfold nFld
  rw [this]; simp only [BitVec.toNat_setWidth]; omega

omit [XHost] in
theorem hCt_set5 (x : CmE) (ar : Bool) (g : CmG) (v : BitVec 64) (hv : v = hdrW x ar g 5) :
    (hCt x ar g).set 5 v = hFin x ar g := by
  subst hv; rfl

omit [XHost] in
theorem hdrW5_tab (x : CmE) (ar : Bool) (g : CmG) (hT : hasTab x ar = true) :
    hdrW x ar g 5 = BitVec.ofNat 64 (offT g (oA x ar)) := by
  unfold hdrW hdrOut; simp [hT]

omit [XHost] in
theorem hdrW5_no (x : CmE) (ar : Bool) (g : CmG) (hT : ¬ hasTab x ar = true) : hdrW x ar g 5 = 0#64 := by
  unfold hdrW hdrOut; simp [hT]

omit [XHost] in
theorem offT_eq (g : CmG) (o : Nat) (hl : (listOut g.lw).length % 2 = 0) (ha : (listOut g.aw).length % 2 = 0)
    (hc : (listOut g.cw).length % 2 = 0) :
    offT g o = o + 6 + (nLA g + (listOut g.cw).length) / 2 := by
  simp only [offT, offC, offA, nLA, nL]; omega

omit [XHost] in
/-- The table's offset as the text computes it: `(r9 - r10) >>> 3`. -/
theorem c5_val (x : CmE) (ar : Bool) (n : Nat) (r : BitVec 64)
    (hr : r = topA x ar + 48#64 + BitVec.ofNat 64 (4 * n)) (hb : 8 * oA x ar + 48 + 4 * n < 2 ^ 64) :
    (r - bA x ar) >>> 3 = BitVec.ofNat 64 ((8 * oA x ar + 48 + 4 * n) / 8) := by
  subst hr
  have e : topA x ar + 48#64 + BitVec.ofNat 64 (4 * n) - bA x ar = BitVec.ofNat 64 (8 * oA x ar + 48 + 4 * n) := by
    show bA x ar + BitVec.ofNat 64 (8 * oA x ar) + 48#64 + BitVec.ofNat 64 (4 * n) - bA x ar = _
    rw [BitVec.add_assoc, BitVec.add_assoc, X86WP.bv_add_sub_cancel_left,
      show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
    congr 1; omega
  rw [e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]

omit [XHost] in
theorem tabOut_getD4 (g : CmG) (j : Nat) (hj : j < 4) :
    (tabOut g).getD j 0#32 = (halves [g.tw.getD 0 0#64, ((g.tw.getD 1 0#64).setWidth 32).setWidth 64]).getD j 0#32 := by
  unfold tabOut
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left (by
    simp only [ConLecheX86.Prove.Env.Halves.length_halves, List.length_cons, List.length_nil]; omega),
    ← List.getD_eq_getElem?_getD]

/-- The table's words 0 and 1 (two 64-bit stores at `r9`, `r9 + 8`): the first four cells of the table. -/
theorem restA_tab4 (x : CmE) (ar : Bool) (g : CmG) (hkd : kindB x = 4) (hT : hasTab x ar = true)
    (hb : nLA g + (listOut g.cw).length + 4 ≤ (outA x ar g).length) (hoF : (outA x ar g).length ≤ (frA x ar).length) :
    ((((restA x ar g (nLA g + (listOut g.cw).length) 0).set 0 (BitVec.extractLsb' 0 32 (g.tw.getD 0 0#64))).set 1
      (BitVec.extractLsb' 32 32 (g.tw.getD 0 0#64))).set 2
      (BitVec.extractLsb' 0 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (g.tw.getD 1 0#64))))).set 3
      (BitVec.extractLsb' 32 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (g.tw.getD 1 0#64)))) =
    restA x ar g (nLA g + (listOut g.cw).length) 4 := by
  have hv : ∀ j, j < 4 → (outA x ar g).getD (nLA g + (listOut g.cw).length + j) 0#32 =
      (halves [g.tw.getD 0 0#64, ((g.tw.getD 1 0#64).setWidth 32).setWidth 64]).getD j 0#32 := fun j hj => by
    rw [outA_getD_tab x ar g hkd hT j, tabOut_getD4 g j hj]
  rw [restA_set _ _ _ _ 0 (by omega) hoF _ (by rw [hv 0 (by omega)]; rfl),
    restA_set _ _ _ _ 1 (by omega) hoF _ (by rw [hv 1 (by omega)]; rfl),
    restA_set _ _ _ _ 2 (by omega) hoF _ (by rw [hv 2 (by omega)]; rfl),
    restA_set _ _ _ _ 3 (by omega) hoF _ (by rw [hv 3 (by omega)]; rfl)]

omit [XHost] in
theorem cells_take_split (a : BitVec 64) (out : List (BitVec 32)) (b j : Nat) (hb : b ≤ out.length) :
    (a ↦₃₂* out.take (b + j)) = ((a ↦₃₂* out.take b) ∗ ((a + BitVec.ofNat 64 (4 * b)) ↦₃₂* (out.drop b).take j)) := by
  rw [List.take_add, X86WP.Heap.WordList.words32_append, List.length_take, Nat.min_eq_left hb]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem ctorse_tab {k : Nat} (hk : XInfixAt code k) (x : CmE) (ar : Bool) (g : CmG) (Rf : SepProp) (ra : Int64)
    (t s : MachineData) (n0 : Nat) (hn0 : n0 ≤ nLA g + cntW g.cw)
    (hb : Base t s) (hfx : Fx x ar g t) (hfit : Fit x ar g s) (hdi : s.regs.rdi = t.regs.rdi)
    (h14 : s.regs.r14 = t.regs.r14) (hkd : kindB x = 4)
    (hr9 : s.regs.r9.toBitVec = topA x ar + 48#64 + BitVec.ofNat 64 (4 * nLA g))
    (hX : s.regs.rdx.toBitVec.toNat = (listOut g.cw).length) (hT : hasTab x ar = true) :
    ExitS (fun a s' => Runs a s' ((cuts x ar g Rf ra t).Tgt (Out x ar Rf ra t) (mu x ar g n0 Cut.ctors)))
      (Kraken.label! "ib_crec_make__ctorse") s
      (Satisfies (((s.regs.r9.toBitVec ↦₃₂* ((outA x ar g).drop (nLA g)).take (listOut g.cw).length) ∗
          ((s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 4#64) ↦₃₂* restA x ar g (nLA g + (listOut g.cw).length) 0)) ∗
        (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
          (((x.S + slotA ar) ↦₆₄ (topA x ar + BitVec.ofNat 64 (8 * szA x ar g))) ∗
            (bA x ar ↦₆₄* (wsA x ar).take (oA x ar)) ∗ (s.regs.rax.toBitVec ↦₆₄* hCt x ar g) ∗
            ((s.regs.rax.toBitVec + 48#64) ↦₃₂* (outA x ar g).take (nLA g)) ∗ EnvRest x.S x.e ar ∗ x.src) ∗ Rf))) := by
  have hfx0 := hfx
  obtain ⟨hargs, hacc, hsrc, hgok⟩ := hfx0
  obtain ⟨hS, harea, hD, hdesc, hroom, htop⟩ := hargs
  unfold SrcOK at hsrc
  obtain ⟨hsD, hdl, hsL, hbL, hind, hrec⟩ := hsrc
  obtain ⟨hsA, hbA, hsC, hbC, htab⟩ := hind hkd
  have hb0 := hb
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hstk, hsi, hrS⟩ := hb0
  have hfit0 := hfit
  obtain ⟨hfit1, hax, hr10, hwH, hwT⟩ := hfit0
  have hoL := outA_length_ind x ar g hkd hbL hbA hbC (fun h => (htab h).2)
  have hoS := outA_len_split x ar g hkd
  have hfL := frA_length x ar
  have hoF : (outA x ar g).length ≤ (frA x ar).length := by omega
  have hcL : (listOut g.cw).length = 2 * ((cntW g.cw + 2) / 2) := listOut_length g.cw hbC
  have hr2 : RdFrom x.src (s.regs.rsi.toBitVec + 48#64) .W64 (dwW x 6) := by
    rw [hsi, hD]; exact (hsD 6 (by omega)).1
  have hr2' := hr2.2
  have hHl : (hCt x ar g).length = 6 := rfl
  have hlenT : (restA x ar g (nLA g + (listOut g.cw).length) 0).length =
      (frA x ar).length - (nLA g + (listOut g.cw).length) := restA_length _ _ _ _ _ (by split at hoS <;> omega) hoF
  have hX4 : s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 4#64 =
      s.regs.rax.toBitVec + 48#64 + BitVec.ofNat 64 (4 * (nLA g + (listOut g.cw).length)) := by
    rw [X86WP.Heap.WordList.ix4_addr0, hX, hr9, ← hax, BitVec.add_assoc (s.regs.rax.toBitVec + 48#64),
      BitVec.ofNat_add_ofNat]
    congr 2; omega
  have hwR2 : WrOK (s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 4#64)
      (4 * (restA x ar g (nLA g + (listOut g.cw).length) 0).length) := by
    rw [hlenT, hX4]
    exact hwT.sub _ _ (by split at hoS <;> omega)
  have hr9' : s.regs.r9.toBitVec = s.regs.rax.toBitVec + 48#64 + BitVec.ofNat 64 (4 * nLA g) := by rw [hr9, hax]
  have hlE : (listOut g.lw).length % 2 = 0 := by rw [listOut_length _ hbL]; omega
  have haE : (listOut g.aw).length % 2 = 0 := by rw [listOut_length _ hbA]; omega
  have hcE : (listOut g.cw).length % 2 = 0 := by omega
  obtain ⟨hsT, hbT⟩ := htab hT
  rw [if_pos hT, tabOut_length g hbT] at hoS
  have hr3 : RdFrom x.src (dwW x 6) .W64 (g.tw.getD 0 0#64) := by
    have := (hsT 0 (by omega)).1; simpa using this
  have hr3' := hr3.2
  have hr4 : RdFrom x.src (dwW x 6 + 8#64) .W32 ((g.tw.getD 1 0#64).setWidth 32) := (hsT 1 (by omega)).2.1
  have hr4' := hr4.2
  have hr5 : RdFrom x.src (dwW x 6 + 4#64) .W32 (((g.tw.getD 0 0#64) >>> 32).setWidth 32) := by
    have := (hsT 0 (by omega)).2.2.1; simpa using this
  have hr5' := hr5.2
  have hw0 : 0 < g.tw.length := by omega
  have hnf := nFld_eq g hw0
  have hbnd : 8 * oA x ar + 48 + 4 * (nLA g + (listOut g.cw).length) < 2 ^ 64 := by
    have := room_bounds x ar hroom; omega
  have hc5 : (s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 4#64 - s.regs.r10.toBitVec) >>> 3 = hdrW x ar g 5 := by
    rw [hdrW5_tab x ar g hT, hr10, c5_val x ar _ _ (by rw [hX4, hax]) hbnd, offT_eq g _ hlE haE hcE]
    congr 1; omega
  have h4 := restA_tab4 x ar g hkd hT (by omega) hoF
  have nz1 : BitVec.setWidth 32 s.regs.rdi.toBitVec ≠ 0#32 := by rw [hdi]; exact area_ne harea (tab_of x ar hT).1
  have nz2 : dwW x 6 ≠ 0#64 := (tab_of x ar hT).2
  have hL4 : 4 ≤ (restA x ar g (nLA g + (listOut g.cw).length) 0).length := by rw [hlenT]; omega
  have F := fun (_ : Unit) => And.intro hb <| And.intro hfx <| And.intro hfit <| And.intro h14 <| And.intro hX4 <|
    And.intro hax <| And.intro hnf <| And.intro hc5 <| And.intro h4 <| And.intro hoS <| And.intro hr9' <|
    And.intro hfit1 <| And.intro hdf <| And.intro hsaved <| And.intro hkept <| And.intro hsi <| And.intro hsp <|
    And.intro hoF <| And.intro hlenT <| And.intro hn0 <| And.intro hkd hcL
  have G := And.intro hHl hL4
  clear hb hfx hfit h14 hX4 hax hnf hc5 h4 hoS hr9' hfit1 hdf hsaved hkept hsi hsp hoF hlenT hn0 hkd hcL hdi hr9 hX
    hacc hgok hS harea hD hdesc hroom htop hsD hdl hsL hbL hind hrec hsA hbA hsC hbC htab hal hstk hr10 hwT hoL hfL
    hHl hlE haE hcE hsT hbT hw0 hbnd hL4
  refine X86WP.Loop.exit_goto_at (ctorse_at hk) (X86WP.Loop.label_head (ctorse_at hk) rfl) rfl ?_
  xstep 4
  · exact absurd (by assumption) nz1
  refine wpS_srcI hr2 (by xent) fun hR2 => ?_
  xstep 3
  · exact absurd (by assumption) nz2
  clear hR2
  xstep 3
  refine wpS_mov (OpRdM.of_rm RdM.reg64) (WrM.mem AddrEq.base_disp
    (X86WP.Heap.MemWr.of_words64_word64 (a := s.regs.rax.toBitVec) (ws := hCt x ar g) (j := 5) (by xent) (by rw [G.1]; decide))
    (hwH.sub 40 8 (by decide))) ?_
  refine wpS_srcI hr3 (by xent) fun hR3 => ?_
  xstep 1
  clear hR3
  xstep 1
  refine wpS_srcI hr4 (by xent) fun hR4 => ?_
  xstep 1
  clear hR4
  xstep 1
  refine wpS_srcI hr5 (by xent) fun hR5 => ?_
  xstep 1
  clear hR5
  xrun hk
  ·
    obtain ⟨hb, hfx, hfit, h14, hX4, hax, hnf, hc5, h4, hoS, hr9', hfit1, hdf, hsaved, hkept, hsi, hsp, hoF, hlenT,
      hn0, hkd, hcL⟩ := F ()
    have hn : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.tw.getD 0 0#64 >>> 32)) == 0#64) = false := by
      assumption
    have hn' : 0 < nFld g := by
      rw [beq_eq_false_iff_ne] at hn
      rw [hnf]
      exact Nat.pos_of_ne_zero (fun h0 => hn (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)))
    xcut .pt
    · exact ⟨hb, hfx, hfit, h14, hT, by rw [hX4, hax], rfl, hnf.symm, by first | omega | (simp; omega)⟩
    · rw [frameM_eq]; simp only [areaM, nLAC, BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
      rw [hc5, hCt_set5 x ar g _ rfl, h4] at hm
      rw [cells_take_split _ _ _ _ (by omega), ← hr9']
      xsep hm
    · simp only [mu, rank, nLAC, BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]; omega
  ·
    obtain ⟨hb, hfx, hfit, h14, hX4, hax, hnf, hc5, h4, hoS, hr9', hfit1, hdf, hsaved, hkept, hsi, hsp, hoF, hlenT,
      hn0, hkd, hcL⟩ := F ()
    have hz : BitVec.setWidth 64 (BitVec.setWidth 32 (g.tw.getD 0 0#64 >>> 32)) = 0#64 := by assumption
    have hz' : nFld g = 0 := by rw [hnf, hz]; rfl
    have hb4 : nLA g + (listOut g.cw).length + 4 = (outA x ar g).length := by
      simp only [rnd2] at hoS; rw [hz'] at hoS; omega
    xend
    refine ret_out (b := nLA g + (listOut g.cw).length) (j := 4) hfx hfit1 hb4 ?_ hdf hsaved hkept hax ?_ hsi ?_
    · dsimp only; rw [hsp]
    · dsimp only; rw [hX4, hax]
    · dsimp only
      simp only [areaM]
      rw [hc5, hCt_set5 x ar g _ rfl, h4] at hm
      rw [cells_take_split _ _ _ _ (by omega), ← hr9', ← hsp]
      xsep hm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem ctorse_notab {k : Nat} (hk : XInfixAt code k) (x : CmE) (ar : Bool) (g : CmG) (Rf : SepProp) (ra : Int64)
    (t s : MachineData) (n0 : Nat) (hn0 : n0 ≤ nLA g + cntW g.cw)
    (hb : Base t s) (hfx : Fx x ar g t) (hfit : Fit x ar g s) (hdi : s.regs.rdi = t.regs.rdi)
    (h14 : s.regs.r14 = t.regs.r14) (hkd : kindB x = 4)
    (hr9 : s.regs.r9.toBitVec = topA x ar + 48#64 + BitVec.ofNat 64 (4 * nLA g))
    (hX : s.regs.rdx.toBitVec.toNat = (listOut g.cw).length) (hT : ¬ hasTab x ar = true) :
    ExitS (fun a s' => Runs a s' ((cuts x ar g Rf ra t).Tgt (Out x ar Rf ra t) (mu x ar g n0 Cut.ctors)))
      (Kraken.label! "ib_crec_make__ctorse") s
      (Satisfies (((s.regs.r9.toBitVec ↦₃₂* ((outA x ar g).drop (nLA g)).take (listOut g.cw).length) ∗
          ((s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 4#64) ↦₃₂* restA x ar g (nLA g + (listOut g.cw).length) 0)) ∗
        (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
          (((x.S + slotA ar) ↦₆₄ (topA x ar + BitVec.ofNat 64 (8 * szA x ar g))) ∗
            (bA x ar ↦₆₄* (wsA x ar).take (oA x ar)) ∗ (s.regs.rax.toBitVec ↦₆₄* hCt x ar g) ∗
            ((s.regs.rax.toBitVec + 48#64) ↦₃₂* (outA x ar g).take (nLA g)) ∗ EnvRest x.S x.e ar ∗ x.src) ∗ Rf))) := by
  have hfx0 := hfx
  obtain ⟨hargs, hacc, hsrc, hgok⟩ := hfx0
  obtain ⟨hS, harea, hD, hdesc, hroom, htop⟩ := hargs
  unfold SrcOK at hsrc
  obtain ⟨hsD, hdl, hsL, hbL, hind, hrec⟩ := hsrc
  obtain ⟨hsA, hbA, hsC, hbC, htab⟩ := hind hkd
  have hb0 := hb
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hstk, hsi, hrS⟩ := hb0
  have hfit0 := hfit
  obtain ⟨hfit1, hax, hr10, hwH, hwT⟩ := hfit0
  have hoL := outA_length_ind x ar g hkd hbL hbA hbC (fun h => (htab h).2)
  have hoS := outA_len_split x ar g hkd
  have hfL := frA_length x ar
  have hoF : (outA x ar g).length ≤ (frA x ar).length := by omega
  have hcL : (listOut g.cw).length = 2 * ((cntW g.cw + 2) / 2) := listOut_length g.cw hbC
  have hr2 : RdFrom x.src (s.regs.rsi.toBitVec + 48#64) .W64 (dwW x 6) := by
    rw [hsi, hD]; exact (hsD 6 (by omega)).1
  have hr2' := hr2.2
  have hHl : (hCt x ar g).length = 6 := rfl
  have hlenT : (restA x ar g (nLA g + (listOut g.cw).length) 0).length =
      (frA x ar).length - (nLA g + (listOut g.cw).length) := restA_length _ _ _ _ _ (by split at hoS <;> omega) hoF
  have hX4 : s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 4#64 =
      s.regs.rax.toBitVec + 48#64 + BitVec.ofNat 64 (4 * (nLA g + (listOut g.cw).length)) := by
    rw [X86WP.Heap.WordList.ix4_addr0, hX, hr9, ← hax, BitVec.add_assoc (s.regs.rax.toBitVec + 48#64),
      BitVec.ofNat_add_ofNat]
    congr 2; omega
  have hwR2 : WrOK (s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 4#64)
      (4 * (restA x ar g (nLA g + (listOut g.cw).length) 0).length) := by
    rw [hlenT, hX4]
    exact hwT.sub _ _ (by split at hoS <;> omega)
  have hr9' : s.regs.r9.toBitVec = s.regs.rax.toBitVec + 48#64 + BitVec.ofNat 64 (4 * nLA g) := by rw [hr9, hax]
  have hlE : (listOut g.lw).length % 2 = 0 := by rw [listOut_length _ hbL]; omega
  have haE : (listOut g.aw).length % 2 = 0 := by rw [listOut_length _ hbA]; omega
  have hcE : (listOut g.cw).length % 2 = 0 := by omega
  rw [if_neg hT] at hoS
  have hbnd : 8 * oA x ar + 48 + 4 * (nLA g + (listOut g.cw).length) < 2 ^ 64 := by
    have := room_bounds x ar hroom; omega
  have F := fun (_ : Unit) => And.intro hfx <| And.intro hX4 <| And.intro hax <| And.intro hoS <| And.intro hr9' <|
    And.intro hfit1 <| And.intro hdf <| And.intro hsaved <| And.intro hkept <| And.intro hsi <| And.intro hsp <|
    And.intro hdi <| And.intro harea <| And.intro hT <| And.intro hkd hcL
  clear hfx hX4 hax hoS hr9' hfit1 hdf hsaved hkept hsi hsp hdi harea hT hkd hcL hb hfit h14 hn0 hr9 hX hacc hgok hS
    hD hdesc hroom htop hsD hdl hsL hbL hind hrec hsA hbA hsC hbC htab hal hstk hr10 hwT hoL hfL hoF hlenT hwR2 hlE
    haE hcE hbnd
  refine X86WP.Loop.exit_goto_at (ctorse_at hk) (X86WP.Loop.label_head (ctorse_at hk) rfl) rfl ?_
  xstep 4
  rotate_left
  refine wpS_srcI hr2 (by xent) fun hR2 => ?_
  xstep 3
  rotate_left
  ·
    exfalso
    obtain ⟨hfx, hX4, hax, hoS, hr9', hfit1, hdf, hsaved, hkept, hsi, hsp, hdi, harea, hT, hkd, hcL⟩ := F ()
    have h1 : (BitVec.setWidth 32 s.regs.rdi.toBitVec == 0#32) = false := by assumption
    have h2 : (dwW x 6 == 0#64) = false := by assumption
    rw [beq_eq_false_iff_ne, hdi] at h1
    rw [beq_eq_false_iff_ne] at h2
    exact hT (tab_intro x ar hkd (area_true harea h1) h2)
  xrun hk
  all_goals
    obtain ⟨hfx, hX4, hax, hoS, hr9', hfit1, hdf, hsaved, hkept, hsi, hsp, hdi, harea, hT, hkd, hcL⟩ := F ()
    xend
    refine ret_out (b := nLA g + (listOut g.cw).length) (j := 0) hfx hfit1 (by omega) ?_ hdf hsaved hkept hax ?_
      hsi ?_
    · dsimp only; rw [hsp]
    · dsimp only; rw [hX4, hax]
    · dsimp only
      simp only [areaM]
      rw [hCt_set5 x ar g 0#64 (hdrW5_no x ar g hT).symm] at hm
      rw [cells_take_split _ _ _ _ (by omega), ← hr9', ← hsp]
      xsep hm

theorem ctorse_tail {k : Nat} (hk : XInfixAt code k) (x : CmE) (ar : Bool) (g : CmG) (Rf : SepProp) (ra : Int64)
    (t s : MachineData) (n0 : Nat) (hn0 : n0 ≤ nLA g + cntW g.cw)
    (hb : Base t s) (hfx : Fx x ar g t) (hfit : Fit x ar g s) (hdi : s.regs.rdi = t.regs.rdi)
    (h14 : s.regs.r14 = t.regs.r14) (hkd : kindB x = 4)
    (hr9 : s.regs.r9.toBitVec = topA x ar + 48#64 + BitVec.ofNat 64 (4 * nLA g))
    (hX : s.regs.rdx.toBitVec.toNat = (listOut g.cw).length) :
    ExitS (fun a s' => Runs a s' ((cuts x ar g Rf ra t).Tgt (Out x ar Rf ra t) (mu x ar g n0 Cut.ctors)))
      (Kraken.label! "ib_crec_make__ctorse") s
      (Satisfies (((s.regs.r9.toBitVec ↦₃₂* ((outA x ar g).drop (nLA g)).take (listOut g.cw).length) ∗
          ((s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 4#64) ↦₃₂* restA x ar g (nLA g + (listOut g.cw).length) 0)) ∗
        (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
          (((x.S + slotA ar) ↦₆₄ (topA x ar + BitVec.ofNat 64 (8 * szA x ar g))) ∗
            (bA x ar ↦₆₄* (wsA x ar).take (oA x ar)) ∗ (s.regs.rax.toBitVec ↦₆₄* hCt x ar g) ∗
            ((s.regs.rax.toBitVec + 48#64) ↦₃₂* (outA x ar g).take (nLA g)) ∗ EnvRest x.S x.e ar ∗ x.src) ∗ Rf))) := by
  by_cases hT : hasTab x ar = true
  · exact ctorse_tab hk x ar g Rf ra t s n0 hn0 hb hfx hfit hdi h14 hkd hr9 hX hT
  · exact ctorse_notab hk x ar g Rf ra t s n0 hn0 hb hfx hfit hdi h14 hkd hr9 hX hT

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The region of the cut `ctors`. -/
theorem r_ctors {k : Nat} (hk : XInfixAt code k) (x : CmE) (ar : Bool) (g : CmG) (Rf : SepProp) (ra : Int64)
    (t : MachineData) : (cuts x ar g Rf ra t).Region (Out x ar Rf ra t) .ctors := by
  xenter hk
  obtain ⟨hb, hfx, hfit, hdi, h14, hkd, hr9, hcx, hr8, hdx⟩ := hpre
  have hfx0 := hfx
  obtain ⟨hargs, hacc, hsrc, hgok⟩ := hfx0
  obtain ⟨hS, harea, hD, hdesc, hroom, htop⟩ := hargs
  unfold SrcOK at hsrc
  obtain ⟨hsD, hdl, hsL, hbL, hind, hrec⟩ := hsrc
  obtain ⟨hsA, hbA, hsC, hbC, htab⟩ := hind hkd
  have hb0 := hb
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hstk, hsi, hrS⟩ := hb0
  have hfit0 := hfit
  obtain ⟨hfit1, hax, hr10, hwH, hwT⟩ := hfit0
  simp only [frameM, areaM] at hmem ⊢
  have hoL := outA_length_ind x ar g hkd hbL hbA hbC (fun h => (htab h).2)
  have hfL := frA_length x ar
  have hoF : (outA x ar g).length ≤ (frA x ar).length := by omega
  have hnLAC : nLA g + (listOut g.cw).length ≤ (outA x ar g).length := nLAC_le x ar g hkd
  have hcL : (listOut g.cw).length = 2 * ((cntW g.cw + 2) / 2) := listOut_length g.cw hbC
  have hlen : (restA x ar g (nLA g) s.regs.rdx.toBitVec.toNat).length = (frA x ar).length - nLA g :=
    restA_length _ _ _ _ _ (by omega) hoF
  have hwR : WrOK s.regs.r9.toBitVec (4 * (restA x ar g (nLA g) s.regs.rdx.toBitVec.toNat).length) := by
    rw [hlen, hr9, ← hax]
    have := hwT.sub (4 * nLA g) (4 * ((frA x ar).length - nLA g)) (by omega)
    rwa [BitVec.add_assoc] at this ⊢
  have hr1 : RdFrom x.src (s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 4#64) .W32
      ((halves g.cw).getD s.regs.rdx.toBitVec.toNat 0#32) := by
    rw [hcx, X86WP.Heap.WordList.ix4_addr0]; exact srcWords_u32 hsC (by omega)
  have hr1' := hr1.2
  have hr2 : RdFrom x.src (s.regs.rsi.toBitVec + 48#64) .W64 (dwW x 6) := by
    rw [hsi, hD]; exact (hsD 6 (by omega)).1
  have hr2' := hr2.2
  have hHl : (hCt x ar g).length = 6 := rfl
  have hc32 : cntW g.cw < 2 ^ 32 := BitVec.isLt _
  have hset : (restA x ar g (nLA g) s.regs.rdx.toBitVec.toNat).set s.regs.rdx.toBitVec.toNat
      ((halves g.cw).getD s.regs.rdx.toBitVec.toNat 0#32) = restA x ar g (nLA g) (s.regs.rdx.toBitVec.toNat + 1) :=
    restA_set _ _ _ _ _ (by omega) hoF _ (by
      rw [outA_getD_ctors x ar g hkd _ (by omega), listOut_getD _ _ hdx hbC])
  refine wpS_srcI hr1 (by xent) fun hR1 => ?_
  xstep 8
  all_goals clear hR1
  all_goals try rw [hset]
  ·
    obtain ⟨hd1, hd2⟩ := ConLecheX86.Prove.Env.InstallCv.rdx_next (a := s.regs.rdx.toBitVec)
      (b := s.regs.r8.toBitVec) (by assumption) hr8 (by omega)
    xcut .ctors
    · exact ⟨hb, hfx, hfit, hdi, h14, hkd, hr9, hcx, hr8, by rw [hd1]; omega⟩
    · rw [frameM_eq]; simp only [areaM]
      rw [hd1]
      xsep hm
    · rw [hd1]; simp only [mu, rank]; omega
  ·
    have hlast := ConLecheX86.Prove.Env.InstallCv.rdx_last (by assumption) hr8 (by omega)
    have hevn := ConLecheX86.Prove.Env.InstallCv.bit_even (by assumption)
    have hX1 : (s.regs.rdx.toBitVec + 1#64).toNat = s.regs.rdx.toBitVec.toNat + 1 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    rw [hX1] at hevn
    have hX : (s.regs.rdx.toBitVec + 1#64).toNat = (listOut g.cw).length := by omega
    rw [show s.regs.rdx.toBitVec.toNat + 1 = (listOut g.cw).length by omega,
      split_r9 x ar g s.regs.r9.toBitVec (s.regs.rdx.toBitVec + 1#64) (nLA g) _ hX hnLAC]
    refine ctorse_tail hk x ar g Rf ra t _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · omega
    · exact hb
    · exact hfx
    · exact hfit
    · exact hdi
    · exact h14
    · exact hkd
    · exact hr9
    · exact hX
  ·
    have hlast := ConLecheX86.Prove.Env.InstallCv.rdx_last (by assumption) hr8 (by omega)
    have hodd := ConLecheX86.Prove.Env.InstallCv.bit_odd (by assumption)
    have hX1 : (s.regs.rdx.toBitVec + 1#64).toNat = s.regs.rdx.toBitVec.toNat + 1 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    rw [hX1] at hodd
    have hlen1 : (restA x ar g (nLA g) (s.regs.rdx.toBitVec.toNat + 1)).length = (frA x ar).length - nLA g :=
      restA_length _ _ _ _ _ (by omega) hoF
    xrun hk stops ["ib_crec_make__ctorse"]
    rw [hX1, restA_set _ _ _ _ _ (by omega) hoF 0#32 (by
      rw [outA_getD_ctors x ar g hkd _ (by omega), hlast, listOut_pad _ (by omega) hbC])]
    have hX2 : (s.regs.rdx.toBitVec + 2#64).toNat = (listOut g.cw).length := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    rw [show s.regs.rdx.toBitVec.toNat + 1 + 1 = (listOut g.cw).length by omega,
      split_r9 x ar g s.regs.r9.toBitVec (s.regs.rdx.toBitVec + 2#64) (nLA g) _ hX2 hnLAC]
    refine ctorse_tail hk x ar g Rf ra t _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · omega
    · exact hb
    · exact hfx
    · exact hfit
    · exact hdi
    · exact h14
    · exact hkd
    · exact hr9
    · exact hX2

namespace RPt
open RRec (getD_app_l getD_app_r getD_take getD_drop)

theorem kind4_of_tab {x : CmE} {ar : Bool} (h : hasTab x ar = true) : kindB x = 4 := by
  simp only [hasTab, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1

theorem tabOut_len (g : CmG) (h : 4 + nFld g ≤ 2 * g.tw.length) :
    (tabOut g).length = 4 + nFld g + (if nFld g % 2 = 1 then 1 else 0) := by
  unfold tabOut
  split <;> simp only [List.length_append, List.length_take, List.length_drop,
    ConLecheX86.Prove.Env.Halves.length_halves, List.length_cons, List.length_nil] <;> omega

theorem outA_ind (x : CmE) (ar : Bool) (g : CmG) (hT : hasTab x ar = true) :
    outA x ar g = listOut g.lw ++ listOut g.aw ++ listOut g.cw ++ tabOut g := by
  simp only [outA, tailOut, if_pos (kind4_of_tab hT), hT, if_true]

theorem outA_len_tab (x : CmE) (ar : Bool) (g : CmG) (hT : hasTab x ar = true) :
    (outA x ar g).length = nLAC g + (tabOut g).length := by
  rw [outA_ind x ar g hT]; simp only [List.length_append, nLAC, nLA, nL]

theorem outA_nLAC (x : CmE) (ar : Bool) (g : CmG) (hT : hasTab x ar = true) (i : Nat) :
    (outA x ar g).getD (nLAC g + i) 0#32 = (tabOut g).getD i 0#32 := by
  rw [outA_ind x ar g hT, getD_app_r _ _ _ _ (by simp only [List.length_append, nLAC, nLA, nL]; omega)]
  congr 1; simp only [List.length_append, nLAC, nLA, nL]; omega

theorem tab_fld (g : CmG) (i : Nat) (hi : i < nFld g) (h : 4 + nFld g ≤ 2 * g.tw.length) :
    (tabOut g).getD (4 + i) 0#32 = (halves g.tw).getD (4 + i) 0#32 := by
  unfold tabOut
  have h4 : (halves [g.tw.getD 0 0#64, ((g.tw.getD 1 0#64).setWidth 32).setWidth 64]).length = 4 := rfl
  have hA : (((halves g.tw).drop 4).take (nFld g)).length = nFld g := by
    simp only [List.length_take, List.length_drop, ConLecheX86.Prove.Env.Halves.length_halves]; omega
  rw [getD_app_l _ _ _ _ (by simp only [List.length_append, h4, hA]; omega),
    getD_app_r _ _ _ _ (by rw [h4]; omega), h4, Nat.add_sub_cancel_left, getD_take _ _ _ _ hi, getD_drop]

theorem tab_pad (g : CmG) (ho : nFld g % 2 = 1) (h : 4 + nFld g ≤ 2 * g.tw.length) :
    (tabOut g).getD (4 + nFld g) 0#32 = 0#32 := by
  unfold tabOut
  have h4 : (halves [g.tw.getD 0 0#64, ((g.tw.getD 1 0#64).setWidth 32).setWidth 64]).length = 4 := rfl
  have hA : (((halves g.tw).drop 4).take (nFld g)).length = nFld g := by
    simp only [List.length_take, List.length_drop, ConLecheX86.Prove.Env.Halves.length_halves]; omega
  have hB : (halves [g.tw.getD 0 0#64, ((g.tw.getD 1 0#64).setWidth 32).setWidth 64] ++
      ((halves g.tw).drop 4).take (nFld g)).length = 4 + nFld g := by
    rw [List.length_append, h4, hA]
  rw [if_pos ho, getD_app_r _ _ _ _ (by rw [hB]; exact Nat.le_refl _), hB, Nat.sub_self]
  rfl

end RPt

open ConLecheX86.Prove.Env.InstallCv (rdx_next rdx_last bit_odd bit_even) in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The region of the cut `pt`. -/
theorem r_pt {k : Nat} (hk : XInfixAt code k) (x : CmE) (ar : Bool) (g : CmG) (Rf : SepProp) (ra : Int64)
    (t : MachineData) : (cuts x ar g Rf ra t).Region (Out x ar Rf ra t) .pt := by
  xenter hk
  obtain ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hT, hr9, hcx, hr8, hdx⟩ := hpre
  have hk4 := RPt.kind4_of_tab hT
  have hsrc := hfx.2.2.1
  have hi := hsrc.2.2.2.2.1 hk4
  have htw := hi.2.2.2.2 hT
  have hO : (outA x ar g).length = 2 * (szA x ar g - 6) :=
    tailOut_length' x ar g (oA x ar) ⟨hsrc.2.2.2.1, fun _ => ⟨hi.2.1, hi.2.2.2.1, fun _ => htw.2⟩,
      fun h6 => absurd h6 (by omega)⟩
  have hOF := RRec.outA_le x ar g hO hfit
  have hOt := RPt.outA_len_tab x ar g hT
  have hTl := RPt.tabOut_len g htw.2
  simp only [frameM, areaM] at hmem ⊢
  have h1 : RdFrom x.src (s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 4#64 + 16#64) .W32
      ((halves g.tw).getD (4 + s.regs.rdx.toBitVec.toNat) 0#32) := by
    have := srcWords_u32 htw.1 (j := 4 + s.regs.rdx.toBitVec.toNat) (by omega)
    rwa [show s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 4#64 + 16#64 =
      dwW x 6 + BitVec.ofNat 64 (4 * (4 + s.regs.rdx.toBitVec.toNat)) by
        rw [hcx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        omega]
  have h1' := h1.2
  have hv : (outA x ar g).getD (nLAC g + (4 + s.regs.rdx.toBitVec.toNat)) 0#32 =
      (halves g.tw).getD (4 + s.regs.rdx.toBitVec.toNat) 0#32 := by
    rw [RPt.outA_nLAC _ _ _ hT, RPt.tab_fld g _ hdx htw.2]
  have hO1 : nLAC g + 4 + nFld g ≤ (outA x ar g).length := by
    rw [hOt, hTl]; split <;> omega
  have hset := RRec.restA_set x ar g (nLAC g) (4 + s.regs.rdx.toBitVec.toNat) _ (by omega) hOF hv
  have hlen := RRec.restA_len x ar g (nLAC g) (4 + s.regs.rdx.toBitVec.toNat) (by omega) hOF
  have hw9 : WrOK s.regs.r9.toBitVec (4 * ((frA x ar).length - nLAC g)) := by
    have := hwT.sub (4 * nLAC g) (4 * ((frA x ar).length - nLAC g)) (by omega)
    rwa [hax, ← hr9] at this
  have hr8' : s.regs.r8.toBitVec.toNat = (nFld g - 1) + 1 := by omega
  have hdx' : s.regs.rdx.toBitVec.toNat < (nFld g - 1) + 1 := by omega
  refine wpS_srcI h1 (by xent) fun hR1 => ?_
  xstep 6
  ·
    have ⟨hd1, hd2⟩ := rdx_next (by assumption) hr8' hdx'
    xcut .pt
    · exact ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hT, hr9, hcx, hr8, by rw [hd1]; omega⟩
    · rw [show s.regs.rdx.toBitVec.toNat + 4 = 4 + s.regs.rdx.toBitVec.toNat by omega, hset] at hm
      simp only [frameM, areaM]
      rw [hd1, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj,
        show 4 + (s.regs.rdx.toBitVec.toNat + 1) = 4 + s.regs.rdx.toBitVec.toNat + 1 by omega]
      xsep hm
    · simp only [mu, rank]; rw [hd1]; omega
  clear hR1
  refine X86WP.Loop.nil_goto_at (pte_at hk) rfl ?_
  xstep 3
  rotate_left
  ·
    rename_i hl _ hodd
    have hl1 := rdx_last hl hr8' hdx'
    have ho := bit_odd hodd
    have hp1 : (s.regs.rdx.toBitVec + 1#64).toNat = nFld g := by rw [hl]; omega
    have hof : nFld g % 2 = 1 := by omega
    have hbj : nLAC g + (4 + nFld g + 1) = (outA x ar g).length := by rw [hOt, hTl, if_pos hof] <;> omega
    have hlt : (s.regs.rdx.toBitVec + 1#64).toNat + 4 < (frA x ar).length - nLAC g := by omega
    have hv2 : (outA x ar g).getD (nLAC g + (4 + nFld g)) 0#32 = 0#32 := by
      rw [RPt.outA_nLAC _ _ _ hT, RPt.tab_pad g hof htw.2]
    have hset2 := RRec.restA_set x ar g (nLAC g) (4 + nFld g) _ (by omega) hOF hv2
    have hrS : RdOK s.regs.rsp.toBitVec 8 := hb.2.2.2.2.2.2.2
    have hd64 : (s.regs.rdx.toBitVec + 1#64).toNat < 2 ^ 32 := by
      rw [hp1]; exact ((halves g.tw).getD 1 0#32).isLt
    have hd1 : (s.regs.rdx.toBitVec + 1#64).toNat = s.regs.rdx.toBitVec.toNat + 1 := by omega
    have F := fun (_ : Unit) => And.intro hb <| And.intro hfx <| And.intro hfit <| And.intro hax <| And.intro hr9 <|
      And.intro hset <| And.intro hp1 <| And.intro hbj <| And.intro hset2 hl1
    have G := And.intro hlen <| And.intro hlt <| And.intro hd1 hd64
    clear hb hfx hfit hax hr9 hset hp1 hbj hset2 hl1 hwH hwT h10 h14 hcx hr8 hdx hk4 hsrc hi htw hO hOF hOt hTl hv
      hO1 hlen hr8' hdx' hl hodd ho hof hlt hv2 hd1 hd64 h1 h1'
    xrun hk
    · obtain ⟨hb, hfx, hfit, hax, hr9, hset, hp1, hbj, hset2, hl1⟩ := F ()
      xend
      refine ret_out (b := nLAC g) (j := 4 + nFld g + 1) hfx hfit hbj
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hb.1]) hb.2.2.1 hb.2.1 hb.2.2.2.1 hax hr9 hb.2.2.2.2.2.2.1 ?_
      rw [show s.regs.rdx.toBitVec.toNat + 4 = 4 + s.regs.rdx.toBitVec.toNat by omega, hset, hp1,
        show 4 + s.regs.rdx.toBitVec.toNat + 1 = 4 + nFld g by omega, show nFld g + 4 = 4 + nFld g by omega,
        hset2] at hm
      rw [hb.1] at hm
      simp only [areaM]
      xsep hm
  ·
    xrun hk
    rotate_left
    · exact hb.2.2.2.2.2.2.2
    rename_i hl _ hevb
    have hl1 := rdx_last hl hr8' hdx'
    have he := bit_even hevb
    have hp1 : (s.regs.rdx.toBitVec + 1#64).toNat = nFld g := by rw [hl]; omega
    have hev : nFld g % 2 = 0 := by omega
    have hbj : nLAC g + (4 + nFld g) = (outA x ar g).length := by rw [hOt, hTl, if_neg (by omega)] <;> omega
    xend
    refine ret_out (b := nLAC g) (j := 4 + nFld g) hfx hfit hbj
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hb.1]) hb.2.2.1 hb.2.1 hb.2.2.2.1 hax hr9 hb.2.2.2.2.2.2.1 ?_
    rw [show s.regs.rdx.toBitVec.toNat + 4 = 4 + s.regs.rdx.toBitVec.toNat by omega, hset,
      show 4 + s.regs.rdx.toBitVec.toNat + 1 = 4 + nFld g by omega] at hm
    rw [hb.1] at hm
    simp only [areaM]
    xsep hm

end ConLecheX86.Prove.F11.Blk.CrecAny
