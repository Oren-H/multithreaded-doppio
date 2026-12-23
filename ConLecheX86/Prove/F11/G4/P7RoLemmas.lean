import ConLecheX86.Prove.F11.G4.P7Spec
import ConLecheX86.Prove.F11.G4.P6RO
import ConLecheX86.Prove.F11.G4.P1Lists
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F9.Halves
import ConLecheX86.Prove.Store.StoreLemmas
import X86WP.Heap.Lend

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P7.RulesOf

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P7
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)
open ConLecheX86.Prove.F9.Pin (halves halves_cons halves_length unpack64_split)
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdFits)

/-! ## Words as u32 halves, read-only -/

/-- A read-only 64-bit cell is its two u32 halves. -/
theorem pts64RO_halves (a w : BitVec 64) :
    (a ↦₆₄ᵣ w) = (a ↦₃₂ᵣ w.extractLsb' 0 32) ∗ ((a + 4#64) ↦₃₂ᵣ w.extractLsb' 32 32) := by
  rw [pointsTo64RO_eq_pointsToBytesRO, unpack64_split, pointsToBytesRO_append, pointsTo32RO_eq_pointsToBytesRO,
    pointsTo32RO_eq_pointsToBytesRO, unpack32_length]

/-- **A read-only word list is its u32 halves.** -/
theorem words64RO_halves (a : BitVec 64) (ws : List (BitVec 64)) : (a ↦₆₄ᵣ* ws) = (a ↦₃₂ᵣ* halves ws) := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih =>
    rw [pointsToWords64RO_cons, halves_cons, pointsToWords32RO_cons, pointsToWords32RO_cons, pts64RO_halves, ih,
      ConLecheX86.Prove.F9.Pin.add4_add4, sepConj_assoc]

theorem words32RO_append (a : BitVec 64) (xs ys : List (BitVec 32)) :
    (a ↦₃₂ᵣ* (xs ++ ys)) = (a ↦₃₂ᵣ* xs) ∗ ((a + BitVec.ofNat 64 (4 * xs.length)) ↦₃₂ᵣ* ys) := by
  induction xs generalizing a with
  | nil => simp [pointsToWords32RO_nil]
  | cons x xs ih =>
    rw [List.cons_append, pointsToWords32RO_cons, pointsToWords32RO_cons, ih, sepConj_assoc]
    have e : a + 4#64 + BitVec.ofNat 64 (4 * xs.length) = a + BitVec.ofNat 64 (4 * (x :: xs).length) := by
      simp only [List.length_cons]; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega
    rw [e]

theorem words64RO_append (a : BitVec 64) (xs ys : List (BitVec 64)) :
    (a ↦₆₄ᵣ* (xs ++ ys)) = (a ↦₆₄ᵣ* xs) ∗ ((a + BitVec.ofNat 64 (8 * xs.length)) ↦₆₄ᵣ* ys) := by
  induction xs generalizing a with
  | nil => simp [pointsToWords64RO_nil]
  | cons x xs ih =>
    rw [List.cons_append, pointsToWords64RO_cons, pointsToWords64RO_cons, ih, sepConj_assoc]
    have e : a + 8#64 + BitVec.ofNat 64 (8 * xs.length) = a + BitVec.ofNat 64 (8 * (x :: xs).length) := by
      simp only [List.length_cons]; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega
    rw [e]

theorem halves_getElem_even (ws : List (BitVec 64)) (o : Nat) (h : 2 * o < (halves ws).length) :
    (halves ws)[2 * o] = (ws.getD o 0#64).extractLsb' 0 32 := by
  induction ws generalizing o with
  | nil => simp at h
  | cons w ws ih =>
    rcases o with _ | o
    · simp [halves_cons]
    · have e : 2 * (o + 1) = 2 * o + 2 := by omega
      simp only [halves_cons, e, List.getElem_cons_succ, List.getD_cons_succ]
      exact ih o (by simp only [halves_length, halves_cons, List.length_cons] at h ⊢; omega)

theorem halves_getElem_odd (ws : List (BitVec 64)) (o : Nat) (h : 2 * o + 1 < (halves ws).length) :
    (halves ws)[2 * o + 1] = (ws.getD o 0#64).extractLsb' 32 32 := by
  induction ws generalizing o with
  | nil => simp at h
  | cons w ws ih =>
    rcases o with _ | o
    · simp [halves_cons]
    · have e : 2 * (o + 1) + 1 = 2 * o + 1 + 2 := by omega
      simp only [halves_cons, e, List.getElem_cons_succ, List.getD_cons_succ]
      exact ih o (by simp only [halves_length, halves_cons, List.length_cons] at h ⊢; omega)

/-- Cell `i` of the halves is `u32At ws i` (KCallees' reading of a counted list). -/
theorem halves_u32At (ws : List (BitVec 64)) (i : Nat) (h : i < (halves ws).length) :
    (halves ws)[i] = u32At ws i := by
  unfold u32At
  split
  · rename_i he
    have e : i = 2 * (i / 2) := by omega
    have := halves_getElem_even ws (i / 2) (by omega)
    rw [show (halves ws)[i] = (halves ws)[2 * (i / 2)] from by congr 1] at *
    rw [this]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth]
  · rename_i he
    have e : i = 2 * (i / 2) + 1 := by omega
    have := halves_getElem_odd ws (i / 2) (by omega)
    rw [show (halves ws)[i] = (halves ws)[2 * (i / 2) + 1] from by congr 1] at *
    rw [this]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]

/-! ## A counted level list lent out of the chunks -/

theorem roPlain_ROCells : ∀ R : RO, ROPlain (ROCells R)
  | [] => ROPlain.emp
  | c :: R => (ROPlain.pointsToWords64RO c.1 c.2).sepConj (roPlain_ROCells R)

theorem ROCells_mem : ∀ {R : RO} {c : BitVec 64 × List (BitVec 64)}, c ∈ R →
    ∃ J, ROCells R = ((c.1 ↦₆₄ᵣ* c.2) ∗ J)
  | d :: R, c, hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨ROCells R, rfl⟩
    · obtain ⟨J, hJ⟩ := ROCells_mem hc
      exact ⟨(d.1 ↦₆₄ᵣ* d.2) ∗ J, by rw [ROCells, hJ, sepConj_left_comm]⟩

theorem ROAcc_mem [XHost] : ∀ {R : RO} {c : BitVec 64 × List (BitVec 64)}, ROAcc R → c ∈ R →
    RdOK c.1 (8 * c.2.length)
  | d :: R, c, ⟨hd, hR⟩, hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hd
    · exact ROAcc_mem hR hc

/-- The counted list's cells, from the u32 halves of its words. -/
theorem lps_cells [XHost] {L : BitVec 64} {lps : List Handle} {lw : List (BitVec 64)} (hat : LpsAt lps lw)
    (hrd : RdOK L (4 * (lps.length + 1))) :
    (L ↦₆₄ᵣ* lw) ⊢ LpsRO L lps ∗ ((L + BitVec.ofNat 64 (4 * (lps.length + 1))) ↦₃₂ᵣ* (halves lw).drop (lps.length + 1)) := by
  obtain ⟨hlen, h0, hj⟩ := hat
  have hHl : lps.length + 1 ≤ (halves lw).length := by rw [halves_length]; omega
  have h0' : (halves lw)[0]'(by omega) = BitVec.ofNat 32 lps.length := by
    rw [halves_u32At lw 0 (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h0 ▸ (u32At lw 0).isLt)]
  have hlt : lps.length < 2 ^ 32 := h0 ▸ (u32At lw 0).isLt
  have htk : (halves lw).take (lps.length + 1) =
      BitVec.ofNat 32 lps.length :: ((halves lw).drop 1).take lps.length := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_cons, List.length_drop]; omega
    · intro i h1 h2
      rcases i with _ | i
      · simp only [List.getElem_take, List.getElem_cons_zero]; exact h0'
      · simp only [List.getElem_take, List.getElem_cons_succ, List.getElem_drop]
        congr 1; omega
  have hsp : (L ↦₆₄ᵣ* lw) = (L ↦₃₂ᵣ* (halves lw).take (lps.length + 1)) ∗
      ((L + BitVec.ofNat 64 (4 * (lps.length + 1))) ↦₃₂ᵣ* (halves lw).drop (lps.length + 1)) := by
    rw [words64RO_halves]
    conv => lhs; rw [← List.take_append_drop (lps.length + 1) (halves lw)]
    rw [words32RO_append, List.length_take, Nat.min_eq_left hHl]
  rw [hsp, htk]
  refine sepConj_mono_left ?_
  refine entails_trans ?_ (sepExists_intro (P := fun vs : List (BitVec 32) =>
    ⌜vs.map BitVec.toNat = lps ∧ lps.length < 2 ^ 32 ∧ RdOK L (4 * (lps.length + 1))⌝ ∗
      (L ↦₃₂ᵣ* (BitVec.ofNat 32 lps.length :: vs))) (((halves lw).drop 1).take lps.length))
  rw [pure_sepConj_of_true]
  · exact entails_refl _
  refine ⟨?_, hlt, hrd⟩
  apply List.ext_getElem
  · simp only [List.length_map, List.length_take, List.length_drop]; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
    rw [halves_u32At lw (1 + i) (by simp only [List.length_map, List.length_take, List.length_drop] at h1; omega)]
    rw [show 1 + i = i + 1 by omega]
    exact hj i h2

/-- **Lend a counted level list out of the chunks** (a state): `LpsRO L lps` beside the chunks, whole. -/
theorem sat_lps_lend [XHost] {m : Mem 64} {R : RO} {L : BitVec 64} {lps : List Handle} {F : SepProp}
    (hin : LpsIn R L lps) (hacc : ROAcc R) (h : m ⊨ ROCells R ∗ F) : m ⊨ LpsRO L lps ∗ (ROCells R ∗ F) := by
  obtain ⟨lw, ⟨c, hc, o, hL, ho, hrec⟩, hat⟩ := hin
  obtain ⟨J, hJ⟩ := ROCells_mem hc
  have hrd0 := ROAcc_mem hacc hc
  have hrd : RdOK L (4 * (lps.length + 1)) := by
    rw [hL]; refine hrd0.sub (8 * o) _ ?_
    have := hat.1; omega
  have hsplit : c.2 = c.2.take o ++ (lw ++ (c.2.drop o).drop lw.length) := by
    conv => lhs; rw [← List.take_append_drop o c.2, ← List.take_append_drop lw.length (c.2.drop o)]
    rw [← hrec]
  have hto : (c.2.take o).length = o := by rw [List.length_take]; omega
  have e1 : (c.1 ↦₆₄ᵣ* c.2) ⊢ (L ↦₆₄ᵣ* lw) ∗ ((c.1 ↦₆₄ᵣ* c.2.take o) ∗
      ((L + BitVec.ofNat 64 (8 * lw.length)) ↦₆₄ᵣ* (c.2.drop o).drop lw.length)) := by
    conv => lhs; rw [hsplit]
    rw [words64RO_append, words64RO_append, hto, ← hL]
    exact Entails.of_eq (by ac_rfl)
  have h2 := Satisfies.mono (sepConj_mono_left (Lend.dup (roPlain_ROCells R))) h
  rw [sepConj_assoc] at h2
  have h3 := Satisfies.mono (sepConj_mono_left (by rw [hJ]; exact sepConj_mono_left (entails_trans e1
    (sepConj_mono_left (lps_cells hat hrd))))) h2
  rw [sepConj_assoc, sepConj_assoc, sepConj_assoc] at h3
  exact h3.drop_mid.drop_mid.drop_mid

/-! ## The G's eight words as single cells; copies of the G's parts -/

theorem words8 (a : BitVec 64) (gw : List (BitVec 64)) (h : gw.length = 8) :
    (a ↦₆₄ᵣ* gw) = ((a ↦₆₄ᵣ gw.getD 0 0#64) ∗ ((a + 8#64) ↦₆₄ᵣ gw.getD 1 0#64) ∗
      ((a + 16#64) ↦₆₄ᵣ gw.getD 2 0#64) ∗ ((a + 24#64) ↦₆₄ᵣ gw.getD 3 0#64) ∗
      ((a + 32#64) ↦₆₄ᵣ gw.getD 4 0#64) ∗ ((a + 40#64) ↦₆₄ᵣ gw.getD 5 0#64) ∗
      ((a + 48#64) ↦₆₄ᵣ gw.getD 6 0#64) ∗ ((a + 56#64) ↦₆₄ᵣ gw.getD 7 0#64)) := by
  match gw, h with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _ =>
    simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp, List.getD_cons_zero,
      List.getD_cons_succ, BitVec.add_assoc]
    rfl

/-- **A read-only part held twice**: a part `Q` of `P` made of read-only cells lies beside the whole `P`. -/
theorem dup_part {P Q J : SepProp} (hQ : ROPlain Q) (he : P ⊢ Q ∗ J) : P ⊢ Q ∗ P := by
  intro h hh
  obtain ⟨hq, hj, hd, rfl, hqq, -⟩ := he h hh
  obtain ⟨hro, hmap⟩ := hQ hq hqq
  refine ⟨hq, hq.union hj, ⟨fun a => ?_, fun a => Or.inl (congrFun hmap a)⟩, ?_, hqq, hh⟩
  · cases e : hq.phys a with
    | none => exact Or.inl rfl
    | some c =>
      obtain ⟨b, rfl⟩ := hro a _ e
      exact Or.inr (Or.inr ⟨b, rfl, Lend.union_phys_left e⟩)
  · rw [← Heap.union_assoc, Lend.union_self]

/-- The pure facts of a G. -/
def GFacts [XHost] (a : BitVec 64) (g : ClassGen) (q : GGhost) : Prop :=
  GOK g q.gw ∧ RdOK a 64 ∧ q.rd.slots = g.slots ∧ RdFits q.rd q.Ps ∧ RdOK (gRD q.gw) 24 ∧
    RdOK q.SA (24 * q.rd.slots.length)

/-- **Copies of a G's words and its RD's slot count** (a state), the G staying whole, with the G's pure facts. -/
theorem sat_gro_pin [XHost] {m : Mem 64} {a : BitVec 64} {g : ClassGen} {q : GGhost} {F : SepProp}
    (h : m ⊨ GRO a g q ∗ F) :
    GFacts a g q ∧ m ⊨ (a ↦₆₄ᵣ* q.gw) ∗ ((gRD q.gw ↦₃₂ᵣ BitVec.ofNat 32 q.rd.slots.length) ∗ (GRO a g q ∗ F)) := by
  have hp : GFacts a g q := by
    have h' := h
    simp only [GRO, GROw, sepConj_assoc] at h'
    exact (ConLecheX86.Prove.F11.G4.P1.sat_pure_sepConj.1 h').1
  refine ⟨hp, ?_⟩
  unfold GFacts at hp
  have e : GRO a g q ⊢ ((a ↦₆₄ᵣ* q.gw) ∗ (gRD q.gw ↦₃₂ᵣ BitVec.ofNat 32 q.rd.slots.length)) ∗ GRO a g q := by
    refine dup_part (J := HsRO (gParams q.gw) g.params ∗ msRO (gMS q.gw) g.cls ∗ HsRO (gFormers q.gw) g.formerTys ∗
        (((gRD q.gw + 4#64) ↦₃₂ᵣ BitVec.ofNat 32 g.cls.length) ∗ ((gRD q.gw + 8#64) ↦₆₄ᵣ q.SA) ∗
          ((gRD q.gw + 16#64) ↦₆₄ᵣ q.RC)) ∗ ConLecheX86.Prove.F11.G4T.MinorSlot.slotArrRO q.SA q.rd.slots q.Ps ∗
        CtorsRO (gCtors q.gw) g.ctors ∗ HsRO (gPre q.gw) g.pre)
      ((ROPlain.pointsToWords64RO _ _).sepConj (ROPlain.pointsTo32RO _ _)) ?_
    simp only [GRO, GROw, ConLecheX86.Prove.F11.G4T.MinorSlot.RdRO, ConLecheX86.Prove.F11.G4T.MinorSlot.RdCellsRO]
    rw [pure_sepConj_of_true hp]
    exact Entails.of_eq (by ac_rfl)
  have h2 := Satisfies.mono (sepConj_mono_left e) h
  exact Satisfies.mono (Entails.of_eq (by ac_rfl)) h2

/-! ## A CCT lent out of its CCTL -/

/-- **Lend CCT `j` of a CCTL**: a copy of the CCT beside the CCTL, whole. -/
theorem cctl_lend [XHost] {a : BitVec 64} {xs : List ClassCtor} {j : Nat} (hj : j < xs.length) :
    CctlRO a xs ⊢ CctRO (a + 8#64 + BitVec.ofNat 64 (24 * j)) (xs.getD j default) ∗ CctlRO a xs :=
  dup_part (J := P6.cctlHole a xs j) (P6.roPlain_cctRO _ _) (by rw [P6.cctl_focus hj]; exact entails_refl _)

/-- **A CCT's `CCT_NF` cell** (the high half of word 0) out of a copy of the CCT (the rest of the copy dropped), with
the CCT's words' facts. -/
theorem sat_cct_nf [XHost] {m : Mem 64} {X : BitVec 64} {x : ClassCtor} {F : SepProp}
    (h : m ⊨ CctRO X x ∗ F) : ∃ cw : List (BitVec 64), CctOK x cw ∧ RdOK X 24 ∧
      m ⊨ ((X + 4#64) ↦₃₂ᵣ (cw.getD 0 0#64).extractLsb' 32 32) ∗ F := by
  rw [CctRO, sepExists_sepConj] at h
  obtain ⟨hh, ⟨cw, hp⟩, hk⟩ := h
  have h1 : m ⊨ (⌜CctOK x cw ∧ RdOK X 24 ∧ RdOK (cctKinds cw) (8 * x.kinds.length)⌝ ∗
      ((X ↦₆₄ᵣ* cw) ∗ (cctKinds cw ↦₆₄ᵣ* x.kinds.map kindWord))) ∗ F := ⟨hh, hp, hk⟩
  rw [sepConj_assoc, ConLecheX86.Prove.F11.G4.P1.sat_pure_sepConj] at h1
  obtain ⟨⟨hok, hrd, -⟩, h1⟩ := h1
  refine ⟨cw, hok, hrd, ?_⟩
  obtain ⟨w0, w1, w2, rfl⟩ : ∃ w0 w1 w2 : BitVec 64, cw = [w0, w1, w2] :=
    match cw, hok.len with
    | [w0, w1, w2], _ => ⟨w0, w1, w2, rfl⟩
  rw [pointsToWords64RO_cons, pts64RO_halves] at h1
  have h2 : m ⊨ ((X + 4#64) ↦₃₂ᵣ w0.extractLsb' 32 32) ∗
      (((X ↦₃₂ᵣ w0.extractLsb' 0 32) ∗ ((X + 8#64) ↦₆₄ᵣ* [w1, w2]) ∗
        (cctKinds [w0, w1, w2] ↦₆₄ᵣ* x.kinds.map kindWord)) ∗ F) :=
    Satisfies.mono (Entails.of_eq (by ac_rfl)) h1
  exact h2.drop_mid

/-! ## The model, one constructor at a time -/

end ConLecheX86.Prove.F11.G4.P7.RulesOf
