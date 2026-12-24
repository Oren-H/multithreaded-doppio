import ConLecheX86.Prove.F11.G4.P3Seeds

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P3
open ConLecheX86.Prove.F11.G4.P3.ClassSeeds
open ConLecheX86.Prove.F11.G4.P3.ClassesNfsProof (wpS_exP wpS_callA am_bind_ok allLive_ext ro_HsRO)

variable [XHost] (T : TierI)

/-! ## The seeds made, one more -/

omit [XHost] in
theorem seedsMade_append (k : BitVec 64) (v : List (NestKey × Nat)) (ds : List (BitVec 64)) (sd : NestKey × Nat)
    (dA : BitVec 64) (hl : ds.length = v.length) :
    SeedsMade (k) (v ++ [sd]) (ds ++ [dA]) =
      (SeedsMade k v ds ∗ KeyMade (k + BitVec.ofNat 64 (24 * v.length)) sd dA) := by
  induction v generalizing k ds with
  | nil =>
    match ds, hl with
    | [], _ => simp [SeedsMade, emp_sepConj, sepConj_emp]
  | cons s v ih =>
    match ds, hl with
    | d :: ds, hl =>
      simp only [List.cons_append, SeedsMade, List.length_cons]
      rw [ih (k + 24#64) ds (by simpa using hl), sepConj_assoc]
      congr 3
      rw [BitVec.add_assoc]; congr 1
      rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, BitVec.ofNat_add_ofNat]; congr 1; lia

omit [XHost] in
theorem join_toNat (a b : BitVec 32) : (b ++ a).toNat = b.toNat * 2 ^ 32 + a.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt a.isLt, Nat.shiftLeft_eq]

omit [XHost] in
theorem lo32_join (a b : BitVec 32) : BitVec.setWidth 32 (b ++ a) = a := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  rw [BitVec.toNat_setWidth, join_toNat]
  lia

omit [XHost] in
theorem hi32_join (a b : BitVec 32) : BitVec.setWidth 32 ((b ++ a) >>> 32) = b := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, join_toNat, Nat.shiftRight_eq_div_pow]
  lia

omit [XHost] in
/-- **The KEY complete**: the five fields and the list of `ds2`. -/
theorem key_made (k dA : BitVec 64) (M : TargetMajor) (ws : List (BitVec 32)) (hi : M.ind < 2 ^ 32)
    (hl : M.lvls < 2 ^ 32) (hn : M.nPc < 2 ^ 32) (hw : ws.length = M.nPc) :
    KeyPart k M dA ∗ IbList dA ws ⊢
      KeyMade k ((⟨M.ind, M.lvls, ws.map BitVec.toNat⟩ : NestKey), M.nPc) dA := by
  unfold KeyPart KeyMade
  refine Entails.sepExists_right [BitVec.ofNat 32 M.lvls ++ BitVec.ofNat 32 M.ind, dA,
    BitVec.ofNat 32 M.nPc ++ BitVec.ofNat 32 M.nPc] ?_
  rw [pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp,
    pointsTo64_halves k, pointsTo64_halves (k + 8#64 + 8#64), BitVec.extractLsb'_append_eq_right,
    BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]
  have e1 : k + 8#64 + 8#64 = k + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : k + 16#64 + 4#64 = k + 20#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2]
  refine SepProp.entails_trans ?_ (SepProp.pure_intro ⟨rfl, ?_, ?_, rfl, ?_, ?_⟩)
  · refine SepProp.entails_trans ?_ (sepConj_mono_right
      (Entails.sepExists_right ws (SepProp.pure_intro rfl)))
    xent
  · show (BitVec.setWidth 32 (BitVec.ofNat 32 M.lvls ++ BitVec.ofNat 32 M.ind)).toNat = M.ind
    rw [lo32_join, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
  · show (BitVec.setWidth 32 ((BitVec.ofNat 32 M.lvls ++ BitVec.ofNat 32 M.ind) >>> 32)).toNat = M.lvls
    rw [hi32_join, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  · show (BitVec.setWidth 32 (BitVec.ofNat 32 M.nPc ++ BitVec.ofNat 32 M.nPc)).toNat = (ws.map BitVec.toNat).length
    rw [lo32_join, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, List.length_map, hw]
  · show (BitVec.setWidth 32 ((BitVec.ofNat 32 M.nPc ++ BitVec.ofNat 32 M.nPc) >>> 32)).toNat = M.nPc
    rw [hi32_join, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

omit [XHost] in
theorem ibList_snoc (a : BitVec 64) (ws : List (BitVec 32)) (z : BitVec 32) :
    IbList a (ws ++ [z]) = (IbList a ws ∗ ((a + BitVec.ofNat 64 (4 * ws.length)) ↦₃₂ z)) := by
  show X86WP.Heap.pointsToWords32 a (ws ++ [z]) = _
  rw [X86WP.Heap.WordList.words32_append, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil,
    sepConj_emp]

/-- **A 4-byte cell, any** in a `wpS` goal. -/
theorem wpS_four {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {A : BitVec 64} (hP : P ⊢ memRegion A 4 ∗ F)
    (h : ∀ v : BitVec 32, wpS p Q E s (SepProp.Satisfies ((A ↦₃₂ v) ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have h1 := Satisfies.mono hP hm
  rw [memRegion_four, sepExists_sepConj_left] at h1
  obtain ⟨hh, hP1, hk⟩ := h1
  obtain ⟨v, hv⟩ := holds_sepExists_iff.1 hP1
  exact h v m ⟨hh, hv, hk⟩

/-- **A consequence on the memory** of a `wpS` goal. -/
theorem wpS_ent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (hP : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  fun m hm => h m (Satisfies.mono hP hm)

omit [XHost] in
theorem ult_false {r : BitVec 64} {n : Nat} (hn : n < 2 ^ 32)
    (h : r.ult (BitVec.setWidth 64 (BitVec.ofNat 32 n)) = false) : n ≤ r.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by lia)] at h
  lia

omit [XHost] in
theorem ult_true {r : BitVec 64} {n : Nat} (hn : n < 2 ^ 32)
    (h : r.ult (BitVec.setWidth 64 (BitVec.ofNat 32 n)) = true) : r.toNat < n := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by lia)] at h
  lia

omit [XHost] in
theorem zext32 (X : BitVec 64) (h : X.toNat < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.setWidth 32 X)).toNat = X.toNat := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by lia)]

omit [XHost] in
theorem trunc32 (X : BitVec 64) (h : X.toNat < 2 ^ 32) : (BitVec.setWidth 32 X).toNat = X.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]

omit [XHost] in
theorem lsLen_ext' {st st' : Store} (hx : st.Ext st') {h : Handle} (hs : (st.lsLen? h).isSome) :
    (st'.lsLen? h).isSome := by
  unfold Store.lsLen? at hs ⊢
  cases hv : st.viewLs? h with
  | none => rw [hv] at hs; simp at hs
  | some v => rw [hx.viewLs? hv]; rfl

omit [XHost] in
theorem keyLive_ext {st st' : Store} (hx : st.Ext st') {key : NestKey}
    (h : ConLecheX86.Prove.F11.NestN.KeyLive st key) : ConLecheX86.Prove.F11.NestN.KeyLive st' key := by
  obtain ⟨⟨v, hv⟩, hl, hd⟩ := h
  exact ⟨⟨v, ConLecheX86.Prove.F11.G4.P3.ClassesNfsProof.node?_ext hx hv⟩, lsLen_ext' hx hl,
    fun d hd' => LiveE.ext hx (hd d hd')⟩

omit [XHost] in
theorem zext_toNat (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]

theorem fv_intro {mA : BitVec 64} {mws : List (BitVec 64)} {ds holes : List Handle}
    (hφ : mws.length = 5 ∧ mws.getD 0 0#64 = 1#64 ∧ (mws.getD 2 0#64).toNat = ds.length ∧
      (mws.getD 4 0#64).toNat = holes.length ∧ RdOK mA 40) :
    HsRO (mws.getD 1 0#64) ds ∗ HsRO (mws.getD 3 0#64) holes ⊢ fvRest mA mws (.keyMap ds holes) :=
  SepProp.pure_intro hφ

omit [XHost] in
/-- The memory of `ib_class_seeds__ds` at the KEY's end, regrouped for the class loop head: the class (its words
and `ds`, opened by `wpS_tseed`) closed and joined to the classes before, the KEY made; the list's empty rest and
the room's bytes after the list join the gap chain (`gaps_close`). -/
theorem seeded_ent {F1 F2 F3 F4 F5 F6 F7 F8 F9 X11 X12 F13 F14 F15 F16 F17 X18 X19 F20 SG F22 F23 G9 G16 SG' :
      SepProp}
    (h1 : F9 ∗ X11 ∗ X12 ⊢ G9) (h2 : F16 ∗ F17 ⊢ G16) (h3 : X18 ∗ X19 ∗ SG ⊢ SG') :
    (F1 ∗ F2 ∗ F3 ∗ F4 ∗ F5 ∗ F6 ∗ F7 ∗ F8 ∗ F9 ∗ X11 ∗ X12 ∗ F13 ∗ F14 ∗ F15 ∗ F16 ∗ F17 ∗ X18 ∗ X19 ∗ F20 ∗
      SG ∗ F22 ∗ F23) ⊢
    (F1 ∗ F2 ∗ F3 ∗ F4 ∗ F5 ∗ F6 ∗ F7 ∗ F8 ∗ G9 ∗ F13 ∗ F14 ∗ F15 ∗ G16 ∗ F20 ∗ SG' ∗ F22 ∗ F23) := by
  refine SepProp.entails_trans (Entails.of_eq (by ac_rfl : _ = (F1 ∗ F2 ∗ F3 ∗ F4 ∗ F5 ∗ F6 ∗ F7 ∗ F8 ∗
    (F9 ∗ X11 ∗ X12) ∗ F13 ∗ F14 ∗ F15 ∗ (F16 ∗ F17) ∗ F20 ∗ (X18 ∗ X19 ∗ SG) ∗ F22 ∗ F23))) ?_
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono h1 (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono h2 (sepConj_mono_right (sepConj_mono_left
    h3))))))))))))))

omit [XHost] in
theorem junk3 (A r1 r2 r3 : BitVec 64) (h1 : A.toNat ≤ r1.toNat) (h2 : r1.toNat ≤ r2.toNat)
    (h3 : r2.toNat ≤ r3.toNat) :
    memRegion A (r3.toNat - A.toNat) =
      memRegion A (r1.toNat - A.toNat) ∗ memRegion r1 (r2.toNat - r1.toNat) ∗ memRegion r2 (r3.toNat - r2.toNat) := by
  have l1 := r1.isLt
  have l2 := r2.isLt
  have l3 := r3.isLt
  have e1 : A + BitVec.ofNat 64 (r1.toNat - A.toNat) = r1 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e2 : r1 + BitVec.ofNat 64 (r2.toNat - r1.toNat) = r2 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [show r3.toNat - A.toNat = (r1.toNat - A.toNat) + ((r2.toNat - r1.toNat) + (r3.toNat - r2.toNat)) by lia,
    memRegion_split A _ _ (by lia), e1, memRegion_split r1 _ _ (by lia), e2]

end ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof
