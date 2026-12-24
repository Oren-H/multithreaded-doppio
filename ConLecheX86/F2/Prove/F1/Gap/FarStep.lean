import ConLecheX86.F2.Prove.F1.Gap.FarOK

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech
open ConLecheX86.Model.Renum
open ConLecheX86.Prove.F1 (bytesU)
open ConLecheX86.Prove.F1.Apply (IdImg offIds)
open ConLecheX86.F2.Prove.F1.FarDigits (Canon valFrom)
open ConLecheX86.Hand.Prove.F1.Far (FarImg slots slots_getD slots_set slots_length)

namespace ConLecheX86.F2.Prove.F1.Gap

variable {m r : RenMap} {ids : IdImg} {g : Bool} {cs : Chunks} {F : FarImg} {fs : Fars} {κ i p : Nat} {own : Bool}

/-- What `ps_id`'s contract says of the answer `p` for the number `i`. -/
structure Ans (m r : RenMap) (ids : IdImg) (fs : Fars) (κ : Nat) (own : Bool) (i p : Nat) : Prop where
  stands : Stands (renAt m κ) (renAt r κ) i p
  own : own = true → Own (farAt fs κ) i p ∨ ids.cap ≤ p

/-- A number up to the counter is its own place. -/
theorem ans_turn (h : FarOK m r ids false cs F fs) (h1 : 1 ≤ κ) (h3 : κ ≤ 3) (hi : i ≤ cntAt ids κ) : Ans m r ids fs κ own i i := by
  obtain ⟨rfl, -, hfs⟩ := h.off rfl
  have hb : (farAt fs κ).bound = cntAt ids κ + 1 := by
    have : κ = 1 ∨ κ = 2 ∨ κ = 3 := by omega
    rcases this with rfl | rfl | rfl <;> (rw [hfs]; rfl)
  exact ⟨rfl, fun _ => .inl ⟨.inl (by omega), (place_near (by omega)).symm⟩⟩

/-- An operand from the counter on: nothing is bound to it, nor to the counter. -/
theorem ans_turn_free (h : FarOK m r ids false cs F fs) (h1 : 1 ≤ κ) (h3 : κ ≤ 3) (hi : cntAt ids κ ≤ i) : Ans m r ids fs κ false i (cntAt ids κ) := by
  obtain ⟨rfl, hn, -⟩ := h.off rfl
  exact ⟨(hn κ h1 h3 _ (Nat.le_refl _)).trans (hn κ h1 h3 i hi).symm, fun e => nomatch e⟩

/-! ## The first gap -/

theorem FarOK.off_ids (h : FarOK m r ids false cs F fs) (hcap : ids.cap + ids.xl ≤ 2 ^ 32) : FarOK m r (offIds ids) false cs F fs :=
  ⟨h.placed, h.off, (fun e => nomatch e), h.count, fun κ h1 h3 => Nat.le_trans (h.le κ h1 h3) (Nat.le_add_right _ _), hcap, by
    obtain ⟨e, n, he, hl, hm, hk, hr⟩ := h.size
    exact ⟨e, n, he, hl, hm, hk, hr.imp_right fun ⟨h1, h2, _⟩ => ⟨h1, h2, fun e => nomatch e⟩⟩, h.ent⟩

/-- The bounds from the first gap on: the counters, or the maps' length for all three. -/
def gapFars (bN bL bE : Nat) : Fars := ⟨⟨bN, []⟩, ⟨bL, []⟩, ⟨bE, []⟩⟩

/-- **THE FIRST GAP**: the three bounds are taken at once. -/
theorem gap (h : FarOK m r ids false cs F fs) {bN bL bE : Nat} (hN : ids.nn ≤ bN ∧ bN ≤ ids.cap) (hL : ids.nl ≤ bL ∧ bL ≤ ids.cap) (hE : ids.ne ≤ bE ∧ bE ≤ ids.cap)
    (h0 : F.mask = 0#64 → bN = ids.cap ∧ bL = ids.cap ∧ bE = ids.cap) :
    FarOK m r ids true cs (F.setBounds (BitVec.ofNat 64 bN) (BitVec.ofNat 64 bL) (BitVec.ofNat 64 bE)) (gapFars bN bL bE) := by
  obtain ⟨rfl, hn, hfs⟩ := h.off rfl
  have h123 : ∀ {κ : Nat}, 1 ≤ κ → κ ≤ 3 → κ = 1 ∨ κ = 2 ∨ κ = 3 := fun a b => by omega
  have hsame : ∀ κ, (farAt (gapFars bN bL bE) κ).seen = (farAt fs κ).seen := fun κ => by
    rw [hfs]; unfold farAt gapFars turnFars
    split; · rfl
    split; · rfl
    split <;> rfl
  have hz : ∀ κ, (farAt fs κ).seen = [] := fun κ => by
    rw [← hsame]; unfold farAt gapFars
    split; · rfl
    split; · rfl
    split <;> rfl
  refine ⟨⟨.gap bN fun i hi => hn 1 (by omega) (by omega) i (Nat.le_trans hN.1 hi), .gap bL fun i hi => hn 2 (by omega) (by omega) i (Nat.le_trans hL.1 hi),
      .gap bE fun i hi => hn 3 (by omega) (by omega) i (Nat.le_trans hE.1 hi)⟩, (fun e => nomatch e), fun _ κ h1 h3 => ?_, fun κ h1 h3 => ?_, h.le, h.cap, ?_, h.ent⟩
  · rcases h123 h1 h3 with rfl | rfl | rfl
    · exact ⟨rfl, hN.2⟩
    · exact ⟨rfl, hL.2⟩
    · exact ⟨rfl, hE.2⟩
  · rw [hsame]; exact h.count κ h1 h3
  · obtain ⟨e, n, he, hl, hm, hk, hr⟩ := h.size
    refine ⟨e, n, he, hl, hm, ⟨hk.tab, hk.cnt, fun s κ i v hs => ?_, fun κ i hi => ?_⟩, ?_⟩
    · have := (hk.sound s κ i v hs).1
      rw [hz] at this; exact absurd this List.not_mem_nil
    · rw [hsame, hz] at hi; exact absurd hi List.not_mem_nil
    · refine hr.imp_right fun ⟨e0, n0, _⟩ => ⟨e0, n0, fun _ κ h1 h3 => ?_⟩
      obtain ⟨a, b, c⟩ := h0 (by rw [hm, e0])
      rcases h123 h1 h3 with rfl | rfl | rfl
      · exact a
      · exact b
      · exact c

/-! ## Behind a gap -/

/-- Below the kind's bound a number is its own place. -/
theorem ans_near (h : FarOK m r ids true cs F fs) (h1 : 1 ≤ κ) (h3 : κ ≤ 3) (hi : i < (farAt fs κ).bound) : Ans m r ids fs κ own i i := by
  have hp := (placedAt h.placed h1 h3).get i
  rw [place_near hi] at hp
  exact ⟨hp, fun _ => .inl ⟨.inl hi, (place_near hi).symm⟩⟩

/-- The list has the number: its entry's word is its place. -/
theorem ans_hit (h : FarOK m r ids g cs F fs) (h1 : 1 ≤ κ) (h3 : κ ≤ 3) {s v : Nat} (hs : 2 * s + 1 < F.ws.length)
    (hd : dec cs (F.ws.getD (2 * s) 0#64) (F.ws.getD (2 * s + 1) 0#64) = some ((κ, i), v)) : Ans m r ids fs κ own i v := by
  obtain ⟨e, n, -, -, -, hk, -⟩ := h.size
  have hp := placedAt h.placed h1 h3
  obtain ⟨h4, rfl⟩ := hk.found hp.far (by rw [slots_getD hs]; exact hd)
  exact ⟨hp.get i, fun _ => .inl ⟨.inr h4, rfl⟩⟩

/-- The first free place, as the text computes it. -/
theorem free_word (h : FarOK m r ids true cs F fs) (h1 : 1 ≤ κ) (h3 : κ ≤ 3) : (F.bound κ + F.count κ).toNat = (farAt fs κ).bound + (farAt fs κ).seen.length := by
  obtain ⟨h4, h5⟩ := h.on rfl κ h1 h3
  have := h.cap
  rw [h4, h.count κ h1 h3, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The look came to an empty slot and nothing is written: an operand, or an own number whose place would lie at or above the maps' length. -/
theorem ans_free (h : FarOK m r ids g cs F fs) (h1 : 1 ≤ κ) (h3 : κ ≤ 3) (hF : (farAt fs κ).bound ≤ i) {e d : Nat} (he : F.ws.length = 2 * 2 ^ e)
    (hp : Path hm (2 ^ e) (slots (dec cs) F.ws) (κ, i) d) (h0 : (slots (dec cs) F.ws).getD (slotAt hm (2 ^ e) (κ, i) d) none = none)
    (hc : own = true → ids.cap ≤ (farAt fs κ).bound + (farAt fs κ).seen.length) : Ans m r ids fs κ own i ((farAt fs κ).bound + (farAt fs κ).seen.length) := by
  obtain ⟨e', n, -, hl, -, hk, -⟩ := h.size
  have hee : 2 ^ e' = 2 ^ e := by omega
  rw [hee] at hk
  have hn := hk.unseen hp h0
  have hq := (placedAt h.placed h1 h3).get i
  rw [place_new hF hn] at hq
  exact ⟨hq, fun e => .inr (hc e)⟩

/-- The kind's far numbers with one more. -/
def seeFar (fs : Fars) (κ i : Nat) : Fars :=
  { names := if κ = 1 then { fs.names with seen := fs.names.seen ++ [i] } else fs.names
    levels := if κ = 2 then { fs.levels with seen := fs.levels.seen ++ [i] } else fs.levels
    exprs := if κ = 3 then { fs.exprs with seen := fs.exprs.seen ++ [i] } else fs.exprs }

theorem farAt_seeFar (h1 : 1 ≤ κ) (h3 : κ ≤ 3) : farAt (seeFar fs κ i) = seeAt (farAt fs) κ i := by
  funext κ'
  have : κ = 1 ∨ κ = 2 ∨ κ = 3 := by omega
  rcases this with rfl | rfl | rfl <;> (unfold farAt seeFar seeAt; by_cases h1 : κ' = 1 <;> by_cases h2 : κ' = 2 <;> by_cases h3 : κ' = 3 <;> simp_all)

/-- **THE LINE'S OWN NUMBER, SEEN FOR THE FIRST TIME**: its entry is written into the empty slot, the room goes down, the kind's count up. -/
theorem ans_put (h : FarOK m r ids true cs F fs) (h1 : 1 ≤ κ) (h3 : κ ≤ 3) (hF : (farAt fs κ).bound ≤ i) {e d : Nat} (he : F.ws.length = 2 * 2 ^ e)
    (hp : Path hm (2 ^ e) (slots (dec cs) F.ws) (κ, i) d) (h0 : (slots (dec cs) F.ws).getD (slotAt hm (2 ^ e) (κ, i) d) none = none)
    (hc : (farAt fs κ).bound + (farAt fs κ).seen.length < ids.cap) (hr : F.room ≠ 0#64) {v w : BitVec 64}
    (hd : dec cs v w = some ((κ, i), (farAt fs κ).bound + (farAt fs κ).seen.length)) (hw : EntOK cs v w) :
    FarOK m r ids true cs (F.put κ (slotAt hm (2 ^ e) (κ, i) d) v w) (seeFar fs κ i) ∧
      Ans m r ids (seeFar fs κ i) κ own i ((farAt fs κ).bound + (farAt fs κ).seen.length) := by
  obtain ⟨e', n, he28, hl, hmk, hk, hroom⟩ := h.size
  have hee : 2 ^ e' = 2 ^ e := by omega
  have hP := placedAt h.placed h1 h3
  have hN := hP.nodup
  rw [hee] at hk
  have hn := hk.unseen hp h0
  have h123 : κ = 1 ∨ κ = 2 ∨ κ = 3 := by omega
  have hslt : slotAt hm (2 ^ e) (κ, i) d < 2 ^ e := slotAt_lt hk.tab.pos
  have hfs := farAt_seeFar (fs := fs) (i := i) h1 h3
  have hself : farAt (seeFar fs κ i) κ = { farAt fs κ with seen := (farAt fs κ).seen ++ [i] } := by rw [hfs]; unfold seeAt; rw [ite_eq_left rfl]
  have hother : ∀ κ', κ' ≠ κ → farAt (seeFar fs κ i) κ' = farAt fs κ' := fun κ' hne => by rw [hfs]; unfold seeAt; rw [ite_eq_right hne]
  have hplaced : PlacedMap (seeFar fs κ i) m r := by
    rcases h123 with rfl | rfl | rfl
    · exact ⟨h.placed.names.see hF hn, h.placed.levels, h.placed.exprs⟩
    · exact ⟨h.placed.names, h.placed.levels.see hF hn, h.placed.exprs⟩
    · exact ⟨h.placed.names, h.placed.levels, h.placed.exprs.see hF hn⟩
  have hcap := h.cap
  refine ⟨⟨hplaced, (fun e => nomatch e), fun _ κ' h1' h3' => ?_, fun κ' h1' h3' => ?_, h.le, h.cap, ?_, fun s hs => ?_⟩, ?_, fun _ => .inl ⟨?_, ?_⟩⟩
  ·
    have hb : (F.put κ (slotAt hm (2 ^ e) (κ, i) d) v w).bound κ' = F.bound κ' := rfl
    rw [hb]
    by_cases hx : κ' = κ
    · subst hx; rw [hself]
      refine ⟨(h.on rfl κ' h1 h3).1, ?_⟩
      show (farAt fs κ').bound + ((farAt fs κ').seen ++ [i]).length ≤ ids.cap
      rw [List.length_append, List.length_singleton]; omega
    · rw [hother κ' hx]; exact h.on rfl κ' h1' h3'
  ·
    by_cases hx : κ' = κ
    · subst hx; rw [hself]
      have hcnt := h.count κ' h1 h3
      show _ = BitVec.ofNat 64 ((farAt fs κ').seen ++ [i]).length
      rw [List.length_append, List.length_singleton, BitVec.ofNat_add, ← hcnt]
      rcases h123 with rfl | rfl | rfl <;> rfl
    · rw [hother κ' hx, ← h.count κ' h1' h3']
      have h123' : κ' = 1 ∨ κ' = 2 ∨ κ' = 3 := by omega
      rcases h123 with rfl | rfl | rfl <;> rcases h123' with rfl | rfl | rfl <;> first | rfl | exact absurd rfl hx
  ·
    refine ⟨e', n + 1, he28, ?_, hmk, ?_, ?_⟩
    · show ((F.ws.set _ v).set _ w).length = _
      rw [List.length_set, List.length_set]; exact hl
    · rw [hee]
      show ListOK hm (2 ^ e) (slots (dec cs) ((F.ws.set (2 * slotAt hm (2 ^ e) (κ, i) d) v).set (2 * slotAt hm (2 ^ e) (κ, i) d + 1) w)) _ _
      rw [slots_set v w (by omega), hd, hfs]
      exact hk.see hp h0
    · rcases hroom with hroom | ⟨e0, n0, hb⟩
      · refine .inl ?_
        show (F.room - 1#64).toNat + (n + 1) < 2 ^ e'
        have : F.room.toNat ≠ 0 := fun e => hr (BitVec.eq_of_toNat_eq e)
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      · exact absurd (hb rfl κ h1 h3) (by omega)
  ·
    have hs' : 2 * s + 1 < F.ws.length := by
      have : ((F.ws.set (2 * slotAt hm (2 ^ e) (κ, i) d) v).set (2 * slotAt hm (2 ^ e) (κ, i) d + 1) w).length = F.ws.length := by rw [List.length_set, List.length_set]
      exact Nat.lt_of_lt_of_eq hs this
    show EntOK cs (((F.ws.set (2 * slotAt hm (2 ^ e) (κ, i) d) v).set (2 * slotAt hm (2 ^ e) (κ, i) d + 1) w).getD (2 * s) 0#64)
      (((F.ws.set (2 * slotAt hm (2 ^ e) (κ, i) d) v).set (2 * slotAt hm (2 ^ e) (κ, i) d + 1) w).getD (2 * s + 1) 0#64)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
    by_cases hx : s = slotAt hm (2 ^ e) (κ, i) d
    · subst hx
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega), ite_eq_left rfl, ite_eq_left (by omega)]
      exact hw
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have := h.ent s hs'
      simpa only [List.getD_eq_getElem?_getD] using this
  · have hq := hP.get i
    rw [place_new hF hn] at hq
    exact hq
  · rw [hself]; exact .last
  · rw [hself]; exact (place_last hF hn).symm

end ConLecheX86.F2.Prove.F1.Gap
