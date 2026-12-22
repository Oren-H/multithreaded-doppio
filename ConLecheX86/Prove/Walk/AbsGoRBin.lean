import ConLecheX86.Prove.Walk.AbsGoEnds
import ConLecheX86.Prove.Walk.AbsGoModel
import X86WP.Mech.Conseq

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.Prove.Walk

variable [XHost]

omit [XHost] in
/-- A decoding handle of a well-formed store is below `2^32`. -/
theorem rbin_lt32 {st : Store} (hwf : st.WF) {x : Handle} (hs : (st.decodeE x).isSome) : x < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := view_of_isSome hs
  exact (handle_bounds hwf (ConLecheX86.Link.node?_of_viewE hv)).2

omit [XHost] in
/-- A viewed handle lies below the store's top. -/
theorem rbin_top {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    h < st.top := by
  obtain ⟨ent, hent, -⟩ := node?_eq_some (ConLecheX86.Link.node?_of_viewE hv)
  exact lt_top_of_nodes hwf hent

omit [XHost] in
/-- The rest of the reservation below the five pushed words (at `r` = the entry's `rsp - 40`): the callee's return
slot and the callee's reservation `dd - 48`. -/
theorem rbin_split (r : BitVec 64) {dd : Nat} (h48 : 48 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r + 40#64 - BitVec.ofNat 64 dd) (dd - 40) =
      memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 (dd - 48)) (dd - 48) := by
  have e : r + 40#64 - BitVec.ofNat 64 dd = r - BitVec.ofNat 64 (dd - 40) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := r.isLt
    omega
  rw [e, region_top_split (n := 8) (by omega) (by omega)]
  rw [show dd - 40 - 8 = dd - 48 by omega]

/-- The callee's stack at a call from the entry's `rsp - 40`: the reservation `dd - 48` below its return slot. -/
theorem rbin_stk {dd : Nat} {r q : BitVec 64} (h : StackAt dd r) (hq : q = r - 48#64) (h48 : 48 ≤ dd)
    (hd : dd < 2 ^ 64) : StackAt (dd - 48) q := by
  subst hq
  have e : ((r - 48#64 - BitVec.ofNat 64 (dd - 48)) - (r - BitVec.ofNat 64 dd)).toNat = 0 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := r.isLt
    omega
  exact ⟨h.1.within (by rw [e]; omega), h.2.within (by rw [e]; omega)⟩

theorem rbin_openE {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ B ∗ (P a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, P a) ∗ F))) := by
  intro m hm
  obtain ⟨h0, hh, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists B, sepConj_sepExists A] at hh
  obtain ⟨a, hh⟩ := hh
  exact h a m ⟨h0, hh, hk⟩

theorem rbin_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) := by
  intro m hm
  obtain ⟨h0, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact h hh.1 m ⟨h0, hh.2, hk⟩

omit [XHost] in
/-- The cursor test `leaq 1(%rbp), %rsi; cmpq $65535, %rsi; jae ..` not taken: `c + 1 < satLbr`. -/
theorem rbin_c1 {r : BitVec 64} {c : Nat} (hr : r.toNat = c) (hc : c < satLbr)
    (h : BitVec.ult (r + 1#64) 65535#64 = true) : c + 1 < satLbr := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat] at h
  unfold satLbr at *
  omega

/-- The rest of the reservation below the two words of `abs_go__miss` (at `r` = the entry's `rsp - 40`): the three
cells the arm pushes, the callee's return slot and the callee's reservation `dd - 48`. -/
theorem rbin_split16 (r : BitVec 64) {dd : Nat} (h48 : 48 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r + 40#64 - BitVec.ofNat 64 dd) (dd - 16) =
      memRegion (r + 16#64) 8 ∗ (memRegion (r + 8#64) 8 ∗ (memRegion r 8 ∗ (memRegion (r - 8#64) 8 ∗
        memRegion (r - 8#64 - BitVec.ofNat 64 (dd - 48)) (dd - 48)))) := by
  have e : r + 40#64 - BitVec.ofNat 64 dd = r + 24#64 - BitVec.ofNat 64 (dd - 16) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := r.isLt
    omega
  rw [e, top8 (q := r + 24#64) (by omega) (by omega), show r + 24#64 - 8#64 = r + 16#64 by bv_omega]
  rw [top8 (q := r + 16#64) (D := dd - 16 - 8) (by omega) (by omega), show r + 16#64 - 8#64 = r + 8#64 by bv_omega]
  rw [top8 (q := r + 8#64) (D := dd - 16 - 8 - 8) (by omega) (by omega), show r + 8#64 - 8#64 = r by bv_omega]
  rw [top8 (q := r) (D := dd - 16 - 8 - 8 - 8) (by omega) (by omega)]
  rw [show dd - 16 - 8 - 8 - 8 - 8 = dd - 48 by omega]

omit [XHost] in
/-- The text's F_FVAR test (`testl $256` on the low half of a header word) is bit 8 of the word. -/
theorem rbin_bit (w : BitVec 64) : (BitVec.setWidth 32 w &&& 256#32 = 0#32) ↔ fld w 8 1 = 0 := by
  have hb : fld w 8 1 = if w.getLsbD 8 then 1 else 0 := by
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    simp only [fld, Nat.pow_one]
    rcases Nat.mod_two_eq_zero_or_one (w.toNat / 2 ^ 8) with h | h <;> simp [h]
  have e : (256#32 : BitVec 32) = BitVec.twoPow 32 8 := by decide
  rw [hb, e]
  constructor
  · intro h
    have := congrArg (fun v => v.getLsbD 8) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_twoPow, BitVec.getLsbD_zero] at this
    simp at this
    simp [this]
  · intro h
    have h8 : w.getLsbD 8 = false := by
      cases hw : w.getLsbD 8 <;> simp_all
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_twoPow, BitVec.getLsbD_zero]
    by_cases hi8 : 8 = i
    · subst hi8; rw [h8]; simp
    · simp [hi8]

end ConLecheX86.Prove.Walk.AbsGo
