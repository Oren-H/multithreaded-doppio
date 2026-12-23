import ConLecheX86.Prove.F9.LpCuts
import ConLecheX86.Prove.F9.LpFacts
import ConLecheX86.Prove.F0.GiveUp

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk

namespace ConLecheX86.Prove.F9.Lp

variable [XHost]

omit [XHost] in
/-- The three words pushed below `r` and the area below them are the area up to `r`. -/
theorem frame3_merge {lo r : BitVec 64} (hlo : lo.toNat + 24 ≤ r.toNat) (a b : BitVec 64) :
    ((r - 8#64) ↦₆₄ a) ∗ ((r - 16#64) ↦₆₄ b) ∗ memRegion (r - 24#64) 8 ∗
      memRegion lo ((r - 24#64).toNat - lo.toNat) ⊢ memRegion lo (r.toNat - lo.toNat) := by
  have hr := r.isLt
  have e24 : (r - 24#64).toNat = r.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [memRegion_split_below (n := 24) hlo, e24]
  have s1 := memRegion_split (r - 24#64) 8 16 (by omega)
  have s2 := memRegion_split (r - 24#64 + BitVec.ofNat 64 8) 8 8 (by omega)
  have e1 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by bv_omega
  have e2 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by bv_omega
  have e0 : r - BitVec.ofNat 64 24 = r - 24#64 := rfl
  rw [e1, e2] at s2
  rw [e1, s2] at s1
  rw [e0, s1]
  have p1 := pointsTo64_memRegion (r - 8#64) a
  have p2 := pointsTo64_memRegion (r - 16#64) b
  refine SepProp.entails_trans
    (SepProp.sepConj_mono p1 (SepProp.sepConj_mono p2 (SepProp.entails_refl _))) ?_
  xent

/-! ## The tag tests -/

omit [XHost] in
theorem tag_of {st : Store} {ws : List (BitVec 64)} (har : ArenaOK st ws) {h : Handle} {v : Node}
    (hv : st.node? h = some v) {k : Nat} (hk : k < 256)
    (ht : BitVec.setWidth 8 (ws.getD h 0#64) = BitVec.ofNat 8 k) : tagOf v = k :=
  tag_eq ((ConLecheX86.Prove.F10.B3.rd_tag har hv).symm.trans ht) hk

end ConLecheX86.Prove.F9.Lp

namespace ConLecheX86.Prove.F9.Lp

variable [XHost]

end ConLecheX86.Prove.F9.Lp

namespace ConLecheX86.Prove.F9.Lp

/-- A parameter's name handle is below the node (`decodeL`'s `below`). -/
theorem param_lt {st : Store} (hwf : st.WF) {h n : Handle} (hv : st.node? h = some (.l (.param n))) : n < h := by
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hv
  have hd := hwf.decodes h ent hent
  rw [hev] at hd
  simp only [Store.Decodes] at hd
  have hvl : st.viewL? h = some (.param n) := by simp [Store.viewL?, hv]
  rw [Store.decodeL.eq_def, hvl] at hd
  by_cases hc : n < h
  · exact hc
  · simp [below, hc] at hd

/-- The cutoff: `hasLP` clear answers `true`. -/
theorem cut_ans {st : Store} {P : List Handle} {ans : Handle → Option Bool} (hspec : LpSpec st P ans) {h : Handle}
    {v : Node} (hv : st.node? h = some v) (hkd : LpKind v) (hlp : st.hasLP h = false) : ans h = some true := by
  rw [hspec h v hv hkd, hlp]; rfl

/-- The leaves (`bvar`, `natLit`, `strLit`, `zero`) answer `true`. -/
theorem leaf_ans {st : Store} {P : List Handle} {ans : Handle → Option Bool} (hspec : LpSpec st P ans) {h : Handle}
    {v : Node} (hv : st.node? h = some v) (hkd : LpKind v) {k : Nat} (ht : tagOf v = k)
    (hk : k = 1 ∨ k = 9 ∨ k = 10 ∨ k = 16) : ans h = some true := by
  rw [hspec h v hv hkd]
  split
  · subst ht
    rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp_all [tagOf, stepA]
  · rfl

end ConLecheX86.Prove.F9.Lp
