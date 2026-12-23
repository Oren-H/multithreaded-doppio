import ConLecheX86.Prove.F11.Iota.LvlEqCuts
import ConLecheX86.Prove.F11.Iota.Contracts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F7.Arm

namespace ConLecheX86.Prove.F11.Iota.AnnEq

variable [XHost] (V : KView)

omit [XHost] in
/-- A level-list node lies inside the arena. -/
theorem span_ls {st : Store} (hwf : st.WF) {h : Handle} {l : List Handle} (hv : st.viewLs? h = some l) :
    h + (Node.ls l).words ≤ st.cap := by
  have hn := ConLecheX86.Link.node?_of_viewLs hv
  obtain ⟨ent, hent, hn'⟩ := node?_eq_some hn
  have h1 := hwf.span h ent hent
  have h3 := hwf.top_le
  rw [hn'] at h1
  simp only [Handle] at h1 ⊢
  omega

omit [XHost] in
/-- The name of a constant node decodes. -/
theorem const_dn {st : Store} (hwf : st.WF) {h n us : Handle} (hv : st.viewE? h = some (.const n us)) :
    (st.decodeN n).isSome := by
  have hn := ConLecheX86.Prove.F11.WalkPureAux.node_of_viewE hv
  have hk := hwf.kids_lt hn
  have hd : (st.decodeE h).isSome := hwf.decodes_of_node hn
  rw [ConLecheX86.Link.decodeE_view_lt hv hk] at hd
  simp only [ConLecheX86.Link.opt2_isSome, Bool.and_eq_true] at hd
  exact hd.1

omit [XHost] in
theorem sw64_toNat (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = (BitVec.setWidth 32 w).toNat := by
  have := (BitVec.setWidth 32 w).isLt
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)

omit [XHost] in
/-- A name word the code read equals the H slot it matched. -/
theorem slot_eq {w : BitVec 64} {nm : Nat} {hs : List (BitVec 32)} {j : Nat}
    (hri : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = nm)
    (hq : BitVec.setWidth 32 w = hs.getD j 0#32) : nm = (hs.getD j 0#32).toNat := by
  rw [← hri, sw64_toNat, hq]

omit [XHost] in
/-- A name word the code read differs from the H slot it did not match. -/
theorem slot_ne {w : BitVec 64} {nm : Nat} {hs : List (BitVec 32)} {j : Nat}
    (hri : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = nm)
    (hq : (BitVec.setWidth 32 w == hs.getD j 0#32) = false) : nm ≠ (hs.getD j 0#32).toNat := by
  rw [← hri, sw64_toNat]
  simp only [beq_eq_false_iff_ne, ne_eq] at hq
  intro h; exact hq (BitVec.eq_of_toNat_eq h)

omit [XHost] in
/-- The name matched neither annotation slot. -/
theorem ann_no {nm o t L : Nat} (h1 : nm ≠ o) (h2 : nm ≠ t) : ¬(L = 1 ∧ (nm == o || nm == t) = true) := by
  intro h
  have h' := h.2
  simp only [Bool.or_eq_true, beq_iff_eq] at h'
  exact h'.elim h1 h2

theorem hslot_rd {a : BitVec 64} {N : Nat} (h : RdOK (a + 8192#64) N) {c d : BitVec 64}
    (hcd : c = 8192#64 + d) (hd : d.toNat + 4 ≤ N) : RdOK (a + c) 4 := by
  refine RdOK.within h ?_
  have e : a + c - (a + 8192#64) = d := by
    rw [hcd, ← BitVec.add_assoc]; exact X86WP.bv_add_sub_cancel_left _ _
  rw [e]; exact hd

end ConLecheX86.Prove.F11.Iota.AnnEq
