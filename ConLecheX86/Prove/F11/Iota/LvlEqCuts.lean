import ConLecheX86.Prove.F11.Iota.LvlEqC
import ConLecheX86.Prove.F11.Iota.Code
import X86WP.Loop.Tactic
import ConLecheX86.Prove.Store.WordsSub

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F7.Arm

namespace ConLecheX86.Prove.F11.Iota

/-! ## Store facts -/

theorem sort_kid {st : Store} (hwf : st.WF) {h u : Handle} (hv : st.viewE? h = some (.sort u)) :
    (st.decodeL u).isSome := by
  have hn := ConLecheX86.Prove.F11.WalkPureAux.node_of_viewE hv
  have hk := hwf.kids_lt hn
  have hd : (st.decodeE h).isSome := hwf.decodes_of_node hn
  rw [ConLecheX86.Link.decodeE_view_lt hv hk] at hd
  simpa using hd

theorem const_kid {st : Store} (hwf : st.WF) {h n us : Handle} (hv : st.viewE? h = some (.const n us)) :
    (st.viewLs? us).isSome ∧ @LT.lt Nat instLTNat n h ∧ @LT.lt Nat instLTNat us h := by
  have hn := ConLecheX86.Prove.F11.WalkPureAux.node_of_viewE hv
  have hk := hwf.kids_lt hn
  have hd : (st.decodeE h).isSome := hwf.decodes_of_node hn
  rw [ConLecheX86.Link.decodeE_view_lt hv hk] at hd
  simp only [ConLecheX86.Link.opt2_isSome, Bool.and_eq_true] at hd
  have hk' : ∀ c ∈ [n, us], c < h := hk
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hk'
  refine ⟨?_, hk'.1, hk'.2⟩
  have h2 := hd.2
  cases hl : st.viewLs? us with
  | some _ => rfl
  | none =>
    exfalso
    have e : st.decodeLs us = none := by delta Store.decodeLs; rw [hl]
    rw [e] at h2; exact absurd h2 (by decide)

theorem proj_kid {st : Store} (hwf : st.WF) {h sn i e : Handle} (hv : st.viewE? h = some (.proj sn i e)) :
    @LT.lt Nat instLTNat sn h := by
  have hn := ConLecheX86.Prove.F11.WalkPureAux.node_of_viewE hv
  have hk : ∀ c ∈ [sn, e], c < h := hwf.kids_lt hn
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hk
  exact hk.1

end ConLecheX86.Prove.F11.Iota

namespace ConLecheX86.Prove.F11.Iota.LvlEq

variable [XHost] (V : KView)

/-! ## The cut table -/

omit [XHost] in
/-- The function's three frame words at the top of the stack area. -/
theorem split24 {lo T : BitVec 64} (h : lo.toNat + 24 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion (T - 24#64) 8 ∗ memRegion lo ((T - 24#64).toNat - lo.toNat) := by
  have hT := T.isLt
  have split8 : ∀ {r : BitVec 64}, lo.toNat + 8 ≤ r.toNat →
      memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
    intro r h
    rw [memRegion_split_below (n := 8) h]
    have e : (r - 8#64).toNat = r.toNat - 8 := by
      have := r.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    rw [e]
  have e8 : (T - 8#64).toNat = T.toNat - 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e16 : (T - 16#64).toNat = T.toNat - 16 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e1 : T - 8#64 - 8#64 = T - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : T - 16#64 - 8#64 = T - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [split8 (by lia), split8 (r := T - 8#64) (by lia), e1, split8 (r := T - 16#64) (by lia), e2]

omit [XHost] in
theorem tagNe {X : BitVec 32} {c : Nat} (hX : X = BitVec.ofNat 32 c) (d : Nat)
    (hcd : c ≠ d ∧ c < 2 ^ 32 ∧ d < 2 ^ 32 := by decide) : X ≠ BitVec.ofNat 32 d := by
  rw [hX]; intro he
  have := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat] at this
  lia

omit [XHost] in
theorem proj_i {st : Store} (hwf : st.WF) {h sn i e : Handle} (hv : st.viewE? h = some (.proj sn i e)) :
    i < 2 ^ 64 := by
  obtain ⟨ent, hent, hn⟩ := node?_eq_some (ConLecheX86.Prove.F11.WalkPureAux.node_of_viewE hv)
  have hf := hwf.fits h ent hent
  rw [hn] at hf
  simpa [Node.fits] using hf

end ConLecheX86.Prove.F11.Iota.LvlEq
