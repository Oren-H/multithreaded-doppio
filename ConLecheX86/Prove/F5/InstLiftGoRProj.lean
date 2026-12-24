import ConLecheX86.Prove.F5.InstLiftGoRBvar

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F5.InstLift.Go

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift

/-! ## Helpers -/

macro "projR_af" : tactic => `(tactic| (repeat (first | exact il_af_base _ | refine il_af_cons ?_)))

/-- The rest of the grant at `inst_lift_go__proj` (`r` = the cut's `rsp`, the entry's `rsp - 16`): the three
cells the arm pushes, the callee's return slot, the `dd - 48` bytes below it. -/
theorem projR_split (r : BitVec 64) {dd : Nat} (h48 : 48 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r + 16#64 - BitVec.ofNat 64 dd) (dd - 16) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ memRegion (r - 32#64 - BitVec.ofNat 64 (dd - 48)) (dd - 48)))) := by
  have ea : r + 16#64 - BitVec.ofNat 64 dd = r - BitVec.ofNat 64 (dd - 16) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  rw [ea, region_top_split (n := 8) (by lia) (by lia), show r - BitVec.ofNat 64 8 = r - 8#64 from rfl,
    region_top_split (r := r - 8#64) (n := 8) (by lia) (by lia), show r - 8#64 - 8#64 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    region_top_split (r := r - 16#64) (n := 8) (by lia) (by lia), show r - 16#64 - 8#64 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    region_top_split (r := r - 24#64) (n := 8) (by lia) (by lia), show r - 24#64 - 8#64 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show dd - 16 - 8 - 8 - 8 - 8 = dd - 48 by lia]

/-- The rest of the reservation at `inst_lift_go__out` as the calls of the arm hold it (`r` = the cut's `rsp`,
the entry's `rsp - 16`): the callee's return slot and the `dd - 48` bytes below it. -/
theorem projR_join (r : BitVec 64) {dd : Nat} (h48 : 48 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r + 16#64 - BitVec.ofNat 64 dd) (dd - 40) =
      memRegion (r - 32#64) 8 ∗ memRegion (r - 32#64 - BitVec.ofNat 64 (dd - 48)) (dd - 48) := by
  have ea : r + 16#64 - BitVec.ofNat 64 dd = r - 24#64 - BitVec.ofNat 64 (dd - 40) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  rw [ea, region_top_split (n := 8) (by lia) (by lia), show r - 24#64 - BitVec.ofNat 64 8 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show dd - 40 - 8 = dd - 48 by lia]

open ConLecheX86.Link in
/-- A viewed node is viewed in every larger store. -/
theorem projR_view_ext {st st' : Store} (hx : Ext st st') {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : st'.viewE? h = some v := by
  have hn := node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hent⟩ := hn
  have := hx.nodes h ent he
  unfold Store.viewE? Store.node?
  rw [this]; simp [hent]

open ConLecheX86.Link in
/-- A projection's field index fits in a word. -/
theorem projR_fits {st : Store} (hwf : st.WF) {h sn e : Handle} {i : Nat}
    (hv : st.viewE? h = some (.proj sn i e)) : i < 2 ^ 64 := by
  have hn := node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hent⟩ := hn
  have hf := hwf.fits h ent he
  rw [hent] at hf
  simpa [Node.fits] using hf

variable [XHost]

/-- The callee's reservation at the calls of the arm (`rsp` = the entry's `rsp - 40`). -/
theorem projR_stk {dd : Nat} {r r' : BitVec 64} (h : StackAt dd r) (h48 : 48 ≤ dd) (hd : dd < 2 ^ 64)
    (hr : r' = r - 48#64) : StackAt (dd - 48) r' := by
  subst hr
  have e : r - 48#64 - BitVec.ofNat 64 (dd - 48) = r - BitVec.ofNat 64 dd := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  refine ⟨h.1.within ?_, h.2.within ?_⟩ <;> rw [e, BitVec.sub_self] <;> simp <;> lia

end ConLecheX86.Prove.F5.InstLift.Go
