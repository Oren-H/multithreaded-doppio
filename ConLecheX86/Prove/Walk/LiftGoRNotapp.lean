import ConLecheX86.Prove.Walk.LiftGoEnds
import ConLecheX86.Prove.Walk.LiftGoModel
import X86WP.Mech.Conseq

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.Walk.LiftGo
open ConLecheX86.Prove.Walk

variable [XHost]

/-- **The frame of `lift_go__notapp` as one region again**: the two pushed words below `r + 16` and the rest of
the reservation `dd` (`r` = the stack pointer at the cut, the entry's `rsp - 16`). -/
theorem rNotapp_region2 (r : BitVec 64) {dd : Nat} (h16 : 16 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r + 16#64 - BitVec.ofNat 64 dd) dd =
      memRegion (r + 8#64) 8 ∗ (memRegion r 8 ∗ memRegion (r + 16#64 - BitVec.ofNat 64 dd) (dd - 16)) := by
  rw [top8 (q := r + 16#64) (by lia) hd, show r + 16#64 - 8#64 = r + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [top8 (q := r + 8#64) (D := dd - 8) (by lia) (by lia), show r + 8#64 - 8#64 = r by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  have e : dd - 8 - 8 = dd - 16 := by lia
  have ea : r - BitVec.ofNat 64 (dd - 8 - 8) = r + 16#64 - BitVec.ofNat 64 dd := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  rw [ea, e]

omit [XHost] in
/-- The rest of the grant at `lift_go__proj` (`r` = the cut's `rsp`, the entry's `rsp - 16`): the three cells the
arm pushes, the callees' return slot, the `dd - 48` bytes below it. -/
theorem rProj_split (r : BitVec 64) {dd : Nat} (h48 : 48 ≤ dd) (hd : dd < 2 ^ 64) :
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

omit [XHost] in
theorem rProj_sat_openE {α : Type} {A B F : SepProp} {P : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, P a) ∗ F)) : ∃ a, m ⊨ A ∗ B ∗ (P a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists B, sepConj_sepExists A] at hh
  obtain ⟨a, hh⟩ := hh
  exact ⟨a, h, hh, hk⟩

theorem rProj_wpS_openE {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ B ∗ (P a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, P a) ∗ F))) :=
  fun m hm => let ⟨a, hm'⟩ := rProj_sat_openE hm; h a m hm'

omit [XHost] in
theorem rProj_sat_pure {φ : Prop} {A B C F : SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F)) : φ ∧ m ⊨ A ∗ B ∗ (C ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

theorem rProj_wpS_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) :=
  fun m hm => let ⟨hφ, hm'⟩ := rProj_sat_pure hm; h hφ m hm'

/-- The callee's reservation at the calls of `lift_go__proj` (`rsp` = the entry's `rsp - 40`). -/
theorem rProj_stk {dd : Nat} {r r' : BitVec 64} (h : StackAt dd r) (h48 : 48 ≤ dd) (hd : dd < 2 ^ 64)
    (hr : r' = r - 48#64) : StackAt (dd - 48) r' := by
  subst hr
  have e : r - 48#64 - BitVec.ofNat 64 (dd - 48) = r - BitVec.ofNat 64 dd := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  refine ⟨h.1.within ?_, h.2.within ?_⟩ <;> rw [e, BitVec.sub_self] <;> simp <;> lia

omit [XHost] in
open ConLecheX86.Link in
theorem rProj_view_ext {st st' : Store} (hx : Ext st st') {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    st'.viewE? h = some v := by
  have hn := node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hent⟩ := hn
  have := hx.nodes h ent he
  unfold Store.viewE? Store.node?
  rw [this]; simp [hent]

omit [XHost] in
open ConLecheX86.Link in
theorem rProj_lt32 {st : Store} (hwf : st.WF) {r : Nat} (hd : (st.decodeE r).isSome) : @LT.lt Nat instLTNat r (2 ^ 32) := by
  obtain ⟨v, hv⟩ := view_of_isSome hd
  exact (handle_bounds hwf (node?_of_viewE hv)).2

omit [XHost] in
open ConLecheX86.Link in
theorem rProj_fits {st : Store} (hwf : st.WF) {h sn e : Handle} {i : Nat} (hv : st.viewE? h = some (.proj sn i e)) :
    i < 2 ^ 64 := by
  have hn := node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hent⟩ := hn
  have hf := hwf.fits h ent he
  rw [hent] at hf
  simpa [Node.fits] using hf

omit [XHost] in
/-- The rest of the reservation at `lift_go__out` as the calls of `lift_go__proj` hold it (`r` = the cut's
`rsp`, the entry's `rsp - 16`): the callee's return slot and the `dd - 48` bytes below it. -/
theorem rProj_join (r : BitVec 64) {dd : Nat} (h48 : 48 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r + 16#64 - BitVec.ofNat 64 dd) (dd - 40) =
      memRegion (r - 32#64) 8 ∗ memRegion (r - 32#64 - BitVec.ofNat 64 (dd - 48)) (dd - 48) := by
  have ea : r + 16#64 - BitVec.ofNat 64 dd = r - 24#64 - BitVec.ofNat 64 (dd - 40) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  rw [ea, region_top_split (n := 8) (by lia) (by lia), show r - 24#64 - BitVec.ofNat 64 8 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show dd - 40 - 8 = dd - 48 by lia]

end ConLecheX86.Prove.Walk.LiftGo
