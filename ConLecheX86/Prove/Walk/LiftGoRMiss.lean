import ConLecheX86.Prove.Walk.LiftGoEnds
import ConLecheX86.Prove.Walk.LiftGoModel
import ConLecheX86.Prove.Store.WordsSub

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.Walk.LiftGo
open ConLecheX86.Prove.Walk

variable [XHost]

omit [XHost] in
theorem rBvar_sat_openE {α : Type} {A B F : SepProp} {P : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, P a) ∗ F)) : ∃ a, m ⊨ A ∗ B ∗ (P a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists B, sepConj_sepExists A] at hh
  obtain ⟨a, hh⟩ := hh
  exact ⟨a, h, hh, hk⟩

theorem rBvar_openE {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ B ∗ (P a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, P a) ∗ F))) :=
  fun m hm => let ⟨a, hm'⟩ := rBvar_sat_openE hm; h a m hm'

omit [XHost] in
theorem rBvar_sat_pure {φ : Prop} {A B C F : SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F)) : φ ∧ m ⊨ A ∗ B ∗ (C ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

theorem rBvar_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) :=
  fun m hm => let ⟨hφ, hm'⟩ := rBvar_sat_pure hm; h hφ m hm'

/-! ## `lift_go__miss` -/

omit [XHost] in
/-- Every tag is below 256. -/
theorem rMiss_tag_lt (v : NodeE) : tagOf (.e v) < 256 := by
  cases v <;> simp [tagOf]

omit [XHost] in
theorem rMiss_tag_eq {v : NodeE} {n : Nat} (hn : n < 256)
    (h : BitVec.ofNat 8 (tagOf (.e v)) = BitVec.ofNat 8 n) : tagOf (.e v) = n := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (rMiss_tag_lt v), Nat.mod_eq_of_lt hn] at this
  exact this

omit [XHost] in
theorem rMiss_tag1 (v : NodeE) : tagOf (.e v) = 1 ↔ ∃ i, v = .bvar i := by
  cases v <;> simp [tagOf]

omit [XHost] in
theorem rMiss_v5 {v : NodeE} (h : tagOf (.e v) = 5) : ∃ f a, v = .app f a := by
  cases v <;> simp_all [tagOf]

omit [XHost] in
/-- The reservation at `lift_go__miss` (`r` = the entry's `rsp`): the two words it pushes, the rest. -/
theorem rMiss_split (r : BitVec 64) {dd : Nat} (h16 : 16 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) dd =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - BitVec.ofNat 64 dd) (dd - 16)) := by
  rw [region_top_split (n := 8) (by lia) hd, show r - BitVec.ofNat 64 8 = r - 8#64 from rfl,
    region_top_split (r := r - 8#64) (n := 8) (by lia) (by lia), show r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  have e : r - 16#64 - BitVec.ofNat 64 (dd - 8 - 8) = r - BitVec.ofNat 64 dd := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  rw [e, show dd - 8 - 8 = dd - 16 by lia]

omit [XHost] in
/-- The rest below the two words of `lift_go__miss` (`r` = the entry's `rsp`): the three words of the arm, the
callee's return cell, the callee's reservation `dd - 48`. -/
theorem rMiss_rest (r : BitVec 64) {dd : Nat} (h48 : 48 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) (dd - 16) =
      memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
        (memRegion (r - 48#64) 8 ∗ memRegion (r - 48#64 - BitVec.ofNat 64 (dd - 48)) (dd - 48)))) := by
  have ea : r - BitVec.ofNat 64 dd = r - 16#64 - BitVec.ofNat 64 (dd - 16) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  rw [ea, region_top_split (n := 8) (by lia) (by lia), show r - 16#64 - BitVec.ofNat 64 8 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    region_top_split (r := r - 24#64) (n := 8) (by lia) (by lia), show r - 24#64 - BitVec.ofNat 64 8 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    region_top_split (r := r - 32#64) (n := 8) (by lia) (by lia), show r - 32#64 - BitVec.ofNat 64 8 = r - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    region_top_split (r := r - 40#64) (n := 8) (by lia) (by lia), show r - 40#64 - BitVec.ofNat 64 8 = r - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show dd - 16 - 8 - 8 - 8 - 8 = dd - 48 by lia]

omit [XHost] in
/-- The rest of a compound arm's reservation (`r` = the entry's `rsp`) as the callee's return cell and reservation. -/
theorem rMiss_split48 (r : BitVec 64) {dd : Nat} (h48 : 48 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) (dd - 40) =
      memRegion (r - 48#64) 8 ∗ memRegion (r - 48#64 - BitVec.ofNat 64 (dd - 48)) (dd - 48) := by
  have ea : r - BitVec.ofNat 64 dd = r - 40#64 - BitVec.ofNat 64 (dd - 40) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  rw [ea, region_top_split (n := 8) (by lia) (by lia), show r - 40#64 - BitVec.ofNat 64 8 = r - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show dd - 40 - 8 = dd - 48 by lia]

/-- The callee's stack 48 bytes below the entry's (`48 + D ≤ dd`). -/
theorem rMiss_stk {dd D : Nat} {r : BitVec 64} (h : StackAt dd r) (hD : 48 + D ≤ dd) :
    StackAt D (r - 48#64) := by
  have hr := r.isLt
  have key : ∀ j, j < D + 8 → ((r - BitVec.ofNat 64 dd).toNat + (dd - 48 - D + j)) % 2 ^ 64 =
      ((r - 48#64 - BitVec.ofNat 64 D).toNat + j) % 2 ^ 64 := by
    intro j _
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := h.1 (dd - 48 - D + j) (by lia); rwa [key j hj] at this
  · have := h.2 (dd - 48 - D + j) (by lia); rwa [key j hj] at this

end ConLecheX86.Prove.Walk.LiftGo
