import ConLecheX86.Hand.F2.Prove.Kept.LpMark.Cuts
import ConLecheX86.F2.Prove.F9.LpScan
import ConLecheX86.F2.Flush.Rehash.Llist2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.F2.Prove.F9.Lp (LArgs LpCells)

namespace ConLecheX86.Hand.F2.Prove.Kept.LpMark

variable {x : LArgs} {R : SepProp} {ra : Int64} {t : MachineData} {g : G}

/-- The frame of the arena's units. -/
theorem wm_us : ∃ F, WMem x R ra t g ⊢ (X86WP.Heap.pointsToWords32 x.B x.us) ∗ F := ⟨_, by unfold WMem; exact Entails.of_eq (sepConj_left_comm _ _ _)⟩

theorem wm_ps : ∃ F, WMem x R ra t g ⊢ (ConLecheX86.Prove.F9.pointsToWords32RO x.ps x.pv) ∗ F := by
  have h : ∀ K U N T : SepProp, K ∗ (U ∗ (N ∗ T)) = N ∗ (K ∗ (U ∗ T)) := fun K U N T => by ac_rfl
  exact ⟨_, by unfold WMem; exact Entails.of_eq (h _ _ _ _)⟩

/-- The frame of the limit. -/
theorem wm_lim : ∃ F, WMem x R ra t g ⊢ ((x.S + 56#64) ↦₆₄ x.lim) ∗ F := by
  have h : ∀ K U N L T : SepProp, K ∗ (U ∗ (N ∗ (L ∗ T))) = L ∗ (K ∗ (U ∗ (N ∗ T))) := fun K U N L T => by ac_rfl
  exact ⟨_, by unfold WMem; exact Entails.of_eq (h _ _ _ _ _)⟩

/-- A unit of the arena. -/
theorem rd_unit {ea : BitVec 64} {j : Nat} (he : ea = x.B + BitVec.ofNat 64 (4 * j)) (hj : j < x.us.length) : MemRd (Satisfies (WMem x R ra t g)) ea .W32 (x.us.getD j 0#32) := by
  obtain ⟨F, hF⟩ := wm_us (x := x) (R := R) (ra := ra) (t := t) (g := g)
  subst he
  rw [WordList.words32_cell x.B x.us j hj, sepConj_assoc] at hF
  exact MemRd.of_pts32 hF

/-- Two units of the arena. -/
theorem rd_unit8 {ea : BitVec 64} {j : Nat} (he : ea = x.B + BitVec.ofNat 64 (4 * j)) (hj : j + 1 < x.us.length) : MemRd (Satisfies (WMem x R ra t g)) ea .W64 (u64At x.us j) := by
  obtain ⟨F, hF⟩ := wm_us (x := x) (R := R) (ra := ra) (t := t) (g := g)
  exact ConLecheX86.F2.Flush.Rehash.MemRd.of_words32_u64 hF he hj

theorem rd_name {ea : BitVec 64} {j : Nat} (he : ea = x.ps + BitVec.ofNat 64 (4 * j)) (hj : j < x.pv.length) : MemRd (Satisfies (WMem x R ra t g)) ea .W32 (x.pv.getD j 0#32) := by
  obtain ⟨F, hF⟩ := wm_ps (x := x) (R := R) (ra := ra) (t := t) (g := g)
  rw [ConLecheX86.Prove.F9.words32RO_split x.ps x.pv j hj, sepConj_assoc, sepConj_left_comm, sepConj_assoc] at hF
  rw [he, show BitVec.ofNat 64 (4 * j) = BitVec.ofNat 64 j * 4#64 by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia]
  exact MemRd.of_pts32RO hF

/-- The stack's limit. -/
theorem rd_lim {ea : BitVec 64} (he : ea = x.S + 56#64) : MemRd (Satisfies (WMem x R ra t g)) ea .W64 x.lim := by
  obtain ⟨F, hF⟩ := wm_lim (x := x) (R := R) (ra := ra) (t := t) (g := g)
  subst he
  exact MemRd.of_pts64 hF

/-- **A node put aside.** -/
theorem wr_push {ea v : BitVec 64} {k : Handle} (he : ea = g.p - 8#64) (hv : v = BitVec.ofNat 64 k) (hr : x.lo.toNat + 8 ≤ g.p.toNat) :
    MemWr (Satisfies (WMem x R ra t g)) ea .W64 v (Satisfies (WMem x R ra t { g with W := k :: g.W, p := g.p - 8#64 })) := by
  subst he; subst hv
  unfold WMem
  simp only [List.map_cons]
  rw [free_split hr, pointsToWords64_cons, show g.p - 8#64 + 8#64 = g.p by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  generalize (X86WP.Heap.pointsToWords32 x.B x.us) = U
  generalize ConLecheX86.Prove.F9.pointsToWords32RO x.ps x.pv = N
  generalize ((x.S + 56#64) ↦₆₄ x.lim) = L
  generalize ((x.S + 532#64) ↦₃₂ x.gen) = M
  generalize (x.A ↦₆₄* g.aws) = T
  generalize memRegion x.lo ((g.p - 8#64).toNat - x.lo.toNat) = Y
  generalize (g.p ↦₆₄* (g.W.map (BitVec.ofNat 64))) = Z
  generalize ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) = H
  generalize (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) = K
  refine X86WP.Heap.MemWr.weaken (MemWr.of_region64 (v := BitVec.ofNat 64 k) (F := K ∗ (U ∗ (N ∗ (L ∗ (M ∗ (T ∗ (Y ∗ (Z ∗ (H ∗ R))))))))) (Entails.of_eq (by ac_rfl))) fun m hm => ?_
  exact Satisfies.mono (Entails.of_eq (by ac_rfl)) hm

end ConLecheX86.Hand.F2.Prove.Kept.LpMark
