import X86WP.Mech.Conseq
import X86WP.Heap.Extra

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open Kraken.Stack (Owned Reserve)
open Std Std.ExtHashMap

namespace ConLecheX86.Compose.Bridge

variable {α : Type}

/-- **`c` with the stack area in its memory**: the ghost is `c`'s and the area's lowest byte `lo`; the memory
also holds the bytes `[lo, rsp)` of the entry (contents any), given back at the return; the entry asks
`lo + d ≤ rsp` and that the area may be written (`StackArea`). -/
def withArea [XHost] (c : Contract α) (d : Nat) : Contract (α × BitVec 64) where
  pre p t := c.pre p.1 t ∗ memRegion p.2 (t.regs.rsp.toBitVec.toNat - p.2.toNat)
  args p t := c.args p.1 t ∧ p.2.toNat + d ≤ t.regs.rsp.toBitVec.toNat
  post p t s := c.post p.1 t s ∗ memRegion p.2 (t.regs.rsp.toBitVec.toNat - p.2.toNat)
  res p t s := c.res p.1 t s
  ends p t a s := c.ends p.1 t a s
  acc p t := c.acc p.1 t ∧ StackArea p.2 t.regs.rsp.toBitVec

/-- The area `[lo, r)` is the top `d` bytes (the reservation at `r`) and the rest `[lo, r - d)`. -/
theorem area_split {lo r : BitVec 64} {d : Nat} (hlo : lo.toNat + d ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 d) d ∗ memRegion lo (r.toNat - d - lo.toNat) :=
  memRegion_split_below hlo

/-- The memory and the area's two parts beside the frame, reordered. -/
theorem shuffle (P A B R : SepProp) : ((P ∗ (A ∗ B)) ∗ R) = (A ∗ (P ∗ (B ∗ R))) := by
  rw [sepConj_assoc, sepConj_left_comm, sepConj_assoc, sepConj_left_comm B P R]

/-- **The reservation taken from the area** (entry): the memory of `withArea c d` beside a frame `R` with
reservation `0` is the memory of `c` beside the rest of the area and `R`, with reservation `d`. -/
theorem reserve_of_area {lo r : BitVec 64} {d : Nat} (hlo : lo.toNat + d ≤ r.toNat) {P R : SepProp}
    {m : Mem 64}
    (h : (Reserve 0 r ⋆ Satisfies ((P ∗ memRegion lo (r.toNat - lo.toNat)) ∗ R)) m) :
    (Reserve d r ⋆ Satisfies (P ∗ (memRegion lo (r.toNat - d - lo.toNat) ∗ R))) m := by
  have hr := r.isLt
  simp only [Reserve, BitVec.sub_zero, Owned.zero, emp_sep] at h
  rw [area_split hlo, shuffle] at h
  exact sat_split_region (by omega) h

/-- **The reservation given back to the area** (return): the reservation `d` at `r` and `c`'s memory beside the
rest of the area and `R` are the memory of `withArea c d` beside `R` with reservation `0`. -/
theorem area_of_reserve {lo r : BitVec 64} {d : Nat} (hlo : lo.toNat + d ≤ r.toNat) {P R : SepProp}
    {m : Mem 64}
    (h : (Reserve d r ⋆ Satisfies (P ∗ (memRegion lo (r.toNat - d - lo.toNat) ∗ R))) m) :
    (Reserve 0 r ⋆ Satisfies ((P ∗ memRegion lo (r.toNat - lo.toNat)) ∗ R)) m := by
  have hr := r.isLt
  simp only [Reserve, BitVec.sub_zero, Owned.zero, emp_sep]
  rw [area_split hlo, shuffle]
  exact sat_join_owned (by omega) h

theorem meets_area [XHost] {c : Contract α} {d : Nat} {e : Int64} (h : c.Meets d e) :
    (withArea c d).Meets 0 e := by
  rintro ⟨x, lo⟩ R ra t hcall ⟨hargs, hlo⟩ ⟨hacc, harea⟩ _
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hm' : t.dmem =⋆ Kraken.X64.Stack.RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve d t.regs.rsp.toBitVec ⋆
        Satisfies (c.pre x t.noMem ∗ (memRegion lo (t.regs.rsp.toBitVec.toNat - d - lo.toNat) ∗ R))) :=
    sep_mono (fun _ h => h) (fun _ h => reserve_of_area hlo h) hm
  refine h.use (x := x) (R := memRegion lo (t.regs.rsp.toBitVec.toNat - d - lo.toNat) ∗ R) ⟨hal, hdf, hm'⟩
    hargs hacc (StackArea.guard harea hlo) ?_
  intro st ho
  apply Eventually.done
  rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · exact Or.inl ⟨hpc, ⟨h1, h2, h3, sep_mono (fun _ h => h) (fun _ h => area_of_reserve hlo h) hmem⟩, hk, hr⟩
  · refine Or.inr ⟨he, Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]
    exact sepConj_mono_left (entails_anyHeap _)

end ConLecheX86.Compose.Bridge
