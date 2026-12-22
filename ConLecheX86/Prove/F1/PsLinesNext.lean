import ConLecheX86.Prove.F1.PsLinesCuts

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.Prove.F1.PsLines
variable {V : Tables} {W : RestView} [XHost]

omit [XHost] in
/-- The 24 bytes of locals, the call's return slot and the callee's grant `dc`, below the four pushed words. -/
theorem grant_loop (r : BitVec 64) (dc : Nat) (hd : dc + 32 < 2 ^ 64) :
    memRegion (r + 24#64 - BitVec.ofNat 64 (dc + 32)) (dc + 32) =
      memRegion r 24 ∗ (memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc) := by
  rw [region_top_split (n := 24) (by omega) hd, show dc + 32 - 24 = dc + 8 by omega,
    show r + 24#64 - BitVec.ofNat 64 24 = r by bv_omega,
    region_top_split (r := r) (n := 8) (by omega) (by omega), show dc + 8 - 8 = dc by omega]

omit [XHost] in
/-- The frame's grant of `dc + 64` bytes below the entry `rsp` `r + 56`, as the loop holds it. -/
theorem grant_frame (r : BitVec 64) (dc : Nat) (hd : dc + 64 < 2 ^ 64) :
    memRegion (r + 56#64 - BitVec.ofNat 64 (dc + 64)) (dc + 64) =
      memRegion (r + 48#64) 8 ∗ (memRegion (r + 40#64) 8 ∗ (memRegion (r + 32#64) 8 ∗ (memRegion (r + 24#64) 8 ∗
        (memRegion r 24 ∗ (memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc))))) := by
  rw [region_top_split (n := 8) (by omega) hd, show dc + 64 - 8 = dc + 56 by omega,
    show r + 56#64 - BitVec.ofNat 64 8 = r + 48#64 by bv_omega,
    region_top_split (r := r + 48#64) (n := 8) (by omega) (by omega), show dc + 56 - 8 = dc + 48 by omega,
    show r + 48#64 - BitVec.ofNat 64 8 = r + 40#64 by bv_omega,
    region_top_split (r := r + 40#64) (n := 8) (by omega) (by omega), show dc + 48 - 8 = dc + 40 by omega,
    show r + 40#64 - BitVec.ofNat 64 8 = r + 32#64 by bv_omega,
    region_top_split (r := r + 32#64) (n := 8) (by omega) (by omega), show dc + 40 - 8 = dc + 32 by omega,
    show r + 32#64 - BitVec.ofNat 64 8 = r + 24#64 by bv_omega,
    grant_loop r dc (by omega)]

/-- The callee's stack at a call from a loop cut (`rsp` = `r`, the entry's `rsp` `r + 56`). -/
theorem stk_call {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 56#64) (hstk : StackAt (dc + 64) tr)
    (hdc : dc + 72 < 2 ^ 64) : StackAt dc (r - 8) := by
  subst hsp
  have e : r - 8 - BitVec.ofNat 64 dc = r + 56#64 - BitVec.ofNat 64 (dc + 64) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; bv_omega
  refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> omega

omit [XHost] in
/-- The parts in front of the frame `R` are dropped into `anyHeap`. -/
theorem drop7 {A1 A2 A3 A4 A5 A6 A7 R : SepProp} {m : Mem 64}
    (hm : m ⊨ anyHeap ∗ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ R) : m ⊨ anyHeap ∗ R :=
  any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm))))))

end ConLecheX86.Prove.F1.PsLines
