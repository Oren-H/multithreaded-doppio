import ConLecheX86.F2.Flush.Rehash.Inv2
import ConLecheX86.FlushCone.Prove.Cap16.RehashEdisp

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Cap16

namespace ConLecheX86.F2.Flush.Rehash

/-- A 12-byte node is an application, a lambda or a pi: tag 5, 6 or 7. -/
theorem tag_of_small {v : Node} (h : v.small = true) : tagOf v = 5 ∨ tagOf v = 6 ∨ tagOf v = 7 := by
  cases v with
  | e e => cases e <;> simp [Node.small, tagOf] at h ⊢
  | l l => simp [Node.small] at h
  | ls us => simp [Node.small] at h
  | n n => simp [Node.small] at h
  | s y => simp [Node.small] at h
  | bs y => simp [Node.small] at h

/-- A 12-byte node's footprint is three units. -/
theorem units_small {v : Node} (h : v.small = true) : v.units = 3 := by
  unfold Node.units; rw [h]; rfl

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- **The pad arm**: one unit on, nothing written. -/
theorem r_pad {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h : Nat) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.pad img g h) := by
  xenter hk
  obtain ⟨hregs, hinv, hn, hlt⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨hok, -⟩ := hargs
  obtain ⟨hodd, htag, hrest⟩ := Tiles2.at_pad htiles hlt hn
  have hinv' := ScanInv2.step_pad hinv hok.1.arena hn hodd htag
  xrun hk
  xcut (Cut2.next img g h 1)
  · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv', hrest,
      (by first | trivial | exact Nat.le_refl 1), (by first | rfl | decide | simp), hlt⟩
  · exact hm
  · exact next_lt_pad

/-- The younger child of a 12-byte node, from the two units that the text reads. -/
theorem place_of_fields {us : List (BitVec 32)} {h : Nat} {v : Node} (hsm : v.small = true) (hf : FieldsOK2 us h v) :
    ∃ a b : Nat, v.kids = [a, b] ∧ placeApp v = max a b + 3 ∧ us.getD (h + 1) 0 = BitVec.ofNat 32 a ∧
      us.getD (h + 2) 0 = BitVec.ofNat 32 b := by
  cases v with
  | e e =>
    cases e <;> first
      | exact ⟨_, _, rfl, rfl, hf.1, hf.2⟩
      | (simp [Node.small] at hsm)
  | l l => simp [Node.small] at hsm
  | ls us => simp [Node.small] at hsm
  | n n => simp [Node.small] at hsm
  | s y => simp [Node.small] at hsm
  | bs y => simp [Node.small] at hsm

end ConLecheX86.F2.Flush.Rehash
