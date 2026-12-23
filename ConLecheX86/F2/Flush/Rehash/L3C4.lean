import ConLecheX86.F2.Flush.Rehash.Edisp2
import ConLecheX86.FlushCone.Prove.Cap16.RehashL3

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Cap16

namespace ConLecheX86.F2.Flush.Rehash

variable [XHost]

set_option maxHeartbeats 1000000 in
theorem r_l3 {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.l3 img g h v) := by
  xenter hk
  obtain ⟨hregs, hinv, hv, hlt, ⟨hnra, hnrc⟩, h16, h20⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  obtain ⟨hfixed, hw3, hwords⟩ := level_facts h16 h20
  have hu : v.units = 6 := by rw [units_not_small (not_small_of_tag (by omega)), hwords]
  xrun hk
  xcut (Cut2.fix img g h 6 v)
  · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩,
      hinv, ⟨hv, letBehindB_tag (by omega)⟩, hu, hlt, ?_, hnrc, ?_, hfixed⟩
    · rw [hw3]
    · first | rfl | decide | simp
  · exact hm
  · exact room_lt (by omega)

set_option maxHeartbeats 1000000 in
theorem r_c4 {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.c4 img g h v) := by
  xenter hk
  obtain ⟨hregs, hinv, hv, hlt, ⟨hnra, hnrc⟩, h4⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  obtain ⟨hfixed, hw3, hwords⟩ := const_facts h4
  have hu : v.units = 8 := by rw [units_not_small (not_small_of_tag (by omega)), hwords]
  xrun hk
  xcut (Cut2.fix img g h 8 v)
  · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩,
      hinv, ⟨hv, letBehindB_tag (by omega)⟩, hu, hlt, ?_, hnrc, ?_, hfixed⟩
    · rw [hw3]
    · first | rfl | decide | simp
  · exact hm
  · exact room_lt (by omega)

end ConLecheX86.F2.Flush.Rehash
