import ConLecheX86.F2.Flush.Rehash.Inv2
import ConLecheX86.FlushCone.Prove.Cap16.RehashEdisp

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

set_option maxHeartbeats 4000000 in
/-- **The 12-byte dispatch**: size 3 units, then the node's hot arm; nothing written. -/
theorem r_bin {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.bin img g h v) := by
  xenter hk
  obtain ⟨hregs, hinv, hv, hlt, ⟨hnra, hnrc⟩, hsm⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨hok, -⟩ := hargs
  have htag : (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat = tagOf v :=
    tag32' hnrc (ConLecheX86.Prove.F10.B3.rd_tagOf_lt v)
  obtain ⟨entv, hentv, hnodev⟩ := node?_eq_some hv
  have hsm' : entv.node.small = true := by rw [hnodev]; exact hsm
  have hinv3 := ScanInv2.widen_small hinv hok.1.wf2 hentv hsm'
  xrun hk
  ·
    rename_i hu
    have h6 : tagOf v = 6 := by
      rw [← htag, hu]
      decide
    xcut (Cut2.lam img g h v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv3, hv, hlt, ⟨hnra, hnrc⟩, (by first | rfl | decide | simp), h6⟩
    · exact hm
    · exact room_lt (by omega)
  ·
    rename_i hu1 hu
    have h7 : tagOf v = 7 := by
      rw [← htag, hu]
      decide
    xcut (Cut2.pi img g h v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv3, hv, hlt, ⟨hnra, hnrc⟩, (by first | rfl | decide | simp), h7⟩
    · exact hm
    · exact room_lt (by omega)
  ·
    rename_i n6 n7
    have h5 : tagOf v = 5 := by
      have hne6 := tag_ne_of htag n6 (by omega)
      have hne7 := tag_ne_of htag n7 (by omega)
      rcases tag_of_small hsm with h | h | h
      · exact h
      · exact absurd h hne6
      · exact absurd h hne7
    xcut (Cut2.app img g h v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv3, hv, hlt, ⟨hnra, hnrc⟩, (by first | rfl | decide | simp), h5⟩
    · exact hm
    · exact room_lt (by omega)

end ConLecheX86.F2.Flush.Rehash
