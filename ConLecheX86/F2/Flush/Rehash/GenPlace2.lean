import ConLecheX86.F2.Flush.Rehash.Gen2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Cap16
open ConLecheX86.Prove.Store.GenVar
open ConLecheX86.Hand.Prove.Store.HotSeq (placeOf left left_succ left_low4 left_above left_lo)

namespace ConLecheX86.F2.Flush.Rehash

variable [XHost]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- **The next home**: the fold's end, scaled by the table's log. -/
theorem r_gplace {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h sz n : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.gplace img g h sz n v) := by
  xenter hk
  obtain ⟨hregs, hinv, ⟨hv, hnl⟩, hwords, hlt, ⟨⟨hrdx, hrsi, hrcx, hinGen, hpos, h16, hsl, hmiss⟩, hnf⟩, hrax⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨hok, hcut, htiled, hz, hpsb, hpt, hsb64, hP1, hlimA, hlimL, hlimP, hlimG⟩ := hargs
  obtain ⟨⟨hwS, hwB, hwA, hwL, hwP, hwV⟩, hG⟩ := hacc
  have hlgp : 1 ≤ g.lg := hinv.tables.tgen.lg_pos
  have hlgl : g.lg ≤ 56 := hinv.tables.tgen.lg_le
  simp only [cutCells2, StoreCells2, GenCells]
  xrun hk
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hb := hinv.tables.tgen.far_step hrax h16 hnf
  rw [show HC = 11400714819323198485#64 from rfl, BitVec.mul_comm] at hb
  rw [shamt8 hlgp hlgl]
  obtain ⟨w, hw⟩ : ∃ w, (s.regs.rax.toBitVec * 11400714819323198485#64) >>> (61 - g.lg) &&& 18446744073709551608#64 = w := ⟨_, rfl⟩
  rw [hw] at hb ⊢
  clear hw
  xcut (Cut2.gprobe img g h sz (m + 1) v)
  · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv, ⟨hv, hnl⟩, hwords, hlt,
      { rax := hb, r11 := rfl, rdx := hrdx, rsi := hrsi, rcx := (zext32_32 _).trans hrcx, inGen := hinGen, miss := hmiss }⟩
  · simp only [cutCells2, StoreCells2, GenCells]
    xsep hm
  · exact room_lt (by have := hinv.tables.tgen.seqLen_lt; omega)

end ConLecheX86.F2.Flush.Rehash
