import ConLecheX86.F2.Prove.F7.ByteLit.ByteData.Core

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.ByteData
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

section Region

variable [XHost] (V : KView)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) {nd nc : Nat} (hnd : nc + 32 ≤ nd) (hview : LitView V)
    (x : KArgs V ConLecheX86.Prove.F7.N1) (b : ByteArray) (hb : x.σ.store.viewB? x.a.v = some b) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts V nd x b R ra t).Region ((byteDataK V nd).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, -⟩, hrep, hφn, hφt, hlim, hneed0⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  obtain ⟨hbx0, hbp0, h12, h13, h14t, h15t⟩ := hsaved
  have hok := hrep.1
  obtain ⟨hw1, hspan, hn32, -⟩ := ByteLit.bytes_at hok (V.payload hrep.2.1) hb
  have hL := hview _ _ _ hrep
  have hlen := hL.len
  have hus : x.x.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.1.2.1
  have hzx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.a.v :=
    zx32 hdi (by omega)
  have hi3 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 8 / 4 + 1 < x.x.img.us.length := by
    rw [hzx]; omega
  have hHr : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x.x.hs.length) := by rw [h14]; exact hacc.2.2.2.1
  have hneed1 : x.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed0
  have h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by omega
  rw [memRegion_split_below (n := 24) h24]
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by omega)
  have hr24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  simp only [KCells, StoreCells2]
  rw [← h14, ← h15]
  xrun hk
  xcut (.loop b.data.toList.length (x.x.hs.getD 105 0#32).toNat x.σ x.x x.φ)
  · refine ⟨?_, ?_, hbp0, h14t, h15t, hdf, hkept, ?_, ?_, ?_, ⟨Nat.le_refl _, by rw [List.take_length], hL.live105, hrep,
      KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩⟩
    · rw [← hsp]
    · show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; omega
    · show s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) * 4#64 + 16#64 = _
      rw [h15, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, hzx, BitVec.toNat_ofNat]
      omega
    · show u64At x.x.img.us ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 8 / 4) = _
      rw [hzx]; exact hw1
    · show (BitVec.setWidth 64 (x.x.hs.getD 105 0#32)).toNat = _
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans (x.x.hs.getD 105 0#32).isLt (by decide))
  · simp only [LMem, KCells, StoreCells2]
    rw [← h14, ← h15, ← h13, ← h12, ← hbx0]
    xnormt
    rw [hr24]
    xsep hm
  · omega

end Region
end
end ConLecheX86.F2.Prove.F7.ByteData
