import ConLecheX86.F2.Prove.F7.ByteLit.LitProj.Core

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.LitProj
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

section Region

variable [XHost] (V : KView)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem r_field {k : Nat} (hk : XInfixAt code k) {nd nc : Nat} (hnd : nc + 16 ≤ nd)
    (hview : LitView V)
    (x : KArgs V LPA) (R : SepProp) (ra : Int64) (t : MachineData) (hi : x.a.i ≠ 0) :
    (cuts V nd x R ra t).Region ((litProjK V nd).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hsn, hv⟩, hrep, hφn, hφt, hlim, hneed0⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hok := hrep.1
  obtain ⟨-, -, hi2, hiu, hi32⟩ := live_facts2 hok hv
  have hu6 : (Node.e (.strLit x.a.w)).units = 6 := rfl
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
  have hzx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = x.a.h := zx32 hdx hi32
  have hi3 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 3 < x.x.img.us.length := by
    rw [hzx]; lia
  have hL := hview _ _ _ hrep
  have hlen := hL.len
  have hHr : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x.x.hs.length) := by rw [h14]; exact hacc.2.2.2.1
  have hneed1 : x.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed0
  have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  rw [memRegion_split_below (n := 8) h8]
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 8) (by lia)
  have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
    have := harea.below (n := 16) (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hal' : (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0 := by lia
  simp only [KCells, StoreCells2]
  rw [← h14, ← h15]
  xstep 5
  all_goals first
    | (
      exfalso
      have h : s.regs.rsi.toBitVec = 0#64 := by assumption
      rw [h] at hsi; exact hi hsi.symm)
    | skip
  xrun hk
  xend
  refine ret0 V (w1 := s.regs.rbx.toBitVec) x.σ x.x x.φ hsp h8 rfl (by first | rfl | exact hdf) hsaved hkept rfl
    (m_field hi) hrep (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) ?_
  simp only [KCells, StoreCells2]
  rw [← h14, ← h15, hr8]
  xsep hm

end Region
end ConLecheX86.F2.Prove.F7.LitProj
