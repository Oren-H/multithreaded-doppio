import ConLecheX86.F2.Prove.F11.HoleBLib

open Kraken.X64

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
namespace ConLecheX86.F2.Prove.F11.RfvB.HoleM

open ConLecheX86.Prove.F11 (WalkCells)
open ConLecheX86.Prove.F11.Rfv.HoleM (P3)
open ConLecheX86.F2.Prove.F11.Replace
variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvBCode.code k) (V : Tables2) (dm dd : Nat) (x : RA V) (R : SepProp)
    (ra : Int64) (t : MachineData) (ctx : NestCtx) (prog : List NestHole) (mw cw : List (BitVec 64))
    (nvs pvs : List (BitVec 32)) (he : EF V dm dd x t) :
    (cuts V dd x R ra t ctx prog mw cw nvs pvs).Region ((holeC V dm dd).Outcome dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨⟨hok, hvok, hfok, hlev, h12lt, hlen, hwb, hmemo, hst, hlim48, hroom⟩, hdi32, hF⟩ := he.args
  obtain ⟨hsa, hva, hrlim, hwgen, hrwb, hwA⟩ := he.acc
  obtain ⟨hsr, hsw⟩ := he.stk
  dsimp only [MachineData.noMem] at hlev h12lt hroom hdi32 hsa hva hrlim hwgen hrwb
  rw [← h14] at hrlim hwgen hrwb
  rw [← hsp] at hsr hsw
  simp only [RC, RCells, WalkCells, LS.ofArgs]
  rw [← h14, ← h15]
  have hd64 := he.dd64
  xrun hk
  ·
    xend
    exact Or.inr ⟨⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩, Satisfies.mono (by xaf) hm⟩
  · have hge : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
      have h1 : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
      rw [← hsp]; simp only [BitVec.ult, decide_eq_false_iff_not] at h1; lia
    have hdd : 48 + dm ≤ dd := by have := hroom hge; lia
    xrun hk
    xcut (.loop t.regs.r12.toBitVec.toNat)
    · refine ⟨?_, ⟨hbx, h14, h15, hdf, hkept, hge⟩, ?_, ?_, Nat.le_refl _, rfl⟩
      · show s.regs.rsp.toBitVec - 24#64 = _
        rw [hsp]
      · show s.regs.rdi.toBitVec = _
        rw [hdi]
      · show s.regs.r12.toBitVec.toNat = _
        rw [h12]
    · simp only [Mem0, P3, RC, RCells, WalkCells, LS.ofArgs]
      rw [← hsp, ← hbp, ← h13, ← h12, ← h14, ← h15]
      rw [show dd - 8 - 8 - 8 = dd - 24 by lia] at hm
      xnormt
      xsep hm
    · show 2 ^ 66 + t.regs.r12.toBitVec.toNat < 2 ^ 67
      have := t.regs.r12.toBitVec.isLt
      lia

end ConLecheX86.F2.Prove.F11.RfvB.HoleM
