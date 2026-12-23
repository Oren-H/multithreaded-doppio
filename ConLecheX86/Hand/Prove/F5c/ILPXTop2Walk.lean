import ConLecheX86.Hand.Prove.F5c.ILPXTop2Cuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.F5c (LPLists ULoc u32Of StackCells StackFit WalkCells kILP)
open ConLecheX86.F2.Prove.F5c (LPArgs LPMem LPPre LPAcc ilpC ilpGoC)
open ConLecheX86.F2.Prove.F5c.ILPTop (IdPair lpMem_eq zext32)
open ConLecheX86.Hand.Lx (LXArgs GXArgs ilpXC ilpGXC LxOK LxCells LxTCells LxPairs LxPairsG LxAcc oOvlN oLxBase
  keyW lxWordsN LHC poolBase tblWs poolWs PoolCells TblCells PoolGot)

namespace ConLecheX86.Hand.Prove.F5c.ILPXTop2

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_walk {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V x R ra t).Region ((ilpXPC V p).Outcome 0 x R ra t) .walk := by
  xenter hk
  obtain ⟨⟨hrsp, hrdi, hrsi, hrdx, hrcx, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdfs, hkept, hF, -, hl, hov0⟩, hne⟩ := hpre
  obtain ⟨hdf, ⟨⟨hok, hvok, hLok, hlen, hwb, hsl⟩, ⟨hks, hvs, hn⟩, hcx, ⟨E, hE⟩, ⟨hlim, hfit⟩, hlx, hlxb, hov⟩,
    ⟨⟨hacc, hvacc, hLacc, hwacc, harea⟩, hlxacc, hovacc⟩, hal⟩ := id hF
  have hfitT : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by omega
  rw [← hrsp] at hfit harea hal
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 48) hfit
  rw [walk_mem_eq x R ra t hlx.1 hfitT, ← hrsp, ← h14, ← h15]
  xrun hk
  xcut .nh
  · refine ⟨⟨?_, hrdi, hrsi, hrdx, hrcx, hbp, h12, h13, h14, h15, hdfs, hF, hl, hov0, hne⟩, hbx, trivial,
      by rw [hrdx], rfl⟩
    show s.regs.rsp.toBitVec - 24#64 = t.regs.rsp.toBitVec - 24#64
    rw [hrsp]
  · simp only [NpMem, ConLecheX86.Hand.Lx.PoolIntern.pm, NpFrame]
    rw [← hrsp, ← h14, ← h15, ← h12, ← hbp, ← hbx]
    xsep hm

end ConLecheX86.Hand.Prove.F5c.ILPXTop2
