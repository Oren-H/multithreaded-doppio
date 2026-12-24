import ConLecheX86.Hand.Prove.F5c.ILPXTop2Ks
import ConLecheX86.Hand.Prove.F5c.ILPXTop2Na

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
  keyW lxWordsN LHC poolBase tblWs poolWs PoolCells TblCells PoolGot PoolOK NaP NaEnt naOff naKey naVal poolBytes poolLimit poolWordsN recN)

namespace ConLecheX86.Hand.Prove.F5c.ILPXTop2

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_npnote {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (pws : List (BitVec 64)) (pa : Nat) :
    (cuts V x R ra t).Region ((ilpXPC V p).Outcome 0 x R ra t) (.npnote pws pa) := by
  xenter hk
  obtain ⟨⟨hrsp, hrdi, hrsi, hrdx, hrcx, h12, h13, h14, h15, hdfs, hF, hl, hov0, hne⟩, hbp, hgot, hna, hbx⟩ := hpre
  obtain ⟨-, ⟨-, -, -, -, -, -, -, hov, -⟩, ⟨-, hlxacc, -⟩, -⟩ := id hF
  obtain ⟨hp, hnz, L, hL, hnL, hLn⟩ : LxPairs x ∧ ConLecheX86.Hand.Lx.LxName x t.regs.r11.toBitVec :=
    (hov hov0).resolve_right (fun h0 => by obtain ⟨j, hj, -⟩ := hne; omega)
  have hwr := pool_wr hlxacc
  have hS : x.lxb = s.regs.r14.toBitVec + ConLecheX86.Hand.Lx.oLxTab := by rw [h14]; exact hlxacc.2.2
  rw [← hbp] at hL
  clear hnz
  have hi := naIx_lt s.regs.rbp.toBitVec
  have ho := na_off s.regs.rbp.toBitVec
  obtain ⟨i, hii⟩ : ∃ i, naIx s.regs.rbp.toBitVec = i := ⟨_, rfl⟩
  rw [hii] at hi ho
  obtain ⟨hgot', hna'⟩ := na_note (i := i) (k := s.regs.rbp.toBitVec) (v := s.regs.rbx.toBitVec) hgot hna hL hp.2.2.2.2.1 hnL hLn hbx
  have hlenW : pws.length = 2097152 := hgot.2.1.1
  have hjV : naOff + 2 * i + 1 < pws.length := by rw [hlenW]; simp only [naOff]; omega
  simp only [NpMem, ConLecheX86.Hand.Lx.PoolIntern.pm]
  rw [← h14]
  obtain ⟨pb, hpb⟩ : ∃ pb, poolBase x.lxb = pb := ⟨_, rfl⟩
  rw [hpb] at hwr ⊢
  xstep 3
  obtain ⟨o, hoe⟩ : ∃ o, BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.rbp.toBitVec + s.regs.rbp.toBitVec) &&& 65520#32) = o := ⟨_, rfl⟩
  rw [hoe] at ho ⊢
  clear hoe
  have heK := na_key_ea hS ho hi
  have heV := na_val_ea hS ho hi
  rw [hpb] at heK heV
  generalize naOff + 2 * i = J at heK heV hjV hgot' hna'
  have hokK : WrOK (s.regs.r14.toBitVec + o + 335478784#64) 8 := WrOK.within hwr (by rw [heK]; simp only [poolBytes]; rw [hlenW] at hjV; omega)
  have hwK := wrNa (P := (((s.regs.r14.toBitVec + 3632#64) ↦₆₄ x.lxb) ∗ (pb ↦₆₄* pws)) ∗ NpFrame V x R ra t) (F := ((s.regs.r14.toBitVec + 3632#64) ↦₆₄ x.lxb) ∗ NpFrame V x R ra t)
    (v := s.regs.rbp.toBitVec) (by xent) heK (Nat.lt_of_succ_lt hjV)
  xstep 1
  clear hokK hwK heK
  have hokV : WrOK (s.regs.r14.toBitVec + o + 335478792#64) 8 := WrOK.within hwr (by rw [heV]; simp only [poolBytes]; rw [hlenW] at hjV; omega)
  have hwV := wrNa (P := (pb ↦₆₄* pws.set J s.regs.rbp.toBitVec) ∗ (((s.regs.r14.toBitVec + 3632#64) ↦₆₄ x.lxb) ∗ NpFrame V x R ra t))
    (F := ((s.regs.r14.toBitVec + 3632#64) ↦₆₄ x.lxb) ∗ NpFrame V x R ra t)
    (v := s.regs.rbx.toBitVec) (entails_refl _) heV (by rw [List.length_set]; exact hjV)
  xstep 1
  clear hokV hwV heV
  xrun hk
  refine X86WP.Loop.exit_cut (C := cuts V x R ra t) (.npok ((pws.set J s.regs.rbp.toBitVec).set (J + 1) s.regs.rbx.toBitVec) pa) rfl
    (fun m hm => ⟨?pre, ?mem, ?meas⟩)
  case pre => exact ⟨⟨hrsp, hrdi, hrsi, hrdx, hrcx, h12, h13, h14, h15, hdfs, hF, hl, hov0, hne⟩, hgot', hna', hbx⟩
  case mem =>
    show Satisfies (NpMem V x R ra t _) m
    simp only [NpMem, ConLecheX86.Hand.Lx.PoolIntern.pm]
    rw [hpb, ← h14]
    xsep hm
  case meas => show 1 < 2; decide

end ConLecheX86.Hand.Prove.F5c.ILPXTop2
