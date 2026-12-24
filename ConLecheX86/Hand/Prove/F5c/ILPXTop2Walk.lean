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
theorem r_walk {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V x R ra t).Region ((ilpXPC V p).Outcome 0 x R ra t) .walk := by
  xenter hk
  obtain ⟨⟨hrsp, hrdi, hrsi, hrdx, hrcx, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdfs, hkept, hF, -, hl, hov0, hr11⟩, hne⟩ := hpre
  obtain ⟨hdf, ⟨⟨hok, hvok, hLok, hlen, hwb, hsl⟩, ⟨hks, hvs, hn⟩, hcx, ⟨E, hE⟩, ⟨hlim, hfit⟩, hlx, hlxb, hov, hna⟩,
    ⟨⟨hacc, hvacc, hLacc, hwacc, harea⟩, hlxacc, hovacc⟩, hal⟩ := id hF
  have hfitT : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by omega
  rw [← hrsp] at hfit harea hal
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 48) hfit
  obtain ⟨hp, hnz, L, hL, hnL, hLn⟩ : LxPairs x ∧ ConLecheX86.Hand.Lx.LxName x t.regs.r11.toBitVec :=
    (hov hov0).resolve_right (fun h0 => by obtain ⟨j, hj, -⟩ := hne; omega)
  have hpok : PoolOK (poolBase x.lxb) (poolWs x.lxws) := (ConLecheX86.Hand.Lx.LxOK.parts hlx).2.2.1
  have hwr := pool_wr hlxacc
  have hS : x.lxb = s.regs.r14.toBitVec + ConLecheX86.Hand.Lx.oLxTab := by rw [h14]; exact hlxacc.2.2
  rw [walk_mem_eq x R ra t hlx.1 hfitT, ← hrsp, ← h14, ← h15]
  rw [← hr11] at hnz hL
  unfold ConLecheX86.Hand.Lx.NaOK at hna
  obtain ⟨pb, hpb⟩ : ∃ pb, poolBase x.lxb = pb := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, poolWs x.lxws = W := ⟨_, rfl⟩
  rw [hpb, hW] at hpok hna
  rw [hpb] at hwr
  have hlenW : W.length = 2097152 := hpok.1
  have hi := naIx_lt s.regs.r11.toBitVec
  have ho := na_off s.regs.r11.toBitVec
  rw [hpb, hW]
  have hjV : naOff + 2 * naIx s.regs.r11.toBitVec + 1 < W.length := by rw [hlenW]; simp only [naOff]; omega
  have hjC : ∀ c, 4 * c ≤ poolLimit → c / 2 < W.length := fun c hc => by rw [hlenW]; simp only [poolLimit] at hc; omega
  clear hlenW
  xstep 6
  obtain ⟨o, hoe⟩ : ∃ o, BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.r11.toBitVec + s.regs.r11.toBitVec) &&& 65520#32) = o := ⟨_, rfl⟩
  rw [hoe] at ho ⊢
  clear hoe
  obtain ⟨i, hii⟩ : ∃ i, naIx s.regs.r11.toBitVec = i := ⟨_, rfl⟩
  rw [hii] at hi ho hjV
  have hent' : naKey W i = s.regs.r11.toBitVec → NaEnt x.nmOf pb W s.regs.r11.toBitVec (naVal W i) := fun hkey => by
    have hent := hna i hi (by rw [hkey]; exact hnz)
    rwa [hkey] at hent
  clear hnz
  have heK := na_key_ea hS ho hi
  have heV := na_val_ea hS ho hi
  rw [hpb] at heK heV
  have hoks : ∀ c : Bool, RdOK (s.regs.r14.toBitVec + o + (if c then 335478784#64 else 335478792#64)) 8 := fun c => by
    cases c
    · exact RdOK.within_wr hwr (by rw [show (if false = true then 335478784#64 else 335478792#64) = 335478792#64 from rfl, heV]; simp only [naOff, poolBytes]; omega)
    · exact RdOK.within_wr hwr (by rw [show (if true = true then 335478784#64 else 335478792#64) = 335478784#64 from rfl, heK]; simp only [naOff, poolBytes]; omega)
  have hrd : ∀ {P F : SepProp}, (P ⊢ (pb ↦₆₄* W) ∗ F) → MemRd (Satisfies P) (s.regs.r14.toBitVec + o + 335478792#64) .W64 (naVal W i) ∧
      MemRd (Satisfies P) (s.regs.r14.toBitVec + o + 335478784#64) .W64 (naKey W i) :=
    fun h => ⟨rdNa h heV hjV, rdNa h heK (Nat.lt_of_succ_lt hjV)⟩
  clear heK heV hjV
  generalize naKey W i = kv at hrd hent'
  generalize naVal W i = v at hrd hent'
  have hokV : RdOK (s.regs.r14.toBitVec + o + 335478792#64) 8 := hoks false
  refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro (a := s.regs.r14.toBitVec + o + 335478792#64) (w := .W64) (v := v)
    (hrd (F := ?_) (by xent)).1 (fun hrdV => ?_)
  xstep 1
  clear hrdV hokV
  have hokK : RdOK (s.regs.r14.toBitVec + o + 335478784#64) 8 := hoks true
  refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro (a := s.regs.r14.toBitVec + o + 335478784#64) (w := .W64) (v := kv)
    (hrd (F := ?_) (by xent)).2 (fun hrdK => ?_)
  xstep 2
  all_goals clear hrdK hokK hrd hoks
  · refine X86WP.Loop.exit_cut (C := cuts V x R ra t) .npold rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
    case pre =>
      refine ⟨⟨?_, hrdi, hrsi, hrdx, hrcx, h12, h13, h14, h15, hdfs, hF, hl, hov0, hne⟩, hr11⟩
      show s.regs.rsp.toBitVec - 24#64 = t.regs.rsp.toBitVec - 24#64
      rw [hrsp]
    case mem =>
      show Satisfies (NpMem V x R ra t (poolWs x.lxws)) m
      simp only [NpMem, ConLecheX86.Hand.Lx.PoolIntern.pm, NpFrame]
      rw [hpb, hW, ← hrsp, ← h14, ← h15, ← h12, ← hbp, ← hbx]
      xsep hm
    case meas => show 4 < 5; decide
  · have hkey : kv = s.regs.r11.toBitVec := by assumption
    have hent := hent' hkey
    obtain ⟨pa, hvpa, hpa1, hpal, huse⟩ := na_hit hpok hent hL hLn
    have hpb4 : (v - 4#64 - pb).toNat = 4 * (pa - 1) := by
      rw [hvpa]; simp only [poolLimit] at hpal
      have := pb.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hok4 : RdOK (v - 4#64) 4 := RdOK.within_wr hwr (by rw [hpb4]; simp only [poolLimit] at hpal; simp only [poolBytes]; omega)
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro (a := v - 4#64) (w := .W32) (v := BitVec.ofNat 32 (u32Of W (pa - 1)))
      (ConLecheX86.Hand.Lx.PoolIntern.rdCell (F := ?_) (by xent) hpb4 (hjC _ (by simp only [poolLimit] at hpal ⊢; omega))) (fun hrdN => ?_)
    xstep 2
    all_goals clear hrdN hok4 hpb4
    ·
      rename_i hc
      have hu : u32Of W (pa - 1) < 2 ^ 32 := Nat.mod_lt _ (by decide)
      have hrn : recN W (4 * (pa - 1)) = x.n := by
        have h1 := congrArg BitVec.toNat hc
        rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, hrdx, hn] at h1
        have h2 := hp.2.2.2.2.2
        unfold recN
        rw [Nat.mul_div_cancel_left _ (by decide)]
        omega
      have hgot := huse hrn
      refine X86WP.Loop.exit_cut (C := cuts V x R ra t) (.npok (poolWs x.lxws) pa) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
      case pre =>
        refine ⟨⟨?_, hrdi, hrsi, hrdx, hrcx, h12, h13, h14, h15, hdfs, hF, hl, hov0, hne⟩, ?_, ?_, ?_⟩
        · show s.regs.rsp.toBitVec - 24#64 = t.regs.rsp.toBitVec - 24#64
          rw [hrsp]
        · rw [hpb, hW]; exact hgot
        · rw [hpb, hW]; exact hna
        · rw [hpb]; exact hvpa
      case mem =>
        show Satisfies (NpMem V x R ra t (poolWs x.lxws)) m
        simp only [NpMem, ConLecheX86.Hand.Lx.PoolIntern.pm, NpFrame]
        rw [hpb, hW, ← hrsp, ← h14, ← h15, ← h12, ← hbp, ← hbx]
        xsep hm
      case meas => show 1 < 5; decide
    ·
      xrun hk
      refine X86WP.Loop.exit_cut (C := cuts V x R ra t) .npold rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
      case pre =>
        refine ⟨⟨?_, hrdi, hrsi, hrdx, hrcx, h12, h13, h14, h15, hdfs, hF, hl, hov0, hne⟩, hr11⟩
        show s.regs.rsp.toBitVec - 24#64 = t.regs.rsp.toBitVec - 24#64
        rw [hrsp]
      case mem =>
        show Satisfies (NpMem V x R ra t (poolWs x.lxws)) m
        simp only [NpMem, ConLecheX86.Hand.Lx.PoolIntern.pm, NpFrame]
        rw [hpb, hW, ← hrsp, ← h14, ← h15, ← h12, ← hbp, ← hbx]
        xsep hm
      case meas => show 4 < 5; decide

theorem r_npold {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V x R ra t).Region ((ilpXPC V p).Outcome 0 x R ra t) .npold := by
  xenter hk
  obtain ⟨⟨hrsp, hrdi, hrsi, hrdx, hrcx, h12, h13, h14, h15, hdfs, hF, hl, hov0, hne⟩, hr11⟩ := hpre
  simp only [NpMem]
  xrun hk
  xcut .nh
  · exact ⟨⟨hrsp, hrdi, hrsi, hrdx, hrcx, h12, h13, h14, h15, hdfs, hF, hl, hov0, hne⟩, hr11, by first | trivial | rfl⟩
  · exact hm

end ConLecheX86.Hand.Prove.F5c.ILPXTop2
