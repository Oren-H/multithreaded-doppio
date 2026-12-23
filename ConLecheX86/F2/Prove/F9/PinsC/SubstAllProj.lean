import ConLecheX86.F2.Prove.F9.PinsC.SubstAllLetProjBase
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllCode
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllDefs
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllLemmas
import ConLecheX86.F2.Prove.F9.PinsC.SubstMemo
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Walk (MemoOK StampsLe slotOf kslot wKey wGen wRes aWords kSlots)

namespace ConLecheX86.F2.Prove.F9.PinsC.SCA
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.SCA

open_if_ns ConLecheX86.F2.Prove.F9.PinsC

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_proj {k : Nat} (hk : XInfixAt code k) (T : Tables2) {dm : Nat} (hH : Hyps T dm) (N : Nat)
    (x : QArgs T SC0Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (hrec : (scaB T x.a.e).Meets 0 (Kraken.Labels.label! "subst_const_all")) (sn i y : Nat) :
    (cuts T N x R ra t).Region ((scaB T N).Outcome 0 x R ra t) (.prj sn i y) := by
  xenter hk
  obtain ⟨⟨hsp, h14', h15', hdf, hkept, hbx, hbp, h12, ⟨hal, hargs0, hacc0, hlim⟩, hcomp⟩, hview⟩ := hpre
  have hargs1 := hargs0
  have hacc1 := hacc0
  obtain ⟨⟨h14, h15, ⟨⟨hdi, hsi, hdx, hn32, hr32, hen, hrv⟩, hnd, hrd, hmemo⟩, hq, hlo⟩, hN⟩ := hargs0
  obtain ⟨⟨hsa, hta, hea, hha, hwa⟩, -, harea⟩ := hacc0
  have hS : s.regs.r14.toBitVec = x.x.S := by rw [h14']; exact h14
  have hB : s.regs.r15.toBitVec = x.x.B := by rw [h15']; exact h15
  have hT : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 := by rw [hsp, BitVec.sub_add_cancel]
  simp only [Mem7, Pushed4, FrW, QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, WalkArea]
  rw [hT, ← hS, ← hB]
  xnormt
  have hnode : x.x.st.node? x.a.e = some (.e (.proj sn i y)) := node?_of_viewE hview
  obtain ⟨ent, hent, hentn⟩ := node?_eq_some hnode
  have hwf := hq.img.wf
  have hspan := hq.img.wf2.span _ _ hent
  rw [hentn] at hspan
  have hsp2 : x.a.e + 8 ≤ x.x.st.top := hspan.2
  have hlen := hq.img.arena.len
  have htop := hwf.top_le
  have hcap := hwf.cap_le
  have hfld := (hq.img.arena.node _ ent hent).2
  rw [hentn] at hfld
  obtain ⟨hw1, hw3⟩ := hfld
  have hw3' : u64At x.x.img.us (x.a.e + 6) = BitVec.ofNat 64 i := hw3
  have hfit := hwf.fits _ ent hent
  rw [hentn] at hfit
  have hi64 : i < 2 ^ 64 := by simpa [Node.fits] using hfit
  have he32 : x.a.e < 2 ^ 32 := lt32_of_ent hwf hent
  have hex3 : s.regs.r12.toBitVec.toNat + 7 < x.x.img.us.length := by omega
  have hsl : x.x.lo.toNat + 1048576 ≤ x.x.lim.toNat := hq.slack
  have hT56 : 56 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsp' : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 56 := by
    rw [hsp]; exact toNat_subk (a := 56) hT56
  obtain ⟨hfR, hfW⟩ := harea.guard (slack := 64) (by omega)
  rw [hT] at hfR hfW
  xnorm_at hfR
  xnorm_at hfW
  have hsa0 := hsa
  rw [← hS, ← hB] at hsa
  have hS4 := hsa.state
  have hBw := hsa.arena
  obtain ⟨hyy, hsn, hdsn, hdy⟩ := lp_proj_facts hwf hview
  have hy32 : y < 2 ^ 32 := by omega
  have hsn32 : sn < 2 ^ 32 := by omega
  have hlo64 : x.x.lo.toNat + 64 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hA8 : StackArea x.x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h := harea.below (n := 64) (by omega)
    have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 := by
      rw [hT]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rwa [e] at h
  have hqa0 : QAcc x.x := ⟨hsa0, hta, hea, hha, hwa⟩
  rw [below8 (T := s.regs.rsp.toBitVec) (by omega)]
  xrun hk
  · xend
    refine sc_give GiveUp.exhausted h14' h15' hdf hkept ?_
    lp_drop hm
  rw [show s.regs.r12.toBitVec.toNat + 24 / 4 = x.a.e + 6 by omega, hw3']
  xcallHe hrec with (⟨x.x, ⟨x.a.n, x.a.r, y⟩⟩ : QArgs T SC0Args) (frame := F1)
  case hd => omega
  case hmem =>
    rw [pre_eq]
    dsimp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    simp only [QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, WalkArea]
    rw [memRegion_zero, SepProp.emp_sepConj, ← hS, ← hB]
    xent
  case hal => show (s.regs.rsp.toBitVec).toNat % 16 = 0; omega
  case hdf => exact hdf
  case hargs =>
    refine ⟨⟨hS, hB, ⟨⟨?_, ?_, ?_, hn32, hr32, nodes_of_dec hdy, hrv⟩, hnd, hrd, hmemo⟩, hq, ?_⟩, hyy⟩
    · exact zext32_toNat hbx hn32
    · exact zext32_toNat hbp hr32
    · exact hi_pack_toNat hsn32 hy32
    · show x.x.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec - 8).toNat
      have := hA8.1; omega
  case hacc => exact ⟨hqa0, trivial, hA8⟩
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8)
    exact hA8.guard (slack := 0) (by have := hA8.1; omega)
  case hend =>
    intro ra' a' s'' hend hm'
    exact Runs.done (Or.inl (Or.inr ⟨hend.trans h14' h15' hkept, by lp_drop hm'⟩))
  case hret =>
    intro s1 _
    refine wpS_open1 (fun x1 hφ => ?_)
    obtain ⟨hms1, hq1, htv1, hgen1, hmemo1, hm1⟩ := hφ
    dsimp only [callEntry, X86WP.afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm1 ⊢
    have hms1' := hms1
    obtain ⟨hS1, hB1, ⟨hx1, hg1, -, -⟩, -, -, -, -, -, -, -, hlo1, -⟩ := hms1'
    obtain ⟨hwf1, -, hdr1⟩ := lp_scaM_dec hwf hnd hrd hdy hm1
    have hr1 := lp_lt32_of_dec hwf1 hdr1
    have hdsn1 := isSome_decodeN_ext hx1 hdsn
    have hnd1 := isSome_decodeN_ext hx1 hnd
    have hrd1 := isSome_decodeE_ext hx1 hrd
    have hqa1 : QAcc x1 := lp_qacc hms1 htv1 hqa0
    have hS1' : x1.S = s.regs.r14.toBitVec := hS1.trans hS.symm
    have hB1' : x1.B = s.regs.r15.toBitVec := hB1.trans hB.symm
    have hmod := lp_scaM_proj hwf hnd hrd hview hm1
    rw [memRegion_zero, SepProp.emp_sepConj]
    dsimp only [sigSCA]
    rw [SepProp.emp_sepConj]
    simp only [QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, WalkArea]
    rw [hS1', hB1']
    xnormt
    xrun hk
    ·
      rename_i he1
      rw [lp_hi32 hsn32 hy32] at he1
      have e1 := lp_sw_eq hr1 hy32 he1
      rw [e1] at hmod
      simp only [beq_self_eq_true, ite_true] at hmod
      xcut (.put x1 x.a.e)
      · exact ⟨⟨hsp, h14', h15', rfl, hkept, hbx, hbp, h12, ⟨hal, hargs1, hacc1, hlim⟩, hcomp⟩,
          zext32_toNat h12 he32, he32, hms1, hq1, htv1, hgen1, hmemo1, hmod⟩
      · simp only [Mem7, Pushed4, FrM, QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell,
          WalkArea]
        rw [hT, hS1', hB1']
        xnormt
        rw [below8 (T := s.regs.rsp.toBitVec) (by omega)]
        xsep hm
    ·
      rename_i hc
      rw [lp_hi32 hsn32 hy32] at hc
      have hne := lp_sw_ne hr1 hc
      have hif : (s1.regs.rax.toBitVec.toNat == y) = false := by simpa using hne
      rw [hif] at hmod
      simp only [Bool.false_eq_true, ite_false] at hmod
      have hdm := hH.dm_le
      have hcs : cSlack = 1048576 := rfl
      have hlodm : x.x.lo.toNat + dm ≤ (s.regs.rsp.toBitVec - 8#64).toNat := by
        have := hA8.1; rw [toNat_subk (a := 8) (by omega)]; omega
      have hd1' : (x1.st.decodeE (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat).isSome := by
        rw [zext32_toNat rfl hr1]; exact hdr1
      have hdsn' : (x1.st.decodeN (BitVec.setWidth 64 (BitVec.setWidth 32 (pack sn y))).toNat).isSome := by
        rw [lo_pack_toNat hsn32 hy32]; exact hdsn1
      have hdecl := hH.decl _ _ _ hq1.tab
      obtain ⟨hsa1, hta1, -, -, -⟩ := hqa1
      rw [hS1', hB1'] at hsa1
      rw [hS1'] at hta1
      xcallHe hH.proj with (⟨x1.st, x1.img, x1.tv⟩ : MkArgs2 T) (frame := F4)
      case hd => omega
      case hmem =>
        rw [memRegion_split_below (n := dm) hlodm]
        simp only [mkProjVC2, mkVC2]
        dsimp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        simp only [StoreCells2]
        xnormt
        xent
      case hal => show (s.regs.rsp.toBitVec).toNat % 16 = 0; omega
      case hdf => rfl
      case hargs => exact ⟨hq1.img, hq1.tab, hdecl, hdsn', hd1'⟩
      case hacc => exact ⟨hsa1, hta1, trivial⟩
      case hstk =>
        show StackAt dm (s.regs.rsp.toBitVec - 8)
        exact hA8.guard (slack := dm) (by have := hA8.1; omega)
      case hend =>
        intro ra' a' s'' hend hm'
        exact Runs.done (Or.inl (Or.inr ⟨lp_mk_give hend h14' h15' hkept, by lp_drop hm'⟩))
      case hret =>
        intro s4 _
        refine lp_wpS_open3 (fun st' img' vi' hφ => ?_)
        obtain ⟨hmod4, hok4, htok4, hacc4, hg4, hfr4⟩ := hφ
        dsimp only [callEntry, X86WP.afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmod4 hacc4 hfr4 ⊢
        rw [lo_pack_toNat hsn32 hy32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, zext32_toNat rfl hr1] at hmod4
        rw [hmod4] at hmod
        have hacc4' : T.acc x1.S vi' := by rw [hS1']; exact hacc4
        obtain ⟨hms4, hq4⟩ := lp_mk_step hH rfl hq1 hmod4 hok4 htok4 hg4
          (fun w hw => hfr4.1 w (by simpa [cacheWordsQ2, cacheWordsQ, Node.small] using hw)) hacc4' hfr4.2
        have hx4 : x1.st.Ext st' := hms4.2.2.1.1
        have hmemo4 := lp_memo_ext hwf1 hq4.img.wf hx4 hnd1 hrd1 hmemo1
        obtain ⟨-, -, hdr4⟩ := lp_scaM_dec hwf hnd hrd (decodeE_isSome_of_view hwf hview) hmod
        have hr4 := lp_lt32_of_dec hq4.img.wf hdr4
        xrun hk
        xcut (.put { x1 with st := st', img := img', tv := vi' } s4.regs.rax.toBitVec.toNat)
        · exact ⟨⟨hsp, h14', h15', rfl, hkept, hbx, hbp, h12, ⟨hal, hargs1, hacc1, hlim⟩, hcomp⟩, rfl, hr4,
            ConLecheX86.F2.Prove.F9.PinsC.SCA.MakeStep.trans hms1 hms4 hq1, hq4, hacc4', hgen1, hmemo4, hmod⟩
        · simp only [Mem7, Pushed4, FrM, QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell,
            WalkArea]
          rw [hT, hS1', hB1']
          xnormt
          rw [below8 (T := s.regs.rsp.toBitVec) (by omega), memRegion_split_below (n := dm) hlodm]
          simp only [StoreCells2] at hm
          xsep hm

end ConLecheX86.F2.Prove.F9.PinsC.SCA
