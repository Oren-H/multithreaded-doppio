import ConLecheX86.Prove.F11.G4T.ClassesCtorsLemmas
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsCuts
import ConLecheX86.F2.Prove.F11.G4T.FiltdModel
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsOpenEnv
import ConLecheX86.F2.Prove.F11.G4T.FiltdMem
import ConLecheX86.Prove.F11.G4T.FiltdRegs
import ConLecheX86.Prove.F11.G4T.MinorSlotSpec
import ConLecheX86.F2.Prove.F11.TierCall
import X86WP.Loop.Tactic
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassesCtors
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.ClassesCtorsFiltd

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.ClassesCtors.Filtd
open_if_ns ConLecheX86.Prove.F11.G4T.ClassesCtors.Filtd
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.ClassesCtors ConLecheX86.Prove.F11.G4T.ClassesCtors.Filtd

open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11.G4T.ClassesCtors
open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassesCtors (code b5)

/-! ## Cutting the frame's slots -/

section Mem
variable [XHost]

end Mem

/-! ## The region -/

variable [XHost] (T : TierI)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem filtd_region {k : Nat} (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (hk : XInfixAt code k) (nd nO : Nat)
    (hnd : 160 + nO ≤ nd)
    (hms : MinorSlot.minorSlotC.Meets 0 (Kraken.Labels.label! "ib_class_minor_slot"))
    (hop : (openPisEC T nO).Meets 0 (Kraken.Labels.label! "ib_open_pis")) :
    FiltdRegion T L k nd := by
  intro a R ra t G J Fl hjoin s hpre m hmem
  obtain ⟨hbase, hfd⟩ := hpre
  obtain ⟨hsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩ := id hbase
  obtain ⟨⟨-, -, hregs, hrep, hφtop, hslack, hneed, hroomA⟩, hEnv⟩ := id hargs
  obtain ⟨hka, hracc, hxacc, harea⟩ := id hacc
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := by rw [← hs0]; exact hneed
  have harea' : StackArea a.lo t.regs.rsp.toBitVec := by rw [← hs0]; exact harea
  obtain ⟨hsr, hsw⟩ := harea'.guard (slack := 152) (by omega)
  have e152 : t.regs.rsp.toBitVec - BitVec.ofNat 64 152 = s.regs.rsp.toBitVec := by
    rw [hsp]; exact BitVec.add_sub_cancel _ _
  rw [e152] at hsr hsw
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 152) % 2 ^ 64 := by
      rw [hsp]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hb8 : t.regs.rsp.toBitVec - BitVec.ofNat 64 160 = s.regs.rsp.toBitVec - 8#64 := by
    rw [hsp]; apply BitVec.eq_of_toNat_eq
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hst0 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) := by
    rw [← hb8]
    have hbel := harea'.below (n := 160) (by omega)
    exact hbel.guard (slack := 0) (by have := hbel.1; omega)
  have hsa8 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [← hb8]
    exact harea'.below (n := 160) (by omega)
  refine region_enter_at (b := b5a) (M := SepProp.Satisfies (FiltMem T a R ra t G J Fl s.regs.rsp.toBitVec))
    (infix_b5a hk) (label_head (infix_b5a hk) rfl) fall_join hmem ?_
  simp only [FiltMem, ConLecheX86.Prove.F11.G4T.ClassesCtors.FrameC, Slots0, CcKnot, ConLecheX86.Prove.F11.G4T.ClassesCtors.CcCellsOpen, CtorRoom, ConLecheX86.Prove.F11.G4T.ClassesCtors.EsList, ConLecheX86.F2.Prove.F7.KCells, StoreCells2,
    slots_split]
  xstep 4
  ·
    xend
    exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩,
      SepProp.Satisfies.mono (by repeat' first | exact any_last | apply any_tail) hm⟩
  ·
    have hr8ne : (s.regs.r8.toBitVec == 0#64) = false := by assumption
    obtain ⟨hctorf, hcm, hfiltf, hi, hr8, hrax, hewdef, hrtE⟩ := id hfd
    have hewne : Fl.ew ≠ [] := by
      intro h
      rw [h, List.length_nil] at hr8
      have : s.regs.r8.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hr8]; rfl)
      rw [this] at hr8ne; simp at hr8ne
    obtain ⟨j0, aj, e0, esr, hasj, hesj, hctor0, hfilter, htake0, hdrop0, hhead, hj0a, hj0e⟩ :=
      esAddrs_head_of_eq hewdef hewne
    rw [pointsToWords64_head hewne, nfsCellsRO_split' hasj hesj, nfsRO_open,
      show Fl.ew.head! = aj from by rw [← getD_zero_eq_head! hewne]; exact hhead]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc]
    refine wpS_openEx fun nw => ?_
    refine wpS_takePureIn (φ := NfsOK e0 nw ∧ RdOK aj 40)
      (by solve_by_elim (maxDepth := 80) [pure_last, pure_tail, pure_left]) fun hnw => ?_
    obtain ⟨hnfsok, hrdaj⟩ := hnw
    have hrc : RcOK T a G.g := hctorf.2.2.2.2.2.1
    have hrtl : G.g.rt.toNat ≤ a.rl.toNat := hrc.2.2.2.2.2.2.2.1.le2
    have hrtL : a.rt.toNat + 8 * a.a.ms.length ≤ J.L.toNat := hctorf.2.2.2.2.2.2.1
    have hLE : J.L.toNat + 8 + 24 * J.M.ctors.length ≤ Fl.E.toNat := hfiltf.2.2.2.2.1
    have hErt : Fl.E.toNat + 8 + 8 * J.M.nfs.length ≤ G.g.rt.toNat := hfiltf.2.2.2.2.2
    have hrdE : RdOK Fl.E 8 := room_rd hracc (by omega) (by omega)
    have hwrE : WrOK Fl.E (8 + 8 * J.M.nfs.length) := room_wr hracc (by omega) (by omega)
    rw [show (Fl.E ↦₆₄ aj) = (s.regs.rax.toBitVec ↦₆₄ aj) from by rw [hrax]]
    have hrdrax : RdOK s.regs.rax.toBitVec 8 := by rw [hrax]; exact hrdE
    have hnwl : nw.length = 5 := hnfsok.len
    have hjl : J.ys.length < J.M.ctors.length := hfiltf.1
    rw [csRO_open]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc]
    refine wpS_openEx fun cw => ?_
    refine wpS_takePureIn (φ := CsRep J.M.ctors cw ∧ CsLps (LocOf a.a.E J.M) J.M.ctors cw ∧
        RdOK (tmCtors Fl.tm) (8 * cw.length))
      (by solve_by_elim (maxDepth := 80) [pure_last, pure_tail, pure_left]) fun hcs => ?_
    obtain ⟨hcsr, hcslps, hrdC⟩ := hcs
    refine wpS_takePureIn (φ := RdOK a.a.rda 16 ∧ RdOK a.a.SA (24 * a.a.rd.slots.length))
      (by solve_by_elim (maxDepth := 80) [pure_last, pure_tail, pure_left]) fun hrd => ?_
    obtain ⟨hrda16, hrdSA⟩ := hrd
    have hcwl : cw.length = 3 * J.M.ctors.length := hcsr.1
    have hjct : J.M.ctors[J.ys.length]? = some Fl.ct := hfiltf.2.1
    have h24 : 24 * J.ys.length < 2 ^ 64 := by have := Fl.E.isLt; omega
    have hcsix : BitVec.setWidth 32 (cw.getD ((BitVec.ofNat 64 (24 * J.ys.length)).toNat / 8) 0#64 >>>
        (8 * ((BitVec.ofNat 64 (24 * J.ys.length)).toNat % 8))) = lo32 cw (3 * J.ys.length) := by
      have he : (BitVec.ofNat 64 (24 * J.ys.length)).toNat = 24 * J.ys.length := by
        simp only [BitVec.toNat_ofNat]; omega
      rw [he, show 24 * J.ys.length / 8 = 3 * J.ys.length from by omega,
        show 24 * J.ys.length % 8 = 0 from by omega]
      simp only [Nat.mul_zero, BitVec.ushiftRight_zero, lo32]
    have hname : Fl.ct.1.name < 2 ^ 32 := by
      rw [← csRep_name hcsr hjct]; exact (lo32 cw (3 * J.ys.length)).isLt
    have hnf32 : Fl.ct.2 < 2 ^ 32 := by
      rw [← csRep_nf hcsr hjct]; exact (lo32 cw (3 * J.ys.length + 1)).isLt
    have hms32 : a.a.ms.length < 2 ^ 32 := hregs.2.2.2.2.2.1
    have hfits : MinorSlot.RdFits a.a.rd a.a.Ps := hregs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hc32 : G.cw.length < 2 ^ 32 := Nat.lt_trans hctorf.1 hms32
    have hrbx : s.regs.rbx.toBitVec.toNat = G.cw.length := hctorf.2.2.2.2.2.2.2.1
    xrun hk
    have hbtN : s.regs.rsp.toBitVec.toNat + 152 = t.regs.rsp.toBitVec.toNat := by
      have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 152) % 2 ^ 64 := by
        rw [hsp]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := s.regs.rsp.toBitVec.isLt
      have := t.regs.rsp.toBitVec.isLt
      omega
    have hloN : a.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
    have hsplit : memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat)
        = memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
          memRegion a.lo (s.regs.rsp.toBitVec.toNat - 8 - a.lo.toNat) :=
      memRegion_split_below (n := 8) hloN
    refine wpS_pre (P' := MinorSlot.RdRO a.a.rda a.a.rd a.a.ncls a.a.SA a.a.RC a.a.Ps ∗ _)
      (by solve_by_elim (maxDepth := 80) [pick_here, pick_next]) ?_
    xcallHe hms with
      (⟨a.a.rda, a.a.rd, a.a.ncls, a.a.SA, a.a.RC, a.a.Ps, G.cw.length, Fl.ct.1.name⟩ :
        MinorSlot.Args) (frame := F1)
    case hd => decide
    case hal => exact hal0
    case hdf => exact hdf
    case hstk => show StackAt 0 (s.regs.rsp.toBitVec - 8#64); exact hst0
    case hmem =>
      simp only [MinorSlot.minorSlotC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        memRegion_zero]
      rw [hsplit]
      xent
    case hacc =>
      simp only [MinorSlot.minorSlotC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hrda16, hrdSA⟩
    case hargs =>
      simp only [MinorSlot.minorSlotC, MinorSlot.ArgRegs, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      refine ⟨⟨by first | rfl | assumption, ?_, hc32, ?_, hname⟩, hfits⟩
      · exact MinorSlot.low32_ofNat (ofNat_of_toNat hrbx)
      · refine MinorSlot.low32_ofNat (ofNat_setWidth64_of_toNat ?_)
        rw [hcsix]; exact csRep_name hcsr hjct
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ ?_
        (SepProp.Satisfies.mono (by repeat' first | exact any_last | apply any_tail) hm')))
      · first
          | exact h14
          | (simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]; exact h14)
          | (rw [F7.callEntry_r14]; exact h14)
      · first
          | exact h15
          | (simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]; exact h15)
          | (rw [F7.callEntry_r15]; exact h15)
      · simpa only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] using hkept
    case hret =>
      intro s1 hres1
      simp only [MinorSlot.minorSlotC, callEntry, afterCall, MachineData.noMem, Reg64s.get64,
        Reg64s.set64, memRegion_zero, emp_sepConj] at hres1
      obtain ⟨⟨sl, ihs, hslot, hmodel, hPval, hMval⟩, hut⟩ := hres1
      have hhdr : a.a.hdr.length = shWords := hregs.2.2.2.2.2.2.1
      have hshk : ShK a.a.p a.a.hdr := hregs.2.2.2.2.2.2.2.1
      have hshnp : ShNP a.a.p a.a.hdr := hregs.2.2.2.2.2.2.2.2.1
      have hpk32 : a.a.p.nP + a.a.p.k < 2 ^ 32 := hregs.2.2.2.2.2.2.2.2.2.2.2.1
      have hb0 : (0 : Nat) < a.a.hdr.length := shape_bound0 hhdr
      have hb1 : (1 : Nat) < a.a.hdr.length := shape_bound1 hhdr
      have hnfb : 3 * J.ys.length + 1 < cw.length := csRep_nf_bound hcsr hjct
      have hty32 : e0.ty < 2 ^ 32 := by rw [← hnfsok.ty]; exact (lo32 nw 4).isLt
      rw [shapeRO_open]
      simp only [sepConj_assoc]
      refine wpS_takePureIn (φ := RdOK a.a.pa (8 * a.a.hdr.length) ∧
          RdOK (shMembers a.a.hdr) (8 * a.a.mws.length))
        (by solve_by_elim (maxDepth := 80) [pure_last, pure_tail, pure_left]) fun hsh => ?_
      obtain ⟨hrdpa, hrdmw⟩ := hsh
      have hcs8 : tmCtors Fl.tm + BitVec.ofNat 64 (8 * (3 * J.ys.length + 1))
          = tmCtors Fl.tm + BitVec.ofNat 64 (24 * J.ys.length) + 8#64 := by
        rw [addr_step]
        congr 2
        omega
      rw [ro_cell157 (tmCtors Fl.tm) cw (3 * J.ys.length + 1) hnfb, hcs8]
      xrun hk
      first
        | rw [← hcs8, ← ro_cell157 (tmCtors Fl.tm) cw (3 * J.ys.length + 1) hnfb]
        | rw [← ro_cell157 (tmCtors Fl.tm) cw (3 * J.ys.length + 1) hnfb]
        | (rw [show tmCtors Fl.tm + BitVec.ofNat 64 (24 * J.ys.length + 8)
                  = tmCtors Fl.tm + BitVec.ofNat 64 (8 * (3 * J.ys.length + 1)) from by
                congr 2
                omega,
              ← ro_cell157 (tmCtors Fl.tm) cw (3 * J.ys.length + 1) hnfb])
        | skip
      have hrtge : a.rt.toNat ≤ G.g.rt.toNat := hrc.2.2.2.2.2.2.1
      have hracc' : IbRoomAcc a.S G.g.rt a.rl := by
        refine ⟨hracc.1, hracc.2.1, hracc.2.2.1, hracc.2.2.2.within ?_⟩
        rw [sub_toNat hrtge]; omega
      have hbt : s.regs.rsp.toBitVec.toNat + 152 = t.regs.rsp.toBitVec.toNat := by
        have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 152) % 2 ^ 64 := by
          rw [hsp]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        have := s.regs.rsp.toBitVec.isLt
        have := t.regs.rsp.toBitVec.isLt
        omega
      refine wpS_callIE T (F := ?F2) (by xtgt) hop (opArgs T a G J Fl e0) ?hmem' ?h14' ?h15'
        ?hregs' ?hxargs' ?hrep' ?htop' ?hlo' ?hneed' ?hroom' ?hacc' ?hracc' ?hxacc' ?harea' ?hal'
        ?hdf' ?hret' ?hend'
      case hmem' =>
        simp only [opArgs, IAt, CcKnot, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, openPisIC, openPisEC, ibEC, ibC,
          SepProp.emp_sepConj, afterCall, Reg64s.get64, Reg64s.set64]
        rw [hsplit]
        xent
      case h14' => first | (rw [h14]; exact hS) | assumption
      case h15' => first | (rw [h15]; exact hB) | assumption
      case hxargs' => trivial
      case hrep' => exact hrc.1
      case htop' => exact Nat.le_trans hrc.2.2.2.2.1 hφtop
      case hlo' => exact hslack
      case hneed' => simp only [opArgs, openPisEC, openPisIC, ibEC, ibC]; omega
      case hroom' => exact hrc.2.2.2.2.2.2.2.1
      case hacc' => exact hrc.2.2.1
      case hracc' => exact hracc'
      case hxacc' => trivial
      case harea' =>
        first
          | exact hsa8
          | exact hst0
      case hal' => exact hal0
      case hdf' => first | exact hdf | assumption | rfl
      case hend' =>
        intro ra2 a2 s2 hg2 hm2
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg2 ?_ ?_ ?_
          (SepProp.Satisfies.mono (by repeat' first | exact any_last | apply any_tail) hm2)))
        · first
            | exact h14
            | (simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
               exact h14)
        · first
            | exact h15
            | (simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
               exact h15)
        · first
            | exact hkept
            | simpa only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
                using hkept
      case hregs' =>
        have hMs : MsLive a.σ.store a.a.ms := hregs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hM : a.a.ms[G.cw.length]? = some J.M := hctorf.2.1
        have hlive : LiveE G.g.σ.store e0.ty :=
          MsLive.nfs_ty_ext hMs hM (List.mem_of_getElem? hesj) hrc.2.2.2.1
        refine opArgs_args T a G J Fl e0 ?_ hnf32 ?_ hty32 ?_ hlive
        · first
            | exact fdr_nf_ofNat hcsr hjct
            | (simp only [BitVec.ushiftRight_zero]; exact fdr_nf_ofNat hcsr hjct)
            | exact fdr_rdi_of hcsr hjct (by omega)
        · first
            | exact fdr_ty_ofNat hnfsok
            | (simp only [BitVec.ushiftRight_zero]; exact fdr_ty_ofNat hnfsok)
            | exact fdr_rsi_of hnfsok
        ·
          simp only [BitVec.ushiftRight_zero]
          rw [BitVec.add_comm]
          exact fdr_shape_sum hshk hshnp hpk32
      case hret' =>
        intro s2 v σ2 x2 φ2 rt2 hmo hres hrep2 hgeom2 hacc2 hext2 hφ2 hext2_pk hrtle2 hroom2 henv2
        xrun hk
        ·
          xend
          refine Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, ?_, ?_, ?_, ?_⟩,
            SepProp.Satisfies.mono (by repeat' first | exact any_last | apply any_tail) hm⟩
          · first
              | exact h14
              | (simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
                 exact h14)
          · first
              | exact h15
              | (simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
                 exact h15)
          · first | rfl | exact hdf
          · first
              | exact hkept
              | simpa only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
                  using hkept
        ·
          obtain ⟨fvs, rr, rfl⟩ := opArgs_some hres (by
            intro hz
            have hnz : (s2.regs.rax.toBitVec == 0#64) = false := by assumption
            rw [show s2.regs.rax.toBitVec = 0#64 from hz] at hnz
            simp at hnz)
          have hr0 : rr ≠ 0 := by
            intro h0
            have hnz : (s2.regs.rax.toBitVec == 0#64) = false := by assumption
            rw [show s2.regs.rax.toBitVec = 0#64 from
                  BitVec.eq_of_toNat_eq
                    (by simp [show s2.regs.rax.toBitVec.toNat = rr from hres.1, h0])] at hnz
            simp at hnz
          simp only [IAt, opArgs, openPisEC, openPisIC, ibEC, ibC]
          refine wpS_takePureIn (φ := fvs.length = Fl.ct.2)
            (by first
                | exact pure_tail (pure_tail (pure_tail (pure_left (pure_tail pure_last))))
                | exact pure_tail (pure_tail (pure_tail (pure_left pure_last)))
                | exact pure_tail (pure_tail (pure_tail (pure_tail pure_last)))
                | exact pure_tail (pure_tail (pure_tail pure_last))
                | exact pure_tail (pure_tail (pure_left (pure_tail pure_last)))
                | solve_by_elim (maxDepth := 10) [pure_last, pure_tail, pure_left]) fun hlen => ?_
          refine wpS_nil fun mJ hmJ => ?_
          have hroomb := by
            first
              | exact sat_pure (SepProp.Satisfies.mono
                  (pure_tail (pure_tail (pure_tail (pure_left (pure_tail pure_last))))) hmJ)
              | exact sat_pure (SepProp.Satisfies.mono
                  (pure_tail (pure_tail (pure_tail (pure_left (pure_tail (pure_tail pure_last)))))) hmJ)
              | exact sat_pure (SepProp.Satisfies.mono
                  (pure_tail (pure_tail (pure_tail (pure_left (pure_tail (pure_tail (pure_tail
                    pure_last))))))) hmJ)
          refine hjoin ⟨σ2, x2, φ2, rt2⟩
            ⟨e0, esr, sl, ihs, a.a.Ps.getD sl 0#64, fvs, rr, s2.regs.rdx.toBitVec⟩ _ ?hpre ?hmemJ
          case hmemJ =>
            refine SepProp.Satisfies.mono (Entails.trans ?hperm
              (joinMem_of (cw := cw) (nw := nw)
                (v64 := s.regs.r8.toBitVec) (v72 := s1.regs.rax.toBitVec) (v80 := s1.regs.rdx.toBitVec)
                (v104 := BitVec.setWidth 64 (BitVec.setWidth 32 (nw.getD 4 0#64 >>> 0)))
                (W := ⌜fvs.length = Fl.ct.2⌝ ∗
                  RoomWith G.g.rt rt2 s2.regs.rdx.toBitVec (4 * fvs.length)
                    (IbList s2.regs.rdx.toBitVec (fvs.map (BitVec.ofNat 32))))
                (Entails.refl _)
                (pure_elim fun _ => by
                  first
                    | (rw [← hrtE]; exact Entails.refl _)
                    | exact Entails.refl _)
                (by exact hr8) (by exact hPval) (by exact hMval)
                (by first
                      | (rw [BitVec.ushiftRight_zero, setWidth64_32_toNat]; exact hnfsok.ty)
                      | (rw [setWidth64_32_toNat]; exact hnfsok.ty)
                      | exact hnfsok.ty)
                hasj hesj hewne
                (by first | exact hhead | (rw [← getD_zero_eq_head! hewne]; exact hhead)))) hmJ
            case hperm =>
              have hcs16 : tmCtors Fl.tm + BitVec.ofNat 64 (24 * J.ys.length) + 8#64 + 8#64
                  = tmCtors Fl.tm + BitVec.ofNat 64 (24 * J.ys.length) + 16#64 := by
                first
                  | simp [BitVec.add_assoc]
                  | (rw [BitVec.add_assoc]; rfl)
                  | (rw [addr_step]; congr 1; omega)
              simp only [JoinOpen, CcKnot, MinorSlot.minorSlotC, sepConj_assoc]
              rw [shapeRO_open, ro_cell157 (tmCtors Fl.tm) cw (3 * J.ys.length + 1) hnfb, hcs8, hcs16]
              simp only [sepConj_assoc]
              first
                | rw [hrax]
                | skip
              xent
          case hpre =>
            exact joinPre_of_call T L nd a t G J Fl hbase hctorf hcm hfiltf hi hewdef hrtE
              rfl rfl rfl rfl hkept rfl rfl rfl rfl hrep2 hgeom2 hacc2 hext2 hφ2 hext2_pk hrtle2 hroom2 henv2
              (opArgs_out T a G J Fl e0 hres hlen rfl hrtE hroomb.1 hroomb.2)
              hslot rfl hfits hfilter hr0 (@hmodel RState T.I) hmo

end ConLecheX86.F2.Prove.F11.G4T.ClassesCtors.Filtd
