import ConLecheX86.F2.Prove.F11.DabsBGo152Cuts
import ConLecheX86.F2.Prove.F11.DabsArms
import ConLecheX86.F2.Prove.F11.DabsGo152Arms
import ConLecheX86.F2.Prove.F11.DabsGo152Cuts
import ConLecheX86.F2.Prove.F11.DabsModel
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DabsTa152

open Kraken.X64

open Kraken.X64
set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1600000

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Link
open ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)
namespace ConLecheX86.F2.Prove.F11.TargetAbsB

open ConLecheX86.F2.Prove.F11.TargetAbs (HolesLive HolesLive.ext handle_lt32 taw taw_app taw_grows taw_lam taw_pi)
open ConLecheX86.F2.Prove.F11.TargetAbs.Go152 (any_absorb g2_widen grow_trans wpS_open2 wpS_open4)
open ConLecheX86.F2.Prove.F11.TargetAbs.Ta152 (wpS_open4)

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.TargetAbs
namespace Go152

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.Code.IbTargetAbsB (code)
variable {names : List Handle} {lvls : Handle} {holes : List Handle}

variable [XHost]

/-- **The app arm** (`ib_target_abs_go__app`): the two children are walked in order (the first result parked in
`r12`), then `st_mk_app` builds the node; the memo area of the second walk is the one the put writes into. -/
theorem r_app {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm n : Nat) (hkeep : TablesKeep2 V)
    (happ : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (ih : (goCn V dm n).Meets 0 (Kraken.Labels.label! "ib_target_abs_go_b"))
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dm (n + 1) x R ra t).Region ((goC V dm).Outcome 0 x R ra t) .armApp := by
  xenter hk
  obtain ⟨⟨hsp, hbx, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hlim, hn1⟩, f, a, hv⟩ := hpre
  obtain ⟨hctx, hok, hvok, hn32, hve, hmsn, hpk32, hlv32, hhv60, hhl, hwl, hwb, hmok, hmst, hslack⟩ :=
    id hargs
  obtain ⟨hsa, hva, hW, hrctx, hrms, hrhl, hSA⟩ := id hacc
  have hwf := hok.wf
  have har := hok.arena
  rw [← h14, ← h15] at hsa
  rw [← h14] at hva
  have hAW : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hS : WrOK s.regs.r14.toBitVec 4096 := hsa.1
  have hr8 := t.regs.rsp.toBitVec.isLt
  have hlolo : x.lo.toNat ≤ t.regs.rsp.toBitVec.toNat := hSA.1
  have hlo : x.lo.toNat + 48 + dm ≤ t.regs.rsp.toBitVec.toNat := by lia
  have h48 : (t.regs.rsp.toBitVec - 48#64).toNat = t.regs.rsp.toBitVec.toNat - 48 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsp8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsp8' : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hbxN : s.regs.rbx.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := by rw [hbx]
  obtain ⟨hs1, hs2⟩ := viewE_span hok.wf2 har hv
  have hs2' : t.regs.rdi.toBitVec.toNat + 3 ≤ x.img.us.length := hs2
  have htop : t.regs.rdi.toBitVec.toNat + 3 ≤ x.img.top := by
    obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
    have h2 := (hwf.span _ ent he).2
    rw [hn] at h2
    rw [hok.top]
    exact h2
  obtain ⟨hw1, hw2⟩ : x.img.us.getD (t.regs.rdi.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 f ∧
      x.img.us.getD (t.regs.rdi.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 a := viewE_fields har hv
  have hd2 := Link.decodeE_isSome_of_view hwf hv
  rw [Link.decodeE_of_view hwf hv] at hd2
  have hfd : (x.st.decodeE f).isSome := ((opt2_isSome_iff _ _ _).1 hd2).1
  have had : (x.st.decodeE a).isSome := ((opt2_isSome_iff _ _ _).1 hd2).2
  obtain ⟨hfs, has, hf3, ha3⟩ := echild2 hwf hv (Or.inl rfl)
  have hf3' : (f : Nat) + 3 ≤ t.regs.rdi.toBitVec.toNat := hf3
  have ha3' : (a : Nat) + 3 ≤ t.regs.rdi.toBitVec.toNat := ha3
  simp only [Handle] at hf3' ha3'
  have hfN : (BitVec.ofNat 64 f).toNat = f := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have haN : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have hw1' : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 f := by rw [hbxN]; exact hw1
  have hw2' : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by rw [hbxN]; exact hw2
  have hbx3 : s.regs.rbx.toBitVec.toNat + 3 ≤ x.img.us.length := by rw [hbxN]; exact hs2'
  have hbxtop : s.regs.rbx.toBitVec.toNat + 3 ≤ x.img.top := by rw [hbxN]; exact htop
  simp only [MissMem, StoreCells2, WalkCells]
  rw [← h14, ← h15]
  xrun hk
  rw [hw1', g2_widen (by lia)]
  xcallHe ih with x (frame := F)
  case hd => lia
  case hmem =>
    simp only [goCn, goC, StoreCells2, WalkCells, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => xnormt; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => xn hdf
  case hargs =>
    simp only [goCn, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨by rw [h13]; exact hctx, hok, hvok, ?_, ?_, hmsn, hpk32, hlv32, hhv60, hhl, hwl, hwb,
      hmok, hmst, hslack⟩, ?_⟩
    · rw [hfN]; lia
    · rw [hfN]; exact hfd
    · rw [hfN]; lia
  case hacc =>
    simp only [goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp8']
    exact ⟨hsa, hva, hW, hrctx, hrms, hrhl, hSA.below (by lia)⟩
  case hstk =>
    simp only [Reg64s.get64]
    rw [hsp8']
    exact (hSA.below (n := 48) (by lia)).guard (by rw [h48]; lia)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
    refine Runs.done (Or.inl (go_end hg ?_))
    repeat (replace hm' := any_absorb hm')
    exact hm'
  case hret =>
    intro s' hres
    refine wpS_open4 (fun st1 img1 vi1 ws1 hφ => ?_)
    obtain ⟨hrun1, hok1, hvok1, hva1, hgr1, hl1, hmok1, hmst1, hlive1⟩ := hφ
    simp only [StoreCells2, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
    have hres1 : s'.regs.rax.toBitVec.toNat < 2 ^ 32 := by
      have h := hres; simp only [goCn, goC] at h; xnorm_at h; exact h
    have hrun1' : taw x.names x.lvls x.holes f x.st = some (s'.regs.rax.toBitVec.toNat, st1) := by
      rw [← hfN]; exact hrun1
    have hgt1 := taw_grows x.names x.lvls x.holes f x.st _ st1 hwf hhl hfd hrun1'
    have hfv1 : img1.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by
      rw [← hw2']; exact hgr1.old _ (by lia)
    have hlen1 : img1.us.length = x.img.us.length := hgr1.len
    have hbx31 : s.regs.rbx.toBitVec.toNat + 3 ≤ img1.us.length := by rw [hlen1]; exact hbx3
    have hAW1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hlen1]; exact hsa.2.1
    have had1 : (st1.decodeE a).isSome := isSome_ext hgt1.2.1 had
    have hhl1 : HolesLive x.holes st1 := HolesLive.ext hhl hgt1.2.1
    have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
      StoreAcc2.of_geom hsa hlen1 hgr1.tabs hgr1.keep
    xrun hk
    rw [hfv1, g2_widen (by lia)]
    xcallHe ih with ({ x with st := st1, img := img1, vi := vi1, ws := ws1 } : GoArgs V) (frame := F2)
    case hd => lia
    case hmem =>
      simp only [goCn, goC, StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbsB.GoArgs.ctxCells, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal => xnormt; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => xnormt; try rfl
    case hargs =>
      simp only [goCn, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨by rw [h13]; exact hctx, hok1, hvok1, ?_, ?_, hmsn, hpk32, hlv32, hhv60, hhl1, hl1, hwb,
        hmok1, hmst1, hslack⟩, ?_⟩
      · rw [haN]; lia
      · rw [haN]; exact had1
      · rw [haN]; lia
    case hacc =>
      simp only [goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp8']
      exact ⟨hsa1, hva1, hW, hrctx, hrms, hrhl, hSA.below (by lia)⟩
    case hstk =>
      simp only [Reg64s.get64]
      rw [hsp8']
      exact (hSA.below (n := 48) (by lia)).guard (by rw [h48]; lia)
    case hend =>
      intro ra' a' s'' hends hm'
      have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
        ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      refine Runs.done (Or.inl (go_end hg ?_))
      repeat (replace hm' := any_absorb hm')
      exact hm'
    case hret =>
      intro s2 hres2
      refine wpS_open4 (fun st2 img2 vi2 ws2 hφ2 => ?_)
      obtain ⟨hrun2, hok2, hvok2, hva2, hgr2, hl2, hmok2, hmst2, hlive2⟩ := hφ2
      simp only [StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbsB.GoArgs.ctxCells, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
      have hres2' : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := by
        have h := hres2; simp only [goCn, goC] at h; xnorm_at h; exact h
      have hrun2' : taw x.names x.lvls x.holes a st1 = some (s2.regs.rax.toBitVec.toNat, st2) := by
        rw [← haN]; exact hrun2
      have hgt2 := taw_grows x.names x.lvls x.holes a st1 _ st2 hgt1.1 hhl1 had1 hrun2'
      have hlen2 : img2.us.length = img1.us.length := hgr2.len
      have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img2 :=
        StoreAcc2.of_geom hsa1 hlen2 hgr2.tabs hgr2.keep
      have hfd2 : (st2.decodeE s'.regs.rax.toBitVec.toNat).isSome := isSome_ext hgt2.2.1 hgt1.2.2
      xrun hk
      xcallHe happ with
        (⟨st2, img2, s'.regs.rax.toBitVec.toNat, s2.regs.rax.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args)
        (frame := F3)
      case hd => lia
      case hmem =>
        simp only [MkApp.mkAppC2, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
        xent
      case hal => xnormt; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => xnormt; try rfl
      case hacc =>
        simp only [MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact hsa2
      case hstk =>
        simp only [Reg64s.get64]
        rw [hsp8']
        exact (hSA.below (n := 48) (by lia)).guard (by rw [h48]; lia)
      case hargs =>
        simp only [MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hok2, hfd2, hgt2.2.2, ?_, ?_⟩
        · xnormt
          simp only [BitVec.toNat_setWidth]
          lia
        · xnormt
          simp only [BitVec.toNat_setWidth]
          lia
      case hend =>
        intro ra' a' s'' hends hm'
        have hg : ConLecheX86.Prove.Exit.GiveUpAt t a' s'' := by
          refine ⟨Or.inr (Or.inr hends.1), ?_, ?_, hends.2.2.2.2.1, ?_⟩
          · rw [hends.2.2.1]; xn h14
          · rw [hends.2.2.2.1]; xn h15
          · exact ConLecheX86.Prove.Exit.kept_trans
              ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
              hends.2.2.2.2.2
        refine Runs.done (Or.inl (go_end hg ?_))
        repeat (replace hm' := any_absorb hm')
        exact hm'
      case hret =>
        intro s3 _
        refine wpS_open2 (fun st3 img3 hψ => ?_)
        obtain ⟨hmk, hok3, hgr3'⟩ := hψ
        simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [hsp8']
        xrun hk
        have hmk' : st2.mkApp s'.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat =
            some (s3.regs.rax.toBitVec.toNat, st3) := by
          have h := hmk; xnorm_at h; exact h
        obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 hfd2
        obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 hgt2.2.2
        obtain ⟨hwf3, hX3, hdec3⟩ := ConLecheX86.Link.mkApp2_spec hgt2.1 hef hea hmk'
        have hrun3 : taw x.names x.lvls x.holes t.regs.rdi.toBitVec.toNat x.st =
            some (s3.regs.rax.toBitVec.toNat, st3) :=
          taw_app hv (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hf3')
            (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) ha3') hrun1' hrun2' hmk'
        have hres3 : s3.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hwf3 (by rw [hdec3]; rfl)
        xcutm (Cut.out st3 img3 vi2 ws2)
        · rw [cuts_pre_out]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hlim, ?_, ?_, hok3, ?_, ?_,
            grow_trans (grow_trans hgr1 hgr2) hgr3', ?_⟩
          · xnormt; rw [hsp]
          · xn h13
          · xn h14
          · xn h15
          · xnormt; try rfl
          · refine ⟨?_, ?_, ?_, ?_⟩
            · xn hkept.1
            · xn hkept.2.1
            · xn hkept.2.2.1
            · xn hkept.2.2.2
          · xn hrun3
          · xnormt; lia
          · exact hkeep.app hmk' hok2 hok3 hgr3' hvok2
          · rw [← h14]; exact hva2
          · exact AfterW.ext ⟨hl2, hmok2, hmst2,
              fun kk hk16 hkk => LiveFrom.trans (hlive1 kk hk16 hkk) (hlive2 kk hk16 hkk)⟩
              hgt2.1 (HolesLive.ext hhl1 hgt2.2.1) hX3 hwf3
        · rw [cuts_mem_out]
          simp only [MissMem, StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbsB.GoArgs.ctxCells]
          rw [← h14, ← h15]
          xsep hm
        · show 0 < 1
          decide

/-- **The lam arm** (`ib_target_abs_go__lam`): the app arm's proof with `st_mk_lam` and `taw_lam`. -/
theorem r_lam {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm n : Nat) (hkeep : TablesKeep2 V)
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (ih : (goCn V dm n).Meets 0 (Kraken.Labels.label! "ib_target_abs_go_b"))
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dm (n + 1) x R ra t).Region ((goC V dm).Outcome 0 x R ra t) .armLam := by
  xenter hk
  obtain ⟨⟨hsp, hbx, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hlim, hn1⟩, f, a, hv⟩ := hpre
  obtain ⟨hctx, hok, hvok, hn32, hve, hmsn, hpk32, hlv32, hhv60, hhl, hwl, hwb, hmok, hmst, hslack⟩ :=
    id hargs
  obtain ⟨hsa, hva, hW, hrctx, hrms, hrhl, hSA⟩ := id hacc
  have hwf := hok.wf
  have har := hok.arena
  rw [← h14, ← h15] at hsa
  rw [← h14] at hva
  have hAW : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hS : WrOK s.regs.r14.toBitVec 4096 := hsa.1
  have hr8 := t.regs.rsp.toBitVec.isLt
  have hlolo : x.lo.toNat ≤ t.regs.rsp.toBitVec.toNat := hSA.1
  have hlo : x.lo.toNat + 48 + dm ≤ t.regs.rsp.toBitVec.toNat := by lia
  have h48 : (t.regs.rsp.toBitVec - 48#64).toNat = t.regs.rsp.toBitVec.toNat - 48 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsp8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsp8' : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hbxN : s.regs.rbx.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := by rw [hbx]
  obtain ⟨hs1, hs2⟩ := viewE_span hok.wf2 har hv
  have hs2' : t.regs.rdi.toBitVec.toNat + 3 ≤ x.img.us.length := hs2
  have htop : t.regs.rdi.toBitVec.toNat + 3 ≤ x.img.top := by
    obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
    have h2 := (hwf.span _ ent he).2
    rw [hn] at h2
    rw [hok.top]
    exact h2
  obtain ⟨hw1, hw2⟩ : x.img.us.getD (t.regs.rdi.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 f ∧
      x.img.us.getD (t.regs.rdi.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 a := viewE_fields har hv
  have hd2 := Link.decodeE_isSome_of_view hwf hv
  rw [Link.decodeE_of_view hwf hv] at hd2
  have hfd : (x.st.decodeE f).isSome := ((opt2_isSome_iff _ _ _).1 hd2).1
  have had : (x.st.decodeE a).isSome := ((opt2_isSome_iff _ _ _).1 hd2).2
  obtain ⟨hfs, has, hf3, ha3⟩ := echild2 hwf hv (Or.inr (Or.inl rfl))
  have hf3' : (f : Nat) + 3 ≤ t.regs.rdi.toBitVec.toNat := hf3
  have ha3' : (a : Nat) + 3 ≤ t.regs.rdi.toBitVec.toNat := ha3
  simp only [Handle] at hf3' ha3'
  have hfN : (BitVec.ofNat 64 f).toNat = f := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have haN : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have hw1' : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 f := by rw [hbxN]; exact hw1
  have hw2' : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by rw [hbxN]; exact hw2
  have hbx3 : s.regs.rbx.toBitVec.toNat + 3 ≤ x.img.us.length := by rw [hbxN]; exact hs2'
  have hbxtop : s.regs.rbx.toBitVec.toNat + 3 ≤ x.img.top := by rw [hbxN]; exact htop
  simp only [MissMem, StoreCells2, WalkCells]
  rw [← h14, ← h15]
  xrun hk
  rw [hw1', g2_widen (by lia)]
  xcallHe ih with x (frame := F)
  case hd => lia
  case hmem =>
    simp only [goCn, goC, StoreCells2, WalkCells, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => xnormt; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => xn hdf
  case hargs =>
    simp only [goCn, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨by rw [h13]; exact hctx, hok, hvok, ?_, ?_, hmsn, hpk32, hlv32, hhv60, hhl, hwl, hwb,
      hmok, hmst, hslack⟩, ?_⟩
    · rw [hfN]; lia
    · rw [hfN]; exact hfd
    · rw [hfN]; lia
  case hacc =>
    simp only [goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp8']
    exact ⟨hsa, hva, hW, hrctx, hrms, hrhl, hSA.below (by lia)⟩
  case hstk =>
    simp only [Reg64s.get64]
    rw [hsp8']
    exact (hSA.below (n := 48) (by lia)).guard (by rw [h48]; lia)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
    refine Runs.done (Or.inl (go_end hg ?_))
    repeat (replace hm' := any_absorb hm')
    exact hm'
  case hret =>
    intro s' hres
    refine wpS_open4 (fun st1 img1 vi1 ws1 hφ => ?_)
    obtain ⟨hrun1, hok1, hvok1, hva1, hgr1, hl1, hmok1, hmst1, hlive1⟩ := hφ
    simp only [StoreCells2, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
    have hres1 : s'.regs.rax.toBitVec.toNat < 2 ^ 32 := by
      have h := hres; simp only [goCn, goC] at h; xnorm_at h; exact h
    have hrun1' : taw x.names x.lvls x.holes f x.st = some (s'.regs.rax.toBitVec.toNat, st1) := by
      rw [← hfN]; exact hrun1
    have hgt1 := taw_grows x.names x.lvls x.holes f x.st _ st1 hwf hhl hfd hrun1'
    have hfv1 : img1.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by
      rw [← hw2']; exact hgr1.old _ (by lia)
    have hlen1 : img1.us.length = x.img.us.length := hgr1.len
    have hbx31 : s.regs.rbx.toBitVec.toNat + 3 ≤ img1.us.length := by rw [hlen1]; exact hbx3
    have hAW1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hlen1]; exact hsa.2.1
    have had1 : (st1.decodeE a).isSome := isSome_ext hgt1.2.1 had
    have hhl1 : HolesLive x.holes st1 := HolesLive.ext hhl hgt1.2.1
    have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
      StoreAcc2.of_geom hsa hlen1 hgr1.tabs hgr1.keep
    xrun hk
    rw [hfv1, g2_widen (by lia)]
    xcallHe ih with ({ x with st := st1, img := img1, vi := vi1, ws := ws1 } : GoArgs V) (frame := F2)
    case hd => lia
    case hmem =>
      simp only [goCn, goC, StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbsB.GoArgs.ctxCells, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal => xnormt; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => xnormt; try rfl
    case hargs =>
      simp only [goCn, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨by rw [h13]; exact hctx, hok1, hvok1, ?_, ?_, hmsn, hpk32, hlv32, hhv60, hhl1, hl1, hwb,
        hmok1, hmst1, hslack⟩, ?_⟩
      · rw [haN]; lia
      · rw [haN]; exact had1
      · rw [haN]; lia
    case hacc =>
      simp only [goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp8']
      exact ⟨hsa1, hva1, hW, hrctx, hrms, hrhl, hSA.below (by lia)⟩
    case hstk =>
      simp only [Reg64s.get64]
      rw [hsp8']
      exact (hSA.below (n := 48) (by lia)).guard (by rw [h48]; lia)
    case hend =>
      intro ra' a' s'' hends hm'
      have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
        ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      refine Runs.done (Or.inl (go_end hg ?_))
      repeat (replace hm' := any_absorb hm')
      exact hm'
    case hret =>
      intro s2 hres2
      refine wpS_open4 (fun st2 img2 vi2 ws2 hφ2 => ?_)
      obtain ⟨hrun2, hok2, hvok2, hva2, hgr2, hl2, hmok2, hmst2, hlive2⟩ := hφ2
      simp only [StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbsB.GoArgs.ctxCells, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
      have hres2' : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := by
        have h := hres2; simp only [goCn, goC] at h; xnorm_at h; exact h
      have hrun2' : taw x.names x.lvls x.holes a st1 = some (s2.regs.rax.toBitVec.toNat, st2) := by
        rw [← haN]; exact hrun2
      have hgt2 := taw_grows x.names x.lvls x.holes a st1 _ st2 hgt1.1 hhl1 had1 hrun2'
      have hlen2 : img2.us.length = img1.us.length := hgr2.len
      have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img2 :=
        StoreAcc2.of_geom hsa1 hlen2 hgr2.tabs hgr2.keep
      have hfd2 : (st2.decodeE s'.regs.rax.toBitVec.toNat).isSome := isSome_ext hgt2.2.1 hgt1.2.2
      xrun hk
      xcallHe hlam with
        (⟨st2, img2, s'.regs.rax.toBitVec.toNat, s2.regs.rax.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args)
        (frame := F3)
      case hd => lia
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
        xent
      case hal => xnormt; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => xnormt; try rfl
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact hsa2
      case hstk =>
        simp only [Reg64s.get64]
        rw [hsp8']
        exact (hSA.below (n := 48) (by lia)).guard (by rw [h48]; lia)
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hok2, hfd2, hgt2.2.2, ?_, ?_⟩
        · xnormt
          simp only [BitVec.toNat_setWidth]
          lia
        · xnormt
          simp only [BitVec.toNat_setWidth]
          lia
      case hend =>
        intro ra' a' s'' hends hm'
        have hg : ConLecheX86.Prove.Exit.GiveUpAt t a' s'' := by
          refine ⟨Or.inr (Or.inr hends.1), ?_, ?_, hends.2.2.2.2.1, ?_⟩
          · rw [hends.2.2.1]; xn h14
          · rw [hends.2.2.2.1]; xn h15
          · exact ConLecheX86.Prove.Exit.kept_trans
              ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
              hends.2.2.2.2.2
        refine Runs.done (Or.inl (go_end hg ?_))
        repeat (replace hm' := any_absorb hm')
        exact hm'
      case hret =>
        intro s3 _
        refine wpS_open2 (fun st3 img3 hψ => ?_)
        obtain ⟨hmk, hok3, hgr3'⟩ := hψ
        simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [hsp8']
        xrun hk
        have hmk' : st2.mkLam s'.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat =
            some (s3.regs.rax.toBitVec.toNat, st3) := by
          have h := hmk; xnorm_at h; exact h
        obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 hfd2
        obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 hgt2.2.2
        obtain ⟨hwf3, hX3, hdec3⟩ := ConLecheX86.Link.mkLam2_spec hgt2.1 hef hea hmk'
        have hrun3 : taw x.names x.lvls x.holes t.regs.rdi.toBitVec.toNat x.st =
            some (s3.regs.rax.toBitVec.toNat, st3) :=
          taw_lam hv (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hf3')
            (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) ha3') hrun1' hrun2' hmk'
        have hres3 : s3.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hwf3 (by rw [hdec3]; rfl)
        xcutm (Cut.out st3 img3 vi2 ws2)
        · rw [cuts_pre_out]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hlim, ?_, ?_, hok3, ?_, ?_,
            grow_trans (grow_trans hgr1 hgr2) hgr3', ?_⟩
          · xnormt; rw [hsp]
          · xn h13
          · xn h14
          · xn h15
          · xnormt; try rfl
          · refine ⟨?_, ?_, ?_, ?_⟩
            · xn hkept.1
            · xn hkept.2.1
            · xn hkept.2.2.1
            · xn hkept.2.2.2
          · xn hrun3
          · xnormt; lia
          · exact hkeep.lam hmk' hok2 hok3 hgr3' hvok2
          · rw [← h14]; exact hva2
          · exact AfterW.ext ⟨hl2, hmok2, hmst2,
              fun kk hk16 hkk => LiveFrom.trans (hlive1 kk hk16 hkk) (hlive2 kk hk16 hkk)⟩
              hgt2.1 (HolesLive.ext hhl1 hgt2.2.1) hX3 hwf3
        · rw [cuts_mem_out]
          simp only [MissMem, StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbsB.GoArgs.ctxCells]
          rw [← h14, ← h15]
          xsep hm
        · show 0 < 1
          decide

/-- **The pi arm** (`ib_target_abs_go__pi`): the app arm's proof with `st_mk_pi` and `taw_pi`. -/
theorem r_pi {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm n : Nat) (hkeep : TablesKeep2 V)
    (hpi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (ih : (goCn V dm n).Meets 0 (Kraken.Labels.label! "ib_target_abs_go_b"))
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dm (n + 1) x R ra t).Region ((goC V dm).Outcome 0 x R ra t) .armPi := by
  xenter hk
  obtain ⟨⟨hsp, hbx, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hlim, hn1⟩, f, a, hv⟩ := hpre
  obtain ⟨hctx, hok, hvok, hn32, hve, hmsn, hpk32, hlv32, hhv60, hhl, hwl, hwb, hmok, hmst, hslack⟩ :=
    id hargs
  obtain ⟨hsa, hva, hW, hrctx, hrms, hrhl, hSA⟩ := id hacc
  have hwf := hok.wf
  have har := hok.arena
  rw [← h14, ← h15] at hsa
  rw [← h14] at hva
  have hAW : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hS : WrOK s.regs.r14.toBitVec 4096 := hsa.1
  have hr8 := t.regs.rsp.toBitVec.isLt
  have hlolo : x.lo.toNat ≤ t.regs.rsp.toBitVec.toNat := hSA.1
  have hlo : x.lo.toNat + 48 + dm ≤ t.regs.rsp.toBitVec.toNat := by lia
  have h48 : (t.regs.rsp.toBitVec - 48#64).toNat = t.regs.rsp.toBitVec.toNat - 48 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsp8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsp8' : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 48#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hbxN : s.regs.rbx.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := by rw [hbx]
  obtain ⟨hs1, hs2⟩ := viewE_span hok.wf2 har hv
  have hs2' : t.regs.rdi.toBitVec.toNat + 3 ≤ x.img.us.length := hs2
  have htop : t.regs.rdi.toBitVec.toNat + 3 ≤ x.img.top := by
    obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
    have h2 := (hwf.span _ ent he).2
    rw [hn] at h2
    rw [hok.top]
    exact h2
  obtain ⟨hw1, hw2⟩ : x.img.us.getD (t.regs.rdi.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 f ∧
      x.img.us.getD (t.regs.rdi.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 a := viewE_fields har hv
  have hd2 := Link.decodeE_isSome_of_view hwf hv
  rw [Link.decodeE_of_view hwf hv] at hd2
  have hfd : (x.st.decodeE f).isSome := ((opt2_isSome_iff _ _ _).1 hd2).1
  have had : (x.st.decodeE a).isSome := ((opt2_isSome_iff _ _ _).1 hd2).2
  obtain ⟨hfs, has, hf3, ha3⟩ := echild2 hwf hv (Or.inr (Or.inr rfl))
  have hf3' : (f : Nat) + 3 ≤ t.regs.rdi.toBitVec.toNat := hf3
  have ha3' : (a : Nat) + 3 ≤ t.regs.rdi.toBitVec.toNat := ha3
  simp only [Handle] at hf3' ha3'
  have hfN : (BitVec.ofNat 64 f).toNat = f := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have haN : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have hw1' : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 f := by rw [hbxN]; exact hw1
  have hw2' : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by rw [hbxN]; exact hw2
  have hbx3 : s.regs.rbx.toBitVec.toNat + 3 ≤ x.img.us.length := by rw [hbxN]; exact hs2'
  have hbxtop : s.regs.rbx.toBitVec.toNat + 3 ≤ x.img.top := by rw [hbxN]; exact htop
  simp only [MissMem, StoreCells2, WalkCells]
  rw [← h14, ← h15]
  xrun hk
  rw [hw1', g2_widen (by lia)]
  xcallHe ih with x (frame := F)
  case hd => lia
  case hmem =>
    simp only [goCn, goC, StoreCells2, WalkCells, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => xnormt; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => xn hdf
  case hargs =>
    simp only [goCn, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨by rw [h13]; exact hctx, hok, hvok, ?_, ?_, hmsn, hpk32, hlv32, hhv60, hhl, hwl, hwb,
      hmok, hmst, hslack⟩, ?_⟩
    · rw [hfN]; lia
    · rw [hfN]; exact hfd
    · rw [hfN]; lia
  case hacc =>
    simp only [goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp8']
    exact ⟨hsa, hva, hW, hrctx, hrms, hrhl, hSA.below (by lia)⟩
  case hstk =>
    simp only [Reg64s.get64]
    rw [hsp8']
    exact (hSA.below (n := 48) (by lia)).guard (by rw [h48]; lia)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
    refine Runs.done (Or.inl (go_end hg ?_))
    repeat (replace hm' := any_absorb hm')
    exact hm'
  case hret =>
    intro s' hres
    refine wpS_open4 (fun st1 img1 vi1 ws1 hφ => ?_)
    obtain ⟨hrun1, hok1, hvok1, hva1, hgr1, hl1, hmok1, hmst1, hlive1⟩ := hφ
    simp only [StoreCells2, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
    have hres1 : s'.regs.rax.toBitVec.toNat < 2 ^ 32 := by
      have h := hres; simp only [goCn, goC] at h; xnorm_at h; exact h
    have hrun1' : taw x.names x.lvls x.holes f x.st = some (s'.regs.rax.toBitVec.toNat, st1) := by
      rw [← hfN]; exact hrun1
    have hgt1 := taw_grows x.names x.lvls x.holes f x.st _ st1 hwf hhl hfd hrun1'
    have hfv1 : img1.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by
      rw [← hw2']; exact hgr1.old _ (by lia)
    have hlen1 : img1.us.length = x.img.us.length := hgr1.len
    have hbx31 : s.regs.rbx.toBitVec.toNat + 3 ≤ img1.us.length := by rw [hlen1]; exact hbx3
    have hAW1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hlen1]; exact hsa.2.1
    have had1 : (st1.decodeE a).isSome := isSome_ext hgt1.2.1 had
    have hhl1 : HolesLive x.holes st1 := HolesLive.ext hhl hgt1.2.1
    have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
      StoreAcc2.of_geom hsa hlen1 hgr1.tabs hgr1.keep
    xrun hk
    rw [hfv1, g2_widen (by lia)]
    xcallHe ih with ({ x with st := st1, img := img1, vi := vi1, ws := ws1 } : GoArgs V) (frame := F2)
    case hd => lia
    case hmem =>
      simp only [goCn, goC, StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbsB.GoArgs.ctxCells, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal => xnormt; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => xnormt; try rfl
    case hargs =>
      simp only [goCn, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨by rw [h13]; exact hctx, hok1, hvok1, ?_, ?_, hmsn, hpk32, hlv32, hhv60, hhl1, hl1, hwb,
        hmok1, hmst1, hslack⟩, ?_⟩
      · rw [haN]; lia
      · rw [haN]; exact had1
      · rw [haN]; lia
    case hacc =>
      simp only [goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp8']
      exact ⟨hsa1, hva1, hW, hrctx, hrms, hrhl, hSA.below (by lia)⟩
    case hstk =>
      simp only [Reg64s.get64]
      rw [hsp8']
      exact (hSA.below (n := 48) (by lia)).guard (by rw [h48]; lia)
    case hend =>
      intro ra' a' s'' hends hm'
      have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
        ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      refine Runs.done (Or.inl (go_end hg ?_))
      repeat (replace hm' := any_absorb hm')
      exact hm'
    case hret =>
      intro s2 hres2
      refine wpS_open4 (fun st2 img2 vi2 ws2 hφ2 => ?_)
      obtain ⟨hrun2, hok2, hvok2, hva2, hgr2, hl2, hmok2, hmst2, hlive2⟩ := hφ2
      simp only [StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbsB.GoArgs.ctxCells, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
      have hres2' : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := by
        have h := hres2; simp only [goCn, goC] at h; xnorm_at h; exact h
      have hrun2' : taw x.names x.lvls x.holes a st1 = some (s2.regs.rax.toBitVec.toNat, st2) := by
        rw [← haN]; exact hrun2
      have hgt2 := taw_grows x.names x.lvls x.holes a st1 _ st2 hgt1.1 hhl1 had1 hrun2'
      have hlen2 : img2.us.length = img1.us.length := hgr2.len
      have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img2 :=
        StoreAcc2.of_geom hsa1 hlen2 hgr2.tabs hgr2.keep
      have hfd2 : (st2.decodeE s'.regs.rax.toBitVec.toNat).isSome := isSome_ext hgt2.2.1 hgt1.2.2
      xrun hk
      xcallHe hpi with
        (⟨st2, img2, s'.regs.rax.toBitVec.toNat, s2.regs.rax.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args)
        (frame := F3)
      case hd => lia
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        rw [hsp8', memRegion_zero, SepProp.emp_sepConj]
        xent
      case hal => xnormt; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => xnormt; try rfl
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact hsa2
      case hstk =>
        simp only [Reg64s.get64]
        rw [hsp8']
        exact (hSA.below (n := 48) (by lia)).guard (by rw [h48]; lia)
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hok2, hfd2, hgt2.2.2, ?_, ?_⟩
        · xnormt
          simp only [BitVec.toNat_setWidth]
          lia
        · xnormt
          simp only [BitVec.toNat_setWidth]
          lia
      case hend =>
        intro ra' a' s'' hends hm'
        have hg : ConLecheX86.Prove.Exit.GiveUpAt t a' s'' := by
          refine ⟨Or.inr (Or.inr hends.1), ?_, ?_, hends.2.2.2.2.1, ?_⟩
          · rw [hends.2.2.1]; xn h14
          · rw [hends.2.2.2.1]; xn h15
          · exact ConLecheX86.Prove.Exit.kept_trans
              ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
              hends.2.2.2.2.2
        refine Runs.done (Or.inl (go_end hg ?_))
        repeat (replace hm' := any_absorb hm')
        exact hm'
      case hret =>
        intro s3 _
        refine wpS_open2 (fun st3 img3 hψ => ?_)
        obtain ⟨hmk, hok3, hgr3'⟩ := hψ
        simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [hsp8']
        xrun hk
        have hmk' : st2.mkForallE s'.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat =
            some (s3.regs.rax.toBitVec.toNat, st3) := by
          have h := hmk; xnorm_at h; exact h
        obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 hfd2
        obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 hgt2.2.2
        obtain ⟨hwf3, hX3, hdec3⟩ := ConLecheX86.Link.mkForallE2_spec hgt2.1 hef hea hmk'
        have hrun3 : taw x.names x.lvls x.holes t.regs.rdi.toBitVec.toNat x.st =
            some (s3.regs.rax.toBitVec.toNat, st3) :=
          taw_pi hv (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hf3')
            (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) ha3') hrun1' hrun2' hmk'
        have hres3 : s3.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hwf3 (by rw [hdec3]; rfl)
        xcutm (Cut.out st3 img3 vi2 ws2)
        · rw [cuts_pre_out]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hlim, ?_, ?_, hok3, ?_, ?_,
            grow_trans (grow_trans hgr1 hgr2) hgr3', ?_⟩
          · xnormt; rw [hsp]
          · xn h13
          · xn h14
          · xn h15
          · xnormt; try rfl
          · refine ⟨?_, ?_, ?_, ?_⟩
            · xn hkept.1
            · xn hkept.2.1
            · xn hkept.2.2.1
            · xn hkept.2.2.2
          · xn hrun3
          · xnormt; lia
          · exact hkeep.pi hmk' hok2 hok3 hgr3' hvok2
          · rw [← h14]; exact hva2
          · exact AfterW.ext ⟨hl2, hmok2, hmst2,
              fun kk hk16 hkk => LiveFrom.trans (hlive1 kk hk16 hkk) (hlive2 kk hk16 hkk)⟩
              hgt2.1 (HolesLive.ext hhl1 hgt2.2.1) hX3 hwf3
        · rw [cuts_mem_out]
          simp only [MissMem, StoreCells2, WalkCells, ConLecheX86.F2.Prove.F11.TargetAbsB.GoArgs.ctxCells]
          rw [← h14, ← h15]
          xsep hm
        · show 0 < 1
          decide

end Go152

end ConLecheX86.F2.Prove.F11.TargetAbsB
