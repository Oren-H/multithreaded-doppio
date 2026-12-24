import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DmTpCheck
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.PinsC.DmGuardsIface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.PinsV
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsBase2R
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.F2.Prove.PinsC16.F9.PinsC.PinsVR

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of frame32 wpS_open1)
open ConLecheX86.Prove.F1.Decl (DeclRd DeclCells)

namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DmTpCheck
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.C16

open_if_ns ConLecheX86.F2.Prove.F9.PinsC

variable [XHost] (A : ArmsIR)

set_option maxHeartbeats 4000000 in
/-- **The `defeq` call cut's region** (the cut `dfq`). -/
theorem r_dfq_pf {k : Nat} (hk : XInfixAt code k) (T : Tables2) (W : BitVec 64) (hP : PinsCIR A T)
    (hV : PinsVIR A T W) (hKV : CoreKeepsFv A) (hD : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq"))
    (x : AArgsR A ConLecheX86.Prove.F9.PinsC.C16.TCArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c c1 : A.C.CS) (g1 : A.G) (sty : Handle) :
    (cuts2 A W x R ra t).Region ((dmTpCheckCR A W).Outcome 0 x R ra t) (.dfq c c1 g1 sty) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h14', h15', hdf, hkept, h14, h15, hbx, hk8, hf8, hq, hal, hneed, ⟨hacc, hdacc⟩, hsa⟩,
    hn, ht, hpj, h13, hn32, ht32, hdi, hlvs, hdvs, hlvt, hlo1, hgr1, hfv1, hM, hst⟩ := hpre
  simp only [ConLecheX86.Prove.F9.PinsC.C16.dmNeed] at hneed
  rw [stk_at A x ra t s.regs.rsp.toBitVec hsp]
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hj : s.regs.r12.toBitVec.toNat < (tpx A x).length := by
    rcases Nat.lt_or_ge s.regs.r12.toBitVec.toNat (tpx A x).length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hpj; cases hpj
  obtain ⟨hrd32, hwr32⟩ := hsa.guard (slack := 32) (by lia)
  have hstk8 : StackAt 0 (s.regs.rsp.toBitVec - 8) := by
    have h1 := hsa.below (n := 32) (by lia)
    have h2 := h1.guard (slack := 0) (by
      have : (t.regs.rsp.toBitVec - BitVec.ofNat 64 32).toNat = t.regs.rsp.toBitVec.toNat - 32 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      lia)
    have e : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e]; exact h2
  have hsa8 : StackArea x.lo (s.regs.rsp.toBitVec - 8) := by
    have h1 := hsa.below (n := 32) (by lia)
    have e : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e]; exact h1
  have hH : VHeldR A x.S x.B (stC A x c1) g1 := by
    have h := hmem
    simp only [ACellsR] at h
    exact vheld_ofR A h (by xent)
  obtain ⟨-, recs, -, -, hrok, -, -, -, -, -, -, -, -, -, -, -⟩ := hV.splitR x.S x.B (stC A x c1) g1 x.lo hlo1 hH
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hds, -, -⟩ := hV.pv x.S x.B (stC A x c1) g1 x.lo 0 hlo1 hH
  obtain ⟨-, ⟨te, hte⟩⟩ := tp_dec hds.2.1 hq (List.mem_of_getElem? hpj)
  have hlen4 := (blk_facts hrok hq hk8 hf8).2.1
  have hr12' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec + 1#32)).toNat =
      s.regs.r12.toBitVec.toNat + 1 := by
    have h1 : s.regs.r12.toBitVec.toNat < 4 := by simp only [tpx] at hj; lia
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  have hdrop : (tpx A x).drop s.regs.r12.toBitVec.toNat = (hn, ht) :: (tpx A x).drop (s.regs.r12.toBitVec.toNat + 1) := by
    rw [List.drop_eq_getElem_cons hj, List.getElem?_eq_getElem hj] at *
    rw [Option.some.inj hpj]
  xrun hk
  xcallHe hD with (⟨x.S, x.B, x.d, stC A x c1, g1, x.lo, ⟨0, sty, ht⟩⟩ : AArgsR A DArgs) (frame := F2)
  case hd => decide
  case hmem =>
    simp only [defeqDCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
    xnormt; xent
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    lia
  case hdf => exact hdf
  case hargs =>
    simp only [defeqDCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨by rw [h14', h14], by rw [h15', h15], ⟨hdi, ?_, rfl, ⟨hlvs, hdvs⟩, ⟨hlvt, Option.isSome_iff_exists.2 ⟨te, hte⟩⟩⟩,
      hlo1, ?_⟩
    · rw [h13]; exact pack_hi_toNat hn32 ht32
    · rw [Nat.add_zero]; exact hsa8.1
  case hacc =>
    simp only [defeqDCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hacc, hdacc⟩, hsa8⟩
  case hstk => simp only [Reg64s.get64]; exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s2 _
  simp only [defeqDCR, amCR]
  refine wpS_open2 (fun b p' hp => ?_)
  obtain ⟨hm2, hres2, hg2⟩ := hp
  obtain ⟨hd2, hp2⟩ := Arms.liftC_ok hm2
  generalize hc2 : p'.1.core = c2 at hd2 hp2
  have hσ2 : p'.1 = stC A x c2 := hp2
  have hd2' : A.C.defeq (fvxR A x) 0 sty ht c1 = .ok (b, c2) := by rw [← hfv1]; exact hd2
  have hctp := ctp_cons (rest := (tpx A x).drop (s.regs.r12.toBitVec.toNat + 1)) hst hd2'
  have hg2' : A.Grows (stC A x c1) g1 (stC A x c2) p'.2 := by rw [← hσ2]; exact hg2
  xrun hk
  ·
    rename_i hz
    have hne : BitVec.setWidth 32 s2.regs.rax.toBitVec ≠ 0#32 := by simpa using hz
    have hb : b = true := hres2.mp hne
    subst hb
    xcut (.loop c2 p'.2)
    · refine ⟨⟨hsp, hbp, h14', h15', rfl, hkept, h14, h15, hbx, hk8, hf8, hq, hal, hneed, ⟨hacc, hdacc⟩, hsa⟩, ?_,
        A.lo_grows _ _ _ _ _ hg2' hlo1, A.grows_trans hgr1 hg2',
        ((hKV (stC A x c1) g1 c2 p'.2 hg2').trans hfv1 :), ?_⟩
      · rw [hr12']; lia
      · rw [hr12', hM, hdrop, hctp]; rfl
    · rw [stk_at A x ra t s.regs.rsp.toBitVec hsp, ← hσ2]
      xsep hm
    · show 2 * ((tpx A x).length - (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec + 1#32)).toNat) + 1 <
        2 * ((tpx A x).length - s.regs.r12.toBitVec.toNat)
      rw [hr12']; lia
  ·
    rename_i hz _
    have hb : b = false := by
      cases b with
      | false => rfl
      | true => exact absurd hz (hres2.mpr rfl)
    subst hb
    xend
    have hm' : _ := hm
    refine amC_retR A (v := false) (σ' := stC A x c2) (g' := p'.2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · first | rfl | exact hdf
    · exact ⟨rfl, hbp, rfl, rfl, h14', h15'⟩
    · exact hkept
    · show liftC A.C (NatPins.checkTypePinsHF2 A.C (fvxR A x) (ConLecheX86.Prove.F9.PinsC.C16.tpsOf x.a.q x.a.f)) x.σ = .ok (false, stC A x c2)
      apply liftC_of_core
      rw [hM, hdrop, hctp]; rfl
    · show (BitVec.setWidth 32 (0#64) ≠ 0#32) ↔ false = true
      decide
    · exact A.grows_trans hgr1 hg2'
    · refine ret_mem (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.r12.toBitVec) (v3 := t.regs.r13.toBitVec)
        s.regs.rsp.toBitVec hsp (by lia) ?_
      rw [← hσ2]
      xsep hm'

end ConLecheX86.F2.Prove.F9.PinsC.C16.DmTpCheck
