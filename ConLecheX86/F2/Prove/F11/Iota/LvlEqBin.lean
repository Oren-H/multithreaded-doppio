import ConLecheX86.F2.Prove.F11.Iota.LvlEqCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

namespace ConLecheX86.F2.Prove.F11.Iota.LvlEq
open_if_ns ConLecheX86.Prove.F11.Iota.LvlEq
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

variable [XHost] (V : ConLecheX86.F2.Prove.F7.KView)

theorem r_bin [I : IndCtx RState] (hI : ILaw I) {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.LvlEq.code k) (n N : Nat)
    (hrec : (lvlEqB V n N).Meets 0 (Kraken.Labels.label! "ib_lvl_eq"))
    (x : KArgs V LE) (R : SepProp) (ra : Int64) (t : MachineData) (a b f y g y' F : Nat) (σc : RState)
    (xc : KImg V) (φc : Nat) :
    (cuts2 V n (N + 1) x R ra t).Region ((lvlEqB V n (N + 1)).Outcome 0 x R ra t) (.bin a b f y g y' F σc xc φc) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hS, hB, hlim, hge, hφn, hφt, hacc, harea, hN, hbx, hbp,
    hrep, hgeo, hext, hφ, hext_pk⟩, hfa1, hfa2, hfb1, hfb2, hwA, hwB, hlf, hly, hlg, hly', hf3, hy3, hF, hFx, hM⟩ := hpre
  have hacc' : KAcc V x.S x.B xc := hacc.of_geom hgeo
  have hBw : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := by rw [hB]; exact hacc'.1.2.1
  have hBr : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := hBw
  have h24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by have e : cStackSlack = 331776 := rfl; lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) h24
  rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hsr hsw
  have hwf := hrep.1.wf
  have ha32 : a < 2 ^ 32 := by have := hwf.cap_le; have := hrep.1.arena.len; lia
  have hb32 : b < 2 ^ 32 := by have := hwf.cap_le; have := hrep.1.arena.len; lia
  have hf32 : f < 2 ^ 32 := hlf.lt32 hwf
  have hy32 : y < 2 ^ 32 := hly.lt32 hwf
  have hg32 : g < 2 ^ 32 := hlg.lt32 hwf
  have hy'32 : y' < 2 ^ 32 := hly'.lt32 hwf
  have hcap : xc.img.us.length ≤ 2 ^ 32 := by have := hwf.cap_le; have := hrep.1.arena.len; lia
  have hja : s.regs.rbx.toBitVec.toNat + 3 ≤ xc.img.us.length := by lia
  have hjb : s.regs.rbp.toBitVec.toNat + 3 ≤ xc.img.us.length := by lia
  simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
  rw [← hS, ← hB]
  xrun hk
  have hrdi : (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat = f := by
    rw [hbx]; exact unit_val hfa1 hf32
  have hrsi : (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rbp.toBitVec.toNat + 1) 0#32)).toNat = g := by
    rw [hbp]; exact unit_val hfb1 hg32
  have hrbx : (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = y := by
    rw [hbx]; exact unit_val hfa2 hy32
  have hrbp : (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat = y' := by
    rw [hbp]; exact unit_val hfb2 hy'32
  have hsN : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
    have := s.regs.rsp.toBitVec.isLt
    have e : cStackSlack = 331776 := rfl
    rw [hsp] at hge ⊢; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hge ⊢; lia
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h32 := StackArea.below (n := 32) harea (by have e : cStackSlack = 331776 := rfl; lia)
    rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h32
    exact h32
  xcallK hrec with ({ x with x := xc, σ := σc, φ := φc, a := ⟨f, g, F⟩ } : KArgs V LE) (frame := F1)
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, FuelCell, TowerCell, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
    rw [← hS, ← hB]
    xent
  case h14 => exact hS
  case h15 => exact hB
  case hregs =>
    simp only [ConLecheX86.Prove.F11.Iota.sigLEB, LE.regs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hrdi, hrsi, hlf, hlg, by lia⟩, by lia⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφn
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show _ ≤ _; simp only; have e : cStackSlack = 331776 := rfl; lia
  case hacc => exact hacc'
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept ?_))
    repeat (first | with_reducible exact hm' | replace hm' := any_absorb hm')
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    have hm1' : (lvlEq F f g : AM RState Bool) σc = .ok (v1, σ1) := hm1
    have hG1 : KGeom V x.x x1 := hgeo.trans hgeo1
    have hX1 : x.σ.store.Ext σ1.store := hext.trans hext1
    have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
    have hΦ1 : φ1 ≤ x.φ := Nat.le_trans hφ1 hφ
    xrun hk
    ·
      rename_i hb
      have hv := resB_true hres1 hb
      subst hv
      xcut (Cut.top y y' F σ1 x1 φ1)
      case pre =>
        exact ⟨⟨hsp, hal, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, hlim, hge, hφn, hφt, hacc,
          harea, hN, hrbx, hrbp, hrep1, hG1, hX1, hΦ1, hX1_pk⟩, hly.ext hext1, hly'.ext hext1, by lia, by lia,
          hM.trans (cont_true hm1')⟩
      case mem => simp only [LoopMem]; xsep hm
      case meas => simp only [hrbx]; lia
    ·
      rename_i hb _
      have hv := resB_false hres1 hb
      subst hv
      xend
      exact le_ret V s.regs.rsp.toBitVec false σ1 x1 φ1 hsp rfl (by first | rfl | exact hdf)
        ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept h24 (hM.trans (cont_false hm1')) rfl hrep1 hG1 hX1 hΦ1 hX1_pk (by xsep hm)

end ConLecheX86.F2.Prove.F11.Iota.LvlEq
