import ConLecheX86.F2.Prove.F11.Iota.AnnEqCuts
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
import ConLecheX86.F2.Model2.Copy1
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

namespace ConLecheX86.F2.Prove.F11.Iota.AnnEq
open_if_ns ConLecheX86.Prove.F11.Iota.AnnEq
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

variable [XHost] (V : ConLecheX86.F2.Prove.F7.KView)

theorem r_one [I : IndCtx RState] {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.AnnEq.code k) (nd n : Nat)
    (hai : (annIdentC V nd n).Meets 0 (Kraken.Labels.label! "ib_ann_ident"))
    (x : KArgs V AE) (R : SepProp) (ra : Int64) (t : MachineData) (c f y nm F : Nat) (σc : RState) (xc : KImg V)
    (φc : Nat) :
    (cuts2 V nd n x R ra t).Region ((annEqC V nd n).Outcome 0 x R ra t) (.one c f y nm F σc xc φc) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hS, hB, hlim, hge, hφn, hφt, hacc, harea, hbx, hbp,
    hrep, hgeo, hext, hφ, hext_pk, hls⟩, hvc, hF, hdn, hdi, hM⟩ := hpre
  have hacc' : KAcc V x.S x.B xc := hacc.of_geom hgeo
  have h24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) h24
  rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hsr hsw
  have hsN : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
    have := s.regs.rsp.toBitVec.isLt
    rw [hsp] at hge ⊢; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hge ⊢; lia
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h32 := StackArea.below (n := 32) harea (by lia)
    rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h32
    exact h32
  have hwf := hrep.1.wf
  have hc32 : c < 2 ^ 32 := (live_facts2 hrep.1 hvc).2.2.2.2
  xrun hk
  xcallK hai with ({ x with x := xc, σ := σc, φ := φc, a := ⟨nm, 1⟩ } : KArgs V AI) (frame := F1')
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, FuelCell, TowerCell, LoopMem]
    xent
  case h14 => exact hS
  case h15 => exact hB
  case hregs =>
    simp only [AI.regs, callEntry, Reg64s.get64, Reg64s.set64]
    exact ⟨hdi, by first | rfl | decide | simp, hdn⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφn
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show _ ≤ _; simp only; lia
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
    have hm1' : (annIdentF2 x.fe nm 1 : AM RState Bool) σc = .ok (v1, σ1) := hm1
    have hG1 : KGeom V x.x x1 := hgeo.trans hgeo1
    have hX1 : x.σ.store.Ext σ1.store := hext.trans hext1
    have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
    have hΦ1 : φ1 ≤ x.φ := Nat.le_trans hφ1 hφ
    have hext1' : σc.store.Ext σ1.store := hext1
    have hext1'_pk := hext1_pk
    have har1 := hrep1.1.arena
    have hwf1 := hrep1.1.wf
    have hvc1 := hext1'.viewE? hvc
    have hacc1 : KAcc V x.S x.B x1 := hacc'.of_geom hgeo1
    have hBw : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by rw [hB]; exact hacc1.1.2.1
    have hBr : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hBw
    have hlen1 := har1.len
    have hcap := hwf1.cap_le
    have hwf1' := hrep1.1.wf2
    obtain ⟨-, hfc, -, hsC, -⟩ := live_facts2 hrep1.1 hvc1
    have hwC : @LE.le Nat instLENat (c + 3) x1.img.us.length := by
      simp only [Node.units, Node.small, ite_true] at hsC; exact hsC
    have hfc : x1.img.us.getD (c + 1) 0 = BitVec.ofNat 32 f ∧ x1.img.us.getD (c + 2) 0 = BitVec.ofNat 32 y := hfc
    obtain ⟨⟨hlf, hf3⟩, hly, hy3⟩ := ConLecheX86.Prove.F11.WalkPureAux.kids hwf1 hvc1
    have hf32 : f < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf1' hlf
    have hy32 : y < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf1' hly
    have hy3' : @LE.le Nat instLENat (y + 3) c := hy3
    have hrbp : (BitVec.setWidth 64 (x1.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat = y := by
      rw [hbp]; exact unit_val hfc.2 hy32
    simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
    rw [← hS, ← hB]
    xrun hk
    ·
      rename_i hb
      have hv := resB_false hres1 hb
      subst hv
      xcut (Cut.no σ1 x1 φ1)
      case pre =>
        exact ⟨hsp, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, h24, harea,
          hM.trans (cont_false hm1'), hrep1, hG1, hX1, hΦ1, hX1_pk⟩
      case mem => simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm
      case meas => lia
    ·
      rename_i hb
      have hv := resB_true hres1 hb
      subst hv
      xcut (Cut.top y F σ1 x1 φ1)
      case pre =>
        exact ⟨⟨hsp, hal, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, hlim, hge, hφn, hφt, hacc,
          harea, hbx, hrbp, hrep1, hG1, hX1, hΦ1, hX1_pk, LiveE.ext hext1' hls⟩, hly, by lia,
          hM.trans (cont_true hm1')⟩
      case mem => simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm
      case meas => first | lia | (simp only [hrbp]; lia)

theorem r_two [I : IndCtx RState] {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.AnnEq.code k) (nd n : Nat)
    (hai : (annIdentC V nd n).Meets 0 (Kraken.Labels.label! "ib_ann_ident"))
    (x : KArgs V AE) (R : SepProp) (ra : Int64) (t : MachineData) (c f y g a nm F : Nat) (σc : RState)
    (xc : KImg V) (φc : Nat) :
    (cuts2 V nd n x R ra t).Region ((annEqC V nd n).Outcome 0 x R ra t) (.two c f y g a nm F σc xc φc) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hS, hB, hlim, hge, hφn, hφt, hacc, harea, hbx, hbp,
    hrep, hgeo, hext, hφ, hext_pk, hls⟩, hvc, hvf, hF, hdn, hdi, hM⟩ := hpre
  have hacc' : KAcc V x.S x.B xc := hacc.of_geom hgeo
  have h24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) h24
  rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hsr hsw
  have hsN : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
    have := s.regs.rsp.toBitVec.isLt
    rw [hsp] at hge ⊢; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hge ⊢; lia
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h32 := StackArea.below (n := 32) harea (by lia)
    rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h32
    exact h32
  have hwf := hrep.1.wf
  have hc32 : c < 2 ^ 32 := (live_facts2 hrep.1 hvc).2.2.2.2
  xrun hk
  xcallK hai with ({ x with x := xc, σ := σc, φ := φc, a := ⟨nm, 2⟩ } : KArgs V AI) (frame := F1')
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, FuelCell, TowerCell, LoopMem]
    xent
  case h14 => exact hS
  case h15 => exact hB
  case hregs =>
    simp only [AI.regs, callEntry, Reg64s.get64, Reg64s.set64]
    exact ⟨hdi, by first | rfl | decide | simp, hdn⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφn
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show _ ≤ _; simp only; lia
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
    have hm1' : (annIdentF2 x.fe nm 2 : AM RState Bool) σc = .ok (v1, σ1) := hm1
    have hG1 : KGeom V x.x x1 := hgeo.trans hgeo1
    have hX1 : x.σ.store.Ext σ1.store := hext.trans hext1
    have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
    have hΦ1 : φ1 ≤ x.φ := Nat.le_trans hφ1 hφ
    have hext1' : σc.store.Ext σ1.store := hext1
    have hext1'_pk := hext1_pk
    have har1 := hrep1.1.arena
    have hwf1 := hrep1.1.wf
    have hvc1 := hext1'.viewE? hvc
    have hvf1 := hext1'.viewE? hvf
    have hacc1 : KAcc V x.S x.B x1 := hacc'.of_geom hgeo1
    have hBw : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by rw [hB]; exact hacc1.1.2.1
    have hBr : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hBw
    have hlen1 := har1.len
    have hcap := hwf1.cap_le
    have hwf1' := hrep1.1.wf2
    obtain ⟨-, hfc, -, hsC, -⟩ := live_facts2 hrep1.1 hvc1
    have hwC : @LE.le Nat instLENat (c + 3) x1.img.us.length := by
      simp only [Node.units, Node.small, ite_true] at hsC; exact hsC
    have hfc : x1.img.us.getD (c + 1) 0 = BitVec.ofNat 32 f ∧ x1.img.us.getD (c + 2) 0 = BitVec.ofNat 32 y := hfc
    obtain ⟨⟨hlf, hf3⟩, hly, hy3⟩ := ConLecheX86.Prove.F11.WalkPureAux.kids hwf1 hvc1
    have hf32 : f < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf1' hlf
    have hy32 : y < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf1' hly
    have hf3' : @LE.le Nat instLENat (f + 3) c := hf3
    obtain ⟨-, hfg, -, hsF, -⟩ := live_facts2 hrep1.1 hvf1
    have hwF3 : @LE.le Nat instLENat (f + 3) x1.img.us.length := by
      simp only [Node.units, Node.small, ite_true] at hsF; exact hsF
    have hfg : x1.img.us.getD (f + 1) 0 = BitVec.ofNat 32 g ∧ x1.img.us.getD (f + 2) 0 = BitVec.ofNat 32 a := hfg
    obtain ⟨⟨hlg, hg3⟩, hla, ha3⟩ := ConLecheX86.Prove.F11.WalkPureAux.kids hwf1 hvf1
    have hg32 : g < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf1' hlg
    have ha32 : a < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf1' hla
    have ha3' : @LE.le Nat instLENat (a + 3) f := ha3
    have hrf : (BitVec.setWidth 64 (x1.img.us.getD (s.regs.rbp.toBitVec.toNat + 1) 0#32)).toNat = f := by
      rw [hbp]; exact unit_val hfc.1 hf32
    simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
    rw [← hS, ← hB]
    xrun hk
    ·
      rename_i hb
      have hv := resB_false hres1 hb
      subst hv
      xcut (Cut.no σ1 x1 φ1)
      case pre =>
        exact ⟨hsp, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, h24, harea,
          hM.trans (cont_false hm1'), hrep1, hG1, hX1, hΦ1, hX1_pk⟩
      case mem => simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm
      case meas => lia
    ·
      rename_i hb
      have hv := resB_true hres1 hb
      subst hv
      generalize hRA : BitVec.setWidth 64 (x1.img.us.getD (s.regs.rbp.toBitVec.toNat + 1) 0#32) = rA at hrf ⊢
      xrun hk
      have hra : (BitVec.setWidth 64 (x1.img.us.getD (rA.toNat + 2) 0#32)).toNat = a := by
        rw [hrf]; exact unit_val hfg.2 ha32
      xcut (Cut.top a F σ1 x1 φ1)
      case pre =>
        exact ⟨⟨hsp, hal, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, hlim, hge, hφn, hφt, hacc,
          harea, hbx, hra, hrep1, hG1, hX1, hΦ1, hX1_pk, LiveE.ext hext1' hls⟩, hla, by lia,
          hM.trans (cont_true hm1')⟩
      case mem => simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm
      case meas => first | lia | (simp only [hra]; lia)

end ConLecheX86.F2.Prove.F11.Iota.AnnEq
