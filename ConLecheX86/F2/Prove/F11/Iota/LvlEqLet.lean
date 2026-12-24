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

set_option maxHeartbeats 4000000 in
theorem r_let [I : IndCtx RState] (hI : ILaw I) {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.LvlEq.code k) (n N : Nat)
    (hrec : (lvlEqB V n N).Meets 0 (Kraken.Labels.label! "ib_lvl_eq"))
    (x : KArgs V LE) (R : SepProp) (ra : Int64) (t : MachineData) (a b t1 v y t' v' y' F : Nat) (σc : RState)
    (xc : KImg V) (φc : Nat) :
    (cuts2 V n (N + 1) x R ra t).Region ((lvlEqB V n (N + 1)).Outcome 0 x R ra t)
      (.let_ a b t1 v y t' v' y' F σc xc φc) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hS, hB, hlim, hge, hφn, hφt, hacc, harea, hN, hbx, hbp,
    hrep, hgeo, hext, hφ, hext_pk⟩, hab, hva, hvb, hF, hFx, hM⟩ := hpre
  have hacc' : KAcc V x.S x.B xc := hacc.of_geom hgeo
  have hBw : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := by rw [hB]; exact hacc'.1.2.1
  have hBr : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := hBw
  have h24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by have e : cStackSlack = 331776 := rfl; lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) h24
  rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hsr hsw
  have hsN : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
    have := s.regs.rsp.toBitVec.isLt
    have e : cStackSlack = 331776 := rfl
    rw [hsp] at hge ⊢; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hge ⊢; lia
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h32 := StackArea.below (n := 32) harea (by have e : cStackSlack = 331776 := rfl; lia)
    rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h32
    exact h32
  have hwf := hrep.1.wf
  have har := hrep.1.arena
  have hlen := har.len
  have hwf2 := hrep.1.wf2
  obtain ⟨-, -, -, hsA, ha32⟩ := live_facts2 hrep.1 hva
  obtain ⟨-, -, -, hsB, hb32⟩ := live_facts2 hrep.1 hvb
  simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at hsA hsB
  obtain ⟨hfa1, hfa3⟩ : u64At xc.img.us (a + 2) = pack t1 v ∧ u64At xc.img.us (a + 6) = pack y 0 :=
    ConLecheX86.F2.Prove.F7.Arm.fields_of_viewE har hva
  obtain ⟨hfb1, hfb3⟩ : u64At xc.img.us (b + 2) = pack t' v' ∧ u64At xc.img.us (b + 6) = pack y' 0 :=
    ConLecheX86.F2.Prove.F7.Arm.fields_of_viewE har hvb
  obtain ⟨⟨hlt, ht3⟩, ⟨hlv, hv3⟩, ⟨hly, hy3⟩⟩ := ConLecheX86.Prove.F11.WalkPureAux.kids hwf hva
  obtain ⟨⟨hlt', -⟩, ⟨hlv', -⟩, ⟨hly', -⟩⟩ := ConLecheX86.Prove.F11.WalkPureAux.kids hwf hvb
  replace ht3 : t1 + 3 ≤ a := ht3
  replace hv3 : v + 3 ≤ a := hv3
  replace hy3 : y + 3 ≤ a := hy3
  have ht32 : t1 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlt
  have hv32 : v < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlv
  have hy32 : y < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hly
  have ht'32 : t' < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlt'
  have hv'32 : v' < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlv'
  have hy'32 : y' < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hly'
  obtain ⟨hua2, hua3⟩ := u64At_pack hfa1 ht32 hv32
  obtain ⟨hub2, hub3⟩ := u64At_pack hfb1 ht'32 hv'32
  obtain ⟨hua6, -⟩ := u64At_pack hfa3 hy32 (by decide)
  obtain ⟨hub6, -⟩ := u64At_pack hfb3 hy'32 (by decide)
  have hja : s.regs.rbx.toBitVec.toNat + 8 ≤ xc.img.us.length := by lia
  have hjb : s.regs.rbp.toBitVec.toNat + 8 ≤ xc.img.us.length := by lia
  have hM0 := hM.trans (lvlEq_let_eq hI hab hva hvb)
  simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
  rw [← hS, ← hB]
  xrun hk
  have hrdi : (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = t1 := by
    rw [hbx]; exact unit_val hua2 ht32
  have hrsi : (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat = t' := by
    rw [hbp]; exact unit_val hub2 ht'32
  xcallK hrec with ({ x with x := xc, σ := σc, φ := φc, a := ⟨t1, t', F⟩ } : KArgs V LE) (frame := F1)
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, FuelCell, TowerCell, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
    rw [← hS, ← hB]
    xent
  case h14 => exact hS
  case h15 => exact hB
  case hregs =>
    simp only [LE.regs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hrdi, hrsi, hlt, hlt', by lia⟩, by lia⟩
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
    have hm1' : (lvlEq F t1 t' : AM RState Bool) σc = .ok (v1, σ1) := hm1
    have hG1 : KGeom V x.x x1 := hgeo.trans hgeo1
    have hX1 : x.σ.store.Ext σ1.store := hext.trans hext1
    have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
    have hΦ1 : φ1 ≤ x.φ := Nat.le_trans hφ1 hφ
    have hext1' : σc.store.Ext σ1.store := hext1
    have hext1'_pk := hext1_pk
    have hM1 := hM0
    xrun hk
    ·
      rename_i hb1
      have hv := resB_true hres1 hb1
      subst hv
      have hM1 := hM0.trans (cont_true hm1')
      have hacc1 : KAcc V x.S x.B x1 := hacc.of_geom hG1
      have hBw1 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by rw [hB]; exact hacc1.1.2.1
      have hBr1 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hBw1
      have hwf1 := hrep1.1.wf
      have har1 := hrep1.1.arena
      have hlen1 := har1.len
      have hva1 := hext1'.viewE? hva
      have hvb1 := hext1'.viewE? hvb
      obtain ⟨-, -, -, hsA1, -⟩ := live_facts2 hrep1.1 hva1
      obtain ⟨-, -, -, hsB1, -⟩ := live_facts2 hrep1.1 hvb1
      simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at hsA1 hsB1
      obtain ⟨hfa1', -⟩ : u64At x1.img.us (a + 2) = pack t1 v ∧ u64At x1.img.us (a + 6) = pack y 0 :=
        ConLecheX86.F2.Prove.F7.Arm.fields_of_viewE har1 hva1
      obtain ⟨hfb1', -⟩ : u64At x1.img.us (b + 2) = pack t' v' ∧ u64At x1.img.us (b + 6) = pack y' 0 :=
        ConLecheX86.F2.Prove.F7.Arm.fields_of_viewE har1 hvb1
      obtain ⟨-, hu1a3⟩ := u64At_pack hfa1' ht32 hv32
      obtain ⟨-, hu1b3⟩ := u64At_pack hfb1' ht'32 hv'32
      have hja1 : s.regs.rbx.toBitVec.toNat + 8 ≤ x1.img.us.length := by lia
      have hjb1 : s.regs.rbp.toBitVec.toNat + 8 ≤ x1.img.us.length := by lia
      simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      rw [← hS, ← hB]
      xrun hk
      have hrdi2 : (BitVec.setWidth 64 (x1.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = v := by
        rw [hbx]; exact unit_val hu1a3 hv32
      have hrsi2 : (BitVec.setWidth 64 (x1.img.us.getD (s.regs.rbp.toBitVec.toNat + 3) 0#32)).toNat = v' := by
        rw [hbp]; exact unit_val hu1b3 hv'32
      xcallK hrec with ({ x with x := x1, σ := σ1, φ := φ1, a := ⟨v, v', F⟩ } : KArgs V LE) (frame := F2)
      case hmem =>
        simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, FuelCell, TowerCell, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
        rw [← hS, ← hB]
        xent
      case h14 => exact hS
      case h15 => exact hB
      case hregs =>
        simp only [LE.regs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨⟨hrdi2, hrsi2, LiveE.ext hext1' hlv, LiveE.ext hext1' hlv', by lia⟩, by lia⟩
      case hrep => exact hrep1
      case hn => exact Nat.le_trans hΦ1 hφn
      case htop => exact Nat.le_trans hΦ1 hφt
      case hlo => exact hlim
      case hneed => show _ ≤ _; simp only; have e : cStackSlack = 331776 := rfl; lia
      case hacc => exact hacc1
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept ?_))
        repeat (first | with_reducible exact hm' | replace hm' := any_absorb hm')
      case hret =>
        intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        have hm2' : (lvlEq F v v' : AM RState Bool) σ1 = .ok (v2, σ2) := hm2
        have hG2 : KGeom V x.x x2 := hG1.trans hgeo2
        have hX2 : x.σ.store.Ext σ2.store := hX1.trans hext2
        have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk)
        have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ1
        have hext2' : σ1.store.Ext σ2.store := hext2
        have hext2'_pk := hext2_pk
        xrun hk
        ·
          rename_i hb2
          have hv := resB_true hres2 hb2
          subst hv
          have hacc2 : KAcc V x.S x.B x2 := hacc.of_geom hG2
          have hBw2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by rw [hB]; exact hacc2.1.2.1
          have hBr2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := hBw2
          have hwf2 := hrep2.1.wf
          have har2 := hrep2.1.arena
          have hlen2 := har2.len
          have hva2 := hext2'.viewE? hva1
          have hvb2 := hext2'.viewE? hvb1
          obtain ⟨-, -, -, hsA2, -⟩ := live_facts2 hrep2.1 hva2
          obtain ⟨-, -, -, hsB2, -⟩ := live_facts2 hrep2.1 hvb2
          simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at hsA2 hsB2
          obtain ⟨-, hfa3'⟩ : u64At x2.img.us (a + 2) = pack t1 v ∧ u64At x2.img.us (a + 6) = pack y 0 :=
            ConLecheX86.F2.Prove.F7.Arm.fields_of_viewE har2 hva2
          obtain ⟨-, hfb3'⟩ : u64At x2.img.us (b + 2) = pack t' v' ∧ u64At x2.img.us (b + 6) = pack y' 0 :=
            ConLecheX86.F2.Prove.F7.Arm.fields_of_viewE har2 hvb2
          obtain ⟨hu2a6, -⟩ := u64At_pack hfa3' hy32 (by decide)
          obtain ⟨hu2b6, -⟩ := u64At_pack hfb3' hy'32 (by decide)
          have hja2 : s.regs.rbx.toBitVec.toNat + 8 ≤ x2.img.us.length := by lia
          have hjb2 : s.regs.rbp.toBitVec.toNat + 8 ≤ x2.img.us.length := by lia
          simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
          rw [← hS, ← hB]
          xrun hk
          have hrbx : (BitVec.setWidth 64 (x2.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat = y := by
            rw [hbx]; exact unit_val hu2a6 hy32
          have hrbp : (BitVec.setWidth 64 (x2.img.us.getD (s.regs.rbp.toBitVec.toNat + 6) 0#32)).toNat = y' := by
            rw [hbp]; exact unit_val hu2b6 hy'32
          xcut (Cut.top y y' F σ2 x2 φ2)
          case pre =>
            exact ⟨⟨hsp, hal, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, hlim, hge, hφn, hφt,
              hacc, harea, hN, hrbx, hrbp, hrep2, hG2, hX2, hΦ2, hX2_pk⟩, LiveE.ext hext2' (LiveE.ext hext1' hly),
              LiveE.ext hext2' (LiveE.ext hext1' hly'), by lia, by lia, hM1.trans (cont_true hm2')⟩
          case mem => simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm
          case meas => simp only [hrbx]; lia
        ·
          rename_i hb2 _
          have hv := resB_false hres2 hb2
          subst hv
          xend
          exact le_ret V s.regs.rsp.toBitVec false σ2 x2 φ2 hsp rfl (by first | rfl | exact hdf)
            ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept h24 (hM1.trans (cont_false hm2')) rfl hrep2 hG2 hX2 hΦ2 hX2_pk (by xsep hm)
    ·
      rename_i hb1 _
      have hv := resB_false hres1 hb1
      subst hv
      xend
      exact le_ret V s.regs.rsp.toBitVec false σ1 x1 φ1 hsp rfl (by first | rfl | exact hdf)
        ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept h24 (hM0.trans (cont_false hm1')) rfl hrep1 hG1 hX1 hΦ1 hX1_pk (by xsep hm)

end ConLecheX86.F2.Prove.F11.Iota.LvlEq
