import ConLecheX86.F2.Prove.F11.Iota.AnnEqCuts
import ConLecheX86.F2.Prove.F11.Iota.AnnModel
import ConLecheX86.F2.Gen.HideBV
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
import ConLecheX86.F2.Prove.Store.WordRd

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

namespace ConLecheX86.F2.Prove.F11.Iota.AnnEq
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota
open_if_ns ConLecheX86.Prove.F11.Iota.AnnEq

variable [XHost] (V : ConLecheX86.F2.Prove.F7.KView)

theorem r_entry [I : IndCtx RState] {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.AnnEq.code k) (nd n : Nat) (x : KArgs V AE)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 V nd n x R ra t).Region ((annEqC V nd n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hls, hlc, hF⟩, hrep, hφn, hφt, hlim, hneed⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hs32 : x.a.s < 2 ^ 32 := hls.lt32 hrep.1.wf
  have hc32 : x.a.c < 2 ^ 32 := hlc.lt32 hrep.1.wf
  have h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by simp only at hneed; lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by lia)
  rw [LvlEq.split24 h24]
  xrunH hk
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  xcut (Cut.top x.a.c x.a.F x.σ x.x x.φ)
  case pre =>
    refine ⟨⟨?_, ?_, h12, h13, h14', h15', hdf, hkept, h14, h15, hlim, hsp ▸ hneed, hφn, hφt, hacc, hsp ▸ harea,
      zx32 hdi hs32, zx32 hsi hc32, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, hls⟩, hlc, hF, rfl⟩
    · rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · have := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  case mem =>
    rw [hbx, hbp] at hm
    simp only [LoopMem]
    rw [show s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xsep hm
  case meas =>
    have := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).isLt
    lia

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem r_top [I : IndCtx RState] (hI : ILaw I) (hH : HNames V) {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.AnnEq.code k)
    (nd n : Nat) (hlv : (lvlEqC V n).Meets 0 (Kraken.Labels.label! "ib_lvl_eq"))
    (x : KArgs V AE) (R : SepProp) (ra : Int64) (t : MachineData) (c F : Nat) (σc : RState) (xc : KImg V)
    (φc : Nat) :
    (cuts2 V nd n x R ra t).Region ((annEqC V nd n).Outcome 0 x R ra t) (.top c F σc xc φc) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hS, hB, hlim, hge, hφn, hφt, hacc, harea, hbx, hbp,
    hrep, hgeo, hext, hφ, hext_pk, hls⟩, hlc, hF, hM⟩ := hpre
  obtain ⟨F1, rfl⟩ : ∃ F1, F = F1 + 1 := ⟨F - 1, by lia⟩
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
  have hwf := hrep.1.wf2
  have hs32 : x.a.s < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf hls
  have hc32 : c < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf hlc
  have E1 := fun (_ : Unit) => (⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hbx, hbp, hφ, hF,
      hM⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
  clear hsp hal h12 h13 h14 h15 hdf hS hB hlim hge hφn hφt hbx hbp hφ hF hM
  xrunH hk
  all_goals obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hbx, hbp, hφ, hF, hM⟩⟩ := E1 ()
  xcallK hlv with ({ x with x := xc, σ := σc, φ := φc, a := ⟨x.a.s, c, coreWalkFuel⟩ } : KArgs V LE)
    (frame := F1')
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F7.KAt, KnotWords, LimitCell, FuelCell, TowerCell, LoopMem]
    xent
  case h14 => exact hS
  case h15 => exact hB
  case hregs =>
    simp only [LE.regs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    have e : coreWalkFuel = 4000000000 := rfl
    refine ⟨zx32 hbx hs32, zx32 hbp hc32, hls, hlc, ?_⟩
    have h1 : @LT.lt Nat instLTNat x.a.s (2 ^ 32) := hs32
    show @LT.lt Nat instLTNat x.a.s (3 * coreWalkFuel)
    rw [e]; lia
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
    have hm1' : (lvlEq coreWalkFuel x.a.s c : AM RState Bool) σc = .ok (v1, σ1) := hm1
    have hG1 : KGeom V x.x x1 := hgeo.trans hgeo1
    have hX1 : x.σ.store.Ext σ1.store := hext.trans hext1
    have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
    have hΦ1 : φ1 ≤ x.φ := Nat.le_trans hφ1 hφ
    have hext1' : σc.store.Ext σ1.store := hext1
    have hext1'_pk := hext1_pk
    have har1 := hrep1.1.arena
    have hwf1 := hrep1.1.wf
    have hlc1 : LiveE σ1.store c := LiveE.ext hext1' hlc
    obtain ⟨vc, hvc⟩ := Option.isSome_iff_exists.mp hlc1
    have hacc1 : KAcc V x.S x.B x1 := hacc'.of_geom hgeo1
    have hBw : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by rw [hB]; exact hacc1.1.2.1
    have hBr : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hBw
    have hlen1 := har1.len
    have hcap := hwf1.cap_le
    have hwf1' := hrep1.1.wf2
    obtain ⟨htc, hfc0, -, hsC, -⟩ := live_facts2 hrep1.1 hvc
    have hjc : s.regs.rbp.toBitVec.toNat < x1.img.us.length := by
      have := Node.units_pos (.e vc); rw [hbp]; lia
    have hC8 : BitVec.setWidth 8 (x1.img.us.getD s.regs.rbp.toBitVec.toNat 0#32) =
        BitVec.ofNat 8 (Store.tagOf (.e vc)) := by
      rw [hbp]; exact LvlEq.tag8u htc (by cases vc <;> simp [Store.tagOf])
    have hrax : s1.regs.rax.toBitVec.toNat = v1.toNat := hres1
    simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
    rw [← hS, ← hB]
    xnorm
    refine FixRun.wpS_rdU (FixRun.rd_tagU (a := s.regs.r15.toBitVec) (idx := s.regs.rbp.toBitVec) (us := x1.img.us) (by xent) hjc)
      fun hT0 => ?_
    have hT0a : RdOK (s.regs.r15.toBitVec + s.regs.rbp.toBitVec * 4#64) 1 := WordRd.acc_unitR0 hBr (by lia)
    cases v1
    ·
      have hr0 : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hrax)
      have hz : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by rw [hr0]; rfl
      by_cases hA : ∃ f y, vc = .app f y
      · obtain ⟨f, y, rfl⟩ := hA
        replace hC8 : BitVec.setWidth 8 (x1.img.us.getD s.regs.rbp.toBitVec.toNat 0#32) = 5#8 := hC8
        have hfc : x1.img.us.getD (c + 1) 0 = BitVec.ofNat 32 f ∧ x1.img.us.getD (c + 2) 0 = BitVec.ofNat 32 y := hfc0
        obtain ⟨⟨hlf, hf3⟩, hly, hy3⟩ := ConLecheX86.Prove.F11.WalkPureAux.kids hwf1 hvc
        have hf32 : f < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf1' hlf
        have hy32 : y < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf1' hly
        have hwC : @LE.le Nat instLENat (c + 3) x1.img.us.length := by
          simp only [Node.units, Node.small, ite_true] at hsC; exact hsC
        obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
        obtain ⟨htf, hff0, -, hsF, -⟩ := live_facts2 hrep1.1 hvf
        have hwF : @LT.lt Nat instLTNat f x1.img.us.length := by
          have := Node.units_pos (.e vf); lia
        have E2 := fun (_ : Unit) => (⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hbx, hφ, hF,
            hM, h24⟩, ⟨hsN, hs32, hc32, hφ1, hΦ1, hm1, hm1', hrax, hvc⟩, ⟨htc, hsC, hlf, hf3, hly, hy3, hf32, hy32,
            hvf⟩, ⟨htf, hsF⟩⟩ :
            (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _))
        clear hsp hal h12 h13 h14 h15 hdf hS hB hlim hge hφn hφt hbx hφ hF hM h24 hsN hs32 hc32 hφ1 hΦ1 hm1 hm1' hrax
          hvc htc hsC hlf hf3 hly hy3 hf32 hy32 hvf htf hsF
        have hj1 : s.regs.rbp.toBitVec.toNat + 1 < x1.img.us.length := by rw [hbp]; exact Nat.lt_of_lt_of_le (by lia) hwC
        refine FixRun.wpS_rdU (WordRd.rd_u32 (a := s.regs.r15.toBitVec) (idx := s.regs.rbp.toBitVec) (us := x1.img.us) (c := 4)
          (by xent) rfl rfl hj1) fun hU1 => ?_
        have hU1a : RdOK (s.regs.r15.toBitVec + s.regs.rbp.toBitVec * 4#64 + 4#64) 4 :=
          WordRd.acc_unitR (c := 4) hBr (by lia) (by decide)
        bv_hiddenK (xstep 5)
        all_goals bv_pruneK
        clear hU1 hU1a hj1 hT0 hT0a
        all_goals obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hbx, hφ, hF, hM, h24⟩,
                    ⟨hsN, hs32, hc32, hφ1, hΦ1, hm1, hm1', hrax, hvc⟩, ⟨htc, hsC, hlf, hf3, hly, hy3, hf32, hy32,
                    hvf⟩, ⟨htf, hsF⟩⟩ := E2 ()
        generalize hRA : BitVec.setWidth 64 (x1.img.us.getD (s.regs.rbp.toBitVec.toNat + 1) 0#32) = rA
        have hrf : rA.toNat = f := by rw [← hRA, hbp]; exact unit_val hfc.1 hf32
        have hF8 : BitVec.setWidth 8 (x1.img.us.getD rA.toNat 0#32) = BitVec.ofNat 8 (Store.tagOf (.e vf)) := by
          rw [hrf]; exact LvlEq.tag8u htf (by cases vf <;> simp [Store.tagOf])
        have hrL : rA.toNat < x1.img.us.length := by rw [hrf]; exact hwF
        refine FixRun.wpS_rdU (FixRun.rd_tagU (a := s.regs.r15.toBitVec) (idx := rA) (us := x1.img.us) (by xent) hrL)
          fun hT1 => ?_
        have hT1a : RdOK (s.regs.r15.toBitVec + rA * 4#64) 1 := WordRd.acc_unitR0 hBr (by lia)
        by_cases hA2 : ∃ g a, vf = .app g a
        · obtain ⟨g, a, rfl⟩ := hA2
          replace hF8 : BitVec.setWidth 8 (x1.img.us.getD rA.toNat 0#32) = 5#8 := hF8
          have E3 := fun (_ : Unit) => (⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hbx, hbp,
              hφ, hF, hM⟩, ⟨h24, hsN, hs32, hc32, hφ1, hΦ1, hjc, hm1, hm1'⟩, ⟨hrax, hr0, hz, hvc, htc, hsC, hC8, hlf,
              hf3⟩, ⟨hly, hy3, hf32, hy32, hRA, hvf, htf, hsF⟩⟩ :
              (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
              _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
          clear hsp hal h12 h13 h14 h15 hdf hS hB hlim hge hφn hφt hbx hbp hφ hF hM h24 hsN hs32 hc32 hφ1 hΦ1 hjc hm1
            hm1' hrax hr0 hz hvc htc hsC hC8 hlf hf3 hly hy3 hf32 hy32 hRA hvf htf hsF
          bv_hiddenK (xstep 2)
          all_goals bv_pruneK
          all_goals obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hbx, hbp, hφ, hF, hM⟩,
                      ⟨h24, hsN, hs32, hc32, hφ1, hΦ1, hjc, hm1, hm1'⟩, ⟨hrax, hr0, hz, hvc, htc, hsC, hC8, hlf, hf3⟩,
                      ⟨hly, hy3, hf32, hy32, hRA, hvf, htf, hsF⟩⟩ := E3 ()
          xcut (Cut.twoS c f y g a F1 σc σ1 x1 φ1)
          case pre =>
            exact ⟨⟨hsp, hal, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, hlim, hge, hφn, hφt,
              hacc, harea, hbx, hbp, hrep1, hG1, hX1, hΦ1, hX1_pk, LiveE.ext hext1' hls⟩, hvc, hvf, hrf, hF, hM, hm1'⟩
          case mem => simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm
          case meas => lia
        by_cases hK2 : ∃ nm us, vf = .const nm us
        · obtain ⟨nm, us, rfl⟩ := hK2
          replace hF8 : BitVec.setWidth 8 (x1.img.us.getD rA.toNat 0#32) = 4#8 := hF8
          have hwF3 : @LE.le Nat instLENat (f + 4) x1.img.us.length := by
            simp only [Node.units, Node.small, Bool.false_eq_true, ite_false, Node.words] at hsF; lia
          have hff : u64At x1.img.us (f + 2) = pack nm us := hff0
          obtain ⟨hlus, hnm, hus⟩ := const_kid hwf1 hvf
          have hf32' : @LT.lt Nat instLTNat f (2 ^ 32) := hf32
          have hnm' : @LT.lt Nat instLTNat nm f := hnm
          have hus' : @LT.lt Nat instLTNat us f := hus
          have hnm32 : @LT.lt Nat instLTNat nm (2 ^ 32) := by lia
          have hus32 : @LT.lt Nat instLTNat us (2 ^ 32) := by lia
          obtain ⟨hff2, hff3⟩ := u64At_pack hff hnm32 hus32
          have hdn := const_dn hwf1 hvf
          obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hlus
          have hsU := span_ls hwf1 hl
          have hwU : @LE.le Nat instLENat (us + 4) x1.img.us.length := span_ls2 hrep1.1 hl
          have hLw := ls_len_word har1 hl
          have hrc : (BitVec.setWidth 64 (x1.img.us.getD (rA.toNat + 3) 0#32)).toNat = us := by
            rw [hrf]; exact unit_val hff3 hus32
          have hri : (BitVec.setWidth 64 (x1.img.us.getD (rA.toNat + 2) 0#32)).toNat = nm := by
            rw [hrf]; exact unit_val hff2 hnm32
          have hri' := ri32 hri
          have hne5 : (BitVec.setWidth 8 (x1.img.us.getD rA.toNat 0#32) == 5#8) = false := by
            rw [hF8]; decide
          have hL : u64At x1.img.us ((BitVec.setWidth 64 (x1.img.us.getD (rA.toNat + 3) 0#32)).toNat + 2) =
              BitVec.ofNat 64 l.length := by
            rw [hrc]; exact hLw
          have hOK1 : V.hOK x.fe σ1.store x1.hs := hrep1.2.2.2.1
          obtain ⟨hHl, hHN⟩ := hH x.fe σ1.store x1.hs hOK1 hwf1'
          obtain ⟨-, -, ho, ht⟩ := hHN σ1 (hI.store σ1)
          have hHr : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x1.hs.length) := by
            rw [hS]; exact hacc1.2.2.2.1
          have hone := ConLecheX86.F2.Prove.F11.Iota.annEq_one hI x.fe (F := F1) hm1' hvc hvf hl ho ht
          have E9 := fun (_ : Unit) => (⟨⟨hL, hLw, hff, hsp, hal, h12, h13, h14, h15⟩, ⟨hdf, hS, hB, hlim, hge, hφn,
              hφt, hbx, hφ⟩, ⟨hF, hM, h24, hsN, hs32, hc32, hφ1, hΦ1, hjc⟩, ⟨hm1, hm1', hrax, hvc, htc, hsC, hC8,
              hlf, hf3⟩, ⟨hly, hy3, hf32, hy32, hwC, hRA, hvf, htf, hsF⟩, ⟨hA2, hlus, hnm, hus, hf32', hnm', hus',
              hnm32, hus32⟩, ⟨hff2, hff3, hdn, hl, hsU, hri, hri', hne5, hHl⟩, ⟨ho, ht⟩⟩ :
              (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
              ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _
              ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _))
          clear hL hLw hff hsp hal h12 h13 h14 h15 hdf hS hB hlim hge hφn hφt hbx hφ hF hM h24 hsN hs32 hc32 hφ1 hΦ1
            hjc hm1 hm1' hrax hvc htc hsC hC8 hlf hf3 hly hy3 hf32 hy32 hwC hRA hvf htf hsF hA2 hlus hnm hus hf32'
            hnm' hus' hnm32 hus32 hff2 hff3 hdn hl hsU hri hri' hne5 hHl ho ht
          have hr3L : rA.toNat + 3 < x1.img.us.length := by rw [hrf]; exact hwF3
          have hr2L : rA.toNat + 2 < x1.img.us.length := by lia
          refine FixRun.wpS_rdU (WordRd.rd_u32 (a := s.regs.r15.toBitVec) (idx := rA) (us := x1.img.us) (c := 12)
            (by xent) rfl rfl hr3L) fun hU3 => ?_
          have hU3a : RdOK (s.regs.r15.toBitVec + rA * 4#64 + 12#64) 4 := WordRd.acc_unitR (c := 12) hBr (by lia) (by decide)
          iterate 6 (first | ann_has_u64At | (xstep 1; all_goals (try (first | ((have hc : ((BitVec.setWidth 8 (x1.img.us.getD rA.toNat 0#32)) == 4#8) = false := (by assumption)); rw [hF8] at hc; exact absurd hc (by decide)) | ((have hc : (BitVec.setWidth 8 (x1.img.us.getD rA.toNat 0#32)) = 5#8 := (by assumption)); rw [hF8] at hc; exact absurd hc (by decide))))))
          all_goals obtain ⟨⟨hL, hLw, hff, hsp, hal, h12, h13, h14, h15⟩, ⟨hdf, hS, hB, hlim, hge, hφn, hφt, hbx,
                      hφ⟩, ⟨hF, hM, h24, hsN, hs32, hc32, hφ1, hΦ1, hjc⟩, ⟨hm1, hm1', hrax, hvc, htc, hsC, hC8, hlf,
                      hf3⟩, ⟨hly, hy3, hf32, hy32, hwC, hRA, hvf, htf, hsF⟩, ⟨hA2, hlus, hnm, hus, hf32', hnm',
                      hus', hnm32, hus32⟩, ⟨hff2, hff3, hdn, hl, hsU, hri, hri', hne5, hHl⟩, ⟨ho, ht⟩⟩
                      := E9 ()
          by_cases hl1 : l.length = 1
          · have hL1 : (u64At x1.img.us ((BitVec.setWidth 64 (x1.img.us.getD (rA.toNat + 3) 0#32)).toNat + 2) ==
                1#64) = true := by
              rw [hL, hl1] <;> decide
            ann_has_u64At
            clear hL hLw hff
            generalize u64At x1.img.us ((BitVec.setWidth 64 (x1.img.us.getD (rA.toNat + 3) 0#32)).toNat + 2) = A at *
            refine FixRun.wpS_rdU (WordRd.rd_hslot (S := s.regs.r14.toBitVec) (hs := x1.hs) 63 8444 (by xent) (by lia) rfl
              (by decide)) fun hH1 => ?_
            refine FixRun.wpS_rdU (WordRd.rd_hslot (S := s.regs.r14.toBitVec) (hs := x1.hs) 64 8448 (by xent) (by lia) rfl
              (by decide)) fun hH2 => ?_
            have hR1 := hslot_rd hHr (c := 8444#64) (d := 252#64) (by decide)
              (by rw [show (252#64 : BitVec 64).toNat = 252 from rfl]; lia)
            have hR2 := hslot_rd hHr (c := 8448#64) (d := 256#64) (by decide)
              (by rw [show (256#64 : BitVec 64).toNat = 256 from rfl]; lia)
            clear hU3 hU3a hT1 hT1a
            refine FixRun.wpS_rdU (WordRd.rd_u32 (a := s.regs.r15.toBitVec) (idx := rA) (us := x1.img.us) (c := 8)
              (by xent) rfl rfl hr2L) fun hU2 => ?_
            have hU2a : RdOK (s.regs.r15.toBitVec + rA * 4#64 + 8#64) 4 := WordRd.acc_unitR (c := 8) hBr (by lia) (by decide)
            have E4 := fun (_ : Unit) => (⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hbx,
                hbp, hφ, hF, hM⟩, ⟨h24, hsN, hs32, hc32, hφ1, hΦ1, hjc, hm1, hm1'⟩, ⟨hrax, hr0, hz, hvc, htc, hsC,
                hC8, hlf, hf3⟩, ⟨hly, hy3, hf32, hy32, hwC, hRA, hvf, htf, hsF⟩, ⟨hA2, hlus, hnm, hus, hf32',
                hnm', hus', hff2⟩, ⟨hff3, hdn, hl, hsU, hri', ho, ht, hl1⟩⟩ :
                (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
                ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _
                ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
            clear hsp hal h12 h13 h14 h15 hdf hS hB hlim hge hφn hφt hbx hbp hφ hF hM h24 hsN hs32 hc32 hφ1 hΦ1 hjc
              hm1 hm1' hrax hr0 hz hvc htc hsC hC8 hlf hf3 hly hy3 hf32 hy32 hwC hRA hvf htf hsF hA2 hlus hnm hus
              hf32' hnm' hus' hff2 hff3 hdn hl hsU hri' ho ht hl1
            xrunH hk
            all_goals obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hbx, hbp, hφ, hF,
                        hM⟩, ⟨h24, hsN, hs32, hc32, hφ1, hΦ1, hjc, hm1, hm1'⟩, ⟨hrax, hr0, hz, hvc, htc, hsC, hC8,
                        hlf, hf3⟩, ⟨hly, hy3, hf32, hy32, hwC, hRA, hvf, htf, hsF⟩, ⟨hA2, hlus, hnm, hus, hf32',
                        hnm', hus', hff2⟩, ⟨hff3, hdn, hl, hsU, hri', ho, ht, hl1⟩⟩ := E4 ()
            · rename_i hq
              xcut (Cut.one c f y nm F1 σ1 x1 φ1)
              case pre =>
                exact ⟨⟨hsp, hal, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, hlim, hge, hφn, hφt,
                  hacc, harea, hbx, hbp, hrep1, hG1, hX1, hΦ1, hX1_pk, LiveE.ext hext1' hls⟩, hvc, hF, hdn, hri,
                  hM.trans (hone.trans (if_pos ⟨hl1, by first | simp [slot_eq hri' hq] | simp [slot_eq2 hri hq]⟩))⟩
              case mem => simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm
              case meas => lia
            · rename_i hq1 hq2
              first | (have hn1 := slot_ne hri' hq1; have hn2 := slot_ne hri' hq2) | (have hn1 := slot_ne2 hri hq1; have hn2 := slot_ne2 hri hq2)
              xcut (Cut.no σ1 x1 φ1)
              case pre =>
                exact ⟨hsp, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, h24, harea,
                  hM.trans (hone.trans (if_neg (ann_no hn1 hn2))), hrep1, hG1, hX1, hΦ1, hX1_pk⟩
              case mem => simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm
              case meas => lia
            · rename_i hq
              xcut (Cut.one c f y nm F1 σ1 x1 φ1)
              case pre =>
                exact ⟨⟨hsp, hal, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, hlim, hge, hφn, hφt,
                  hacc, harea, hbx, hbp, hrep1, hG1, hX1, hΦ1, hX1_pk, LiveE.ext hext1' hls⟩, hvc, hF, hdn, hri,
                  hM.trans (hone.trans (if_pos ⟨hl1, by first | simp [slot_eq hri' hq] | simp [slot_eq2 hri hq]⟩))⟩
              case mem => simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm
              case meas => lia
          · have hL1 : (u64At x1.img.us ((BitVec.setWidth 64 (x1.img.us.getD (rA.toNat + 3) 0#32)).toNat + 2) ==
                1#64) = false := by
              rw [hL]
              have h3 : @LE.le Nat instLENat (us + (2 + (l.length + 1) / 2)) σ1.store.cap := hsU
              have h4 : l.length < 2 ^ 64 := by lia
              simp only [beq_eq_false_iff_ne, ne_eq]
              intro h
              apply hl1
              have h5 := congrArg BitVec.toNat h
              simp only [BitVec.toNat_ofNat] at h5
              lia
            ann_has_u64At
            clear hL hLw hff
            generalize u64At x1.img.us ((BitVec.setWidth 64 (x1.img.us.getD (rA.toNat + 3) 0#32)).toNat + 2) = A at *
            have E5 := fun (_ : Unit) => (⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hbx,
                hbp, hφ, hF, hM⟩, ⟨h24, hsN, hs32, hc32, hφ1, hΦ1, hjc, hm1, hm1'⟩, ⟨hrax, hr0, hz, hvc, htc, hsC,
                hC8, hlf, hf3⟩, ⟨hly, hy3, hf32, hy32, hwC, hRA, hvf, htf, hsF⟩, ⟨hA2, hlus, hnm, hus, hf32',
                hnm', hus', hff2⟩, ⟨hff3, hdn, hl, hsU, hri', ho, ht, hl1⟩⟩ :
                (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
                ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _
                ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
            clear hsp hal h12 h13 h14 h15 hdf hS hB hlim hge hφn hφt hbx hbp hφ hF hM h24 hsN hs32 hc32 hφ1 hΦ1 hjc
              hm1 hm1' hrax hr0 hz hvc htc hsC hC8 hlf hf3 hly hy3 hf32 hy32 hwC hRA hvf htf hsF hA2 hlus hnm hus
              hf32' hnm' hus' hff2 hff3 hdn hl hsU hri' ho ht hl1
            bv_hiddenK (xstep 1)
            all_goals bv_pruneK
            all_goals obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hbx, hbp, hφ, hF,
                        hM⟩, ⟨h24, hsN, hs32, hc32, hφ1, hΦ1, hjc, hm1, hm1'⟩, ⟨hrax, hr0, hz, hvc, htc, hsC, hC8,
                        hlf, hf3⟩, ⟨hly, hy3, hf32, hy32, hwC, hRA, hvf, htf, hsF⟩, ⟨hA2, hlus, hnm, hus, hf32',
                        hnm', hus', hff2⟩, ⟨hff3, hdn, hl, hsU, hri', ho, ht, hl1⟩⟩ := E5 ()
            xcut (Cut.no σ1 x1 φ1)
            case pre =>
              exact ⟨hsp, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, h24, harea,
                hM.trans (hone.trans (if_neg (fun h => hl1 h.1))), hrep1, hG1, hX1, hΦ1, hX1_pk⟩
            case mem => simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm
            case meas => lia
        · have hne5 : (BitVec.setWidth 8 (x1.img.us.getD rA.toNat 0#32) == 5#8) = false := by
            rw [hF8]; cases vf <;> first | exact absurd ⟨_, _, rfl⟩ hA2 | exact absurd ⟨_, _, rfl⟩ hK2 | simp [Store.tagOf]
          have hne4 : (BitVec.setWidth 8 (x1.img.us.getD rA.toNat 0#32) == 4#8) = false := by
            rw [hF8]; cases vf <;> first | exact absurd ⟨_, _, rfl⟩ hA2 | exact absurd ⟨_, _, rfl⟩ hK2 | simp [Store.tagOf]
          have E6 := fun (_ : Unit) => (⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hbx, hbp,
              hφ, hF, hM⟩, ⟨h24, hsN, hs32, hc32, hφ1, hΦ1, hjc, hm1, hm1'⟩, ⟨hrax, hr0, hz, hvc, htc, hsC, hC8, hlf,
              hf3⟩, ⟨hly, hy3, hf32, hy32, hwC, hvf, htf, hsF, hRA⟩, ⟨hF8, hA2, hK2⟩⟩ :
              (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
              _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _))
          clear hsp hal h12 h13 h14 h15 hdf hS hB hlim hge hφn hφt hbx hbp hφ hF hM h24 hsN hs32 hc32 hφ1 hΦ1 hjc hm1
            hm1' hrax hr0 hz hvc htc hsC hC8 hlf hf3 hly hy3 hf32 hy32 hwC hvf htf hsF hRA hF8 hA2 hK2
          bv_hiddenK (xstep 4)
          all_goals bv_pruneK
          all_goals obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hbx, hbp, hφ, hF, hM⟩,
                      ⟨h24, hsN, hs32, hc32, hφ1, hΦ1, hjc, hm1, hm1'⟩, ⟨hrax, hr0, hz, hvc, htc, hsC, hC8, hlf, hf3⟩,
                      ⟨hly, hy3, hf32, hy32, hwC, hvf, htf, hsF, hRA⟩, ⟨hF8, hA2, hK2⟩⟩ := E6 ()
          xcut (Cut.no σ1 x1 φ1)
          case pre =>
            exact ⟨hsp, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, h24, harea,
              hM.trans (ConLecheX86.F2.Prove.F11.Iota.annEq_other hI x.fe hm1' hvc hvf (by cases vf <;> first | exact absurd ⟨_, _, rfl⟩ hA2 | exact absurd ⟨_, _, rfl⟩ hK2 | simp [etag]) (by cases vf <;> first | exact absurd ⟨_, _, rfl⟩ hA2 | exact absurd ⟨_, _, rfl⟩ hK2 | simp [etag])), hrep1, hG1, hX1, hΦ1, hX1_pk⟩
          case mem => simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm
          case meas => lia
      · have hne : (BitVec.setWidth 8 (x1.img.us.getD s.regs.rbp.toBitVec.toNat 0#32) == 5#8) = false := by
          rw [hC8]; cases vc <;> first | exact absurd ⟨_, _, rfl⟩ hA | simp [Store.tagOf]
        have E7 := fun (_ : Unit) => (⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hbx, hbp,
            hφ, hF, hM⟩, ⟨h24, hsN, hs32, hc32, hφ1, hΦ1, hvc, htc, hsC⟩, ⟨hC8, hm1, hm1', hrax, hA⟩⟩ :
            (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _))
        clear hsp hal h12 h13 h14 h15 hdf hS hB hlim hge hφn hφt hbx hbp hφ hF hM h24 hsN hs32 hc32 hφ1 hΦ1 hvc htc
          hsC hC8 hm1 hm1' hrax hA
        bv_hiddenK (xstep 4)
        all_goals bv_pruneK
        all_goals obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hS, hB⟩, ⟨hlim, hge, hφn, hφt, hbx, hbp, hφ, hF, hM⟩,
                    ⟨h24, hsN, hs32, hc32, hφ1, hΦ1, hvc, htc, hsC⟩, ⟨hC8, hm1, hm1', hrax, hA⟩⟩ := E7 ()
        xcut (Cut.no σ1 x1 φ1)
        case pre =>
          exact ⟨hsp, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, h24, harea,
            hM.trans (ConLecheX86.F2.Prove.F11.Iota.annEq_notapp hI x.fe hm1' hvc (by cases vc <;> first | exact absurd ⟨_, _, rfl⟩ hA | simp [etag])), hrep1, hG1, hX1, hΦ1, hX1_pk⟩
        case mem => simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm
        case meas => lia
    ·
      have hr1 : s1.regs.rax.toBitVec = 1#64 := BitVec.eq_of_toNat_eq (by simpa using hrax)
      have hnz : (BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false := by rw [hr1]; rfl
      have E8 := fun (_ : Unit) => (⟨⟨h12, h13, h14, h15, hdf, hS, hB, hge, hφn⟩,
          ⟨hφt, hbx, hbp, hφ, hF, hM, hs32, hc32, hφ1⟩,
          ⟨hΦ1, hvc, htc, hsC, hC8, hm1, hm1', hrax, hr1⟩⟩ :
          (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧
          (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧
          (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
      clear h12 h13 h14 h15 hdf hS hB hge hφn hφt hbx hbp hφ hF hM hs32 hc32 hφ1
        hΦ1 hvc htc hsC hC8 hm1 hm1' hrax hr1
      clear hT0 hT0a
      bv_hiddenK (xstep 2)
      all_goals bv_pruneK
      xrunH hk
      obtain ⟨⟨h12, h13, h14, h15, hdf, hS, hB, hge, hφn⟩,
          ⟨hφt, hbx, hbp, hφ, hF, hM, hs32, hc32, hφ1⟩,
          ⟨hΦ1, hvc, htc, hsC, hC8, hm1, hm1', hrax, hr1⟩⟩ := E8 ()
      xend
      exact ae_ret V s.regs.rsp.toBitVec true σ1 x1 φ1 hsp rfl (by first | rfl | exact hdf)
        ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept h24 (hM.trans (ConLecheX86.F2.Prove.F11.Iota.annEq_yes hI x.fe hm1')) rfl hrep1 hG1 hX1 hΦ1 hX1_pk
        (by simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm)

end ConLecheX86.F2.Prove.F11.Iota.AnnEq
