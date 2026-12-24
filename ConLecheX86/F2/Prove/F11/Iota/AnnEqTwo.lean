import ConLecheX86.F2.Prove.F11.Iota.AnnEqCuts
import ConLecheX86.F2.Prove.F11.Iota.AnnModel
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
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Store.GivenReads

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

theorem r_no [I : IndCtx RState] {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.AnnEq.code k) (nd n : Nat) (x : KArgs V AE)
    (R : SepProp) (ra : Int64) (t : MachineData) (σc : RState) (xc : KImg V) (φc : Nat) :
    (cuts2 V nd n x R ra t).Region ((annEqC V nd n).Outcome 0 x R ra t) (.no σc xc φc) := by
  xenter hk
  obtain ⟨hsp, h12, h13, h14, h15, hdf, hkept, hS, hB, h24, harea, hM, hrep, hgeo, hext, hφ, hext_pk⟩ := hpre
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) h24
  rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hsr hsw
  simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
  rw [← hS, ← hB]
  xrunH hk
  xend
  exact ae_ret V s.regs.rsp.toBitVec false σc xc φc hsp rfl (by first | rfl | exact hdf)
    ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept h24 hM rfl hrep hgeo hext hφ hext_pk
    (by simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm)

omit [XHost] in
/-- One goal for all forms of a node but one: proved once from `A`, and used wherever `A` holds. -/
theorem once {A G : Prop} (f : A → G) (k : (A → G) → G) : G := k f

omit [XHost] in
theorem len_lt64 {us n cap : Nat} (h : us + (2 + (n + 1) / 2) ≤ cap) (hc : cap ≤ 2 ^ 32) : n < 2 ^ 64 := by lia

omit [XHost] in
theorem eq_one_of_mod {n : Nat} (h : n < 2 ^ 64) (h1 : n % 2 ^ 64 = 1 % 2 ^ 64) : n = 1 := by lia

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem r_twoS [I : IndCtx RState] (hI : ILaw I) (hH : HNames V) {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.AnnEq.code k)
    (nd n : Nat) (x : KArgs V AE) (R : SepProp) (ra : Int64) (t : MachineData) (c f y g a F : Nat)
    (σ0 σc : RState) (xc : KImg V) (φc : Nat) :
    (cuts2 V nd n x R ra t).Region ((annEqC V nd n).Outcome 0 x R ra t) (.twoS c f y g a F σ0 σc xc φc) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hS, hB, hlim, hge, hφn, hφt, hacc, harea, hbx, hbp,
    hrep, hgeo, hext, hφ, hext_pk, hls⟩, hvc, hvf, hrax, hF, hM, hm1⟩ := hpre
  have hacc' : KAcc V x.S x.B xc := hacc.of_geom hgeo
  have h24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have har1 := hrep.1.arena
  have hwf1 := hrep.1.wf
  have hBw : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := by rw [hB]; exact hacc'.1.2.1
  have hBr : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := hBw
  have hlen1 := har1.len
  have hcap := hwf1.cap_le
  have hwf1' := hrep.1.wf2
  obtain ⟨-, hfg, -, hsF, hf32⟩ := live_facts2 hrep.1 hvf
  have hwF3 : @LE.le Nat instLENat (f + 3) xc.img.us.length := by
    simp only [Node.units, Node.small, ite_true] at hsF; exact hsF
  have hfg : xc.img.us.getD (f + 1) 0 = BitVec.ofNat 32 g ∧ xc.img.us.getD (f + 2) 0 = BitVec.ofNat 32 a := hfg
  obtain ⟨⟨hlg, hg3⟩, hla, ha3⟩ := ConLecheX86.Prove.F11.WalkPureAux.kids hwf1 hvf
  have hg32 : g < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf1' hlg
  have ha32 : a < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf1' hla
  obtain ⟨vg, hvg⟩ := Option.isSome_iff_exists.mp hlg
  obtain ⟨htg, hgg0, -, hsG, -⟩ := live_facts2 hrep.1 hvg
  simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
  rw [← hS, ← hB]
  bv_hiddenK (xstep 2)
  all_goals bv_pruneK
  generalize hRG : BitVec.setWidth 64 (xc.img.us.getD (s.regs.rax.toBitVec.toNat + 1) 0#32) = rG
  have hrg : rG.toNat = g := by rw [← hRG, hrax]; exact unit_val hfg.1 hg32
  have hwG : @LT.lt Nat instLTNat g xc.img.us.length := by
    have := Node.units_pos (.e vg); lia
  have hG8 : BitVec.setWidth 8 (xc.img.us.getD rG.toNat 0#32) = BitVec.ofNat 8 (Store.tagOf (.e vg)) := by
    rw [hrg]; exact LvlEq.tag8u htg (by cases vg <;> simp [Store.tagOf])
  refine once (A := (BitVec.setWidth 8 (xc.img.us.getD rG.toNat 0#32) == 4#8) = false ∧ etag vg ≠ .const) ?_ ?_
  · rintro ⟨hne4, hnc⟩
    clear hG8
    bv_hiddenK (xstep 2)
    all_goals bv_pruneK
    xcut (Cut.no σc xc φc)
    case pre =>
      exact ⟨hsp, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, h24, harea,
        hM.trans (ConLecheX86.F2.Prove.F11.Iota.annEq_two_notconst hI x.fe hm1 hvc hvf hvg hnc), hrep, hgeo, hext, hφ, hext_pk⟩
    case mem => simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm
    case meas => lia
  intro key
  cases hvk'' : vg
  case const nm us =>
    clear key
    subst hvk''
    replace hG8 : BitVec.setWidth 8 (xc.img.us.getD rG.toNat 0#32) = 4#8 := hG8
    have hwG3 : @LE.le Nat instLENat (g + 4) xc.img.us.length := by
      simp only [Node.units, Node.small, Bool.false_eq_true, ite_false, Node.words] at hsG; lia
    have hgg : u64At xc.img.us (g + 2) = pack nm us := hgg0
    obtain ⟨hlus, hnm, hus⟩ := const_kid hwf1 hvg
    have hg32' : @LT.lt Nat instLTNat g (2 ^ 32) := hg32
    have hnm32 : @LT.lt Nat instLTNat nm (2 ^ 32) := by lia
    have hus32 : @LT.lt Nat instLTNat us (2 ^ 32) := by lia
    obtain ⟨hgg2, hgg3⟩ := u64At_pack hgg hnm32 hus32
    have hdn := const_dn hwf1 hvg
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hlus
    have hwU : @LE.le Nat instLENat (us + 4) xc.img.us.length := span_ls2 hrep.1 hl
    have hLw := ls_len_word har1 hl
    have hrc : (BitVec.setWidth 64 (xc.img.us.getD (rG.toNat + 3) 0#32)).toNat = us := by
      rw [hrg]; exact unit_val hgg3 hus32
    have hri : (BitVec.setWidth 64 (xc.img.us.getD (rG.toNat + 2) 0#32)).toNat = nm := by
      rw [hrg]; exact unit_val hgg2 hnm32
    have hOK1 : V.hOK x.fe σc.store xc.hs := hrep.2.2.2.1
    obtain ⟨hHl, hHN⟩ := hH x.fe σc.store xc.hs hOK1 hwf1'
    obtain ⟨ho, ht, -, -⟩ := hHN σc (hI.store σc)
    have hHr : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * xc.hs.length) := by
      rw [hS]; exact hacc'.2.2.2.1
    have htwo := ConLecheX86.F2.Prove.F11.Iota.annEq_two hI x.fe (F := F) hm1 hvc hvf hvg hl ho ht
    have hL : u64At xc.img.us ((BitVec.setWidth 64 (xc.img.us.getD (rG.toNat + 3) 0#32)).toNat + 2) =
        BitVec.ofNat 64 l.length := by
      rw [hrc]; exact hLw
    have hrU : (BitVec.setWidth 64 (xc.img.us.getD (rG.toNat + 3) 0#32)).toNat + 2 + 1 < xc.img.us.length := by
      rw [hrc]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hwU
    have hwG' : rG.toNat + 3 < xc.img.us.length := by rw [hrg]; exact hwG3
    refine ConLecheX86.F2.Store.Given.wpS_rd (ConLecheX86.F2.Store.Given.rd_tag (B := s.regs.r15.toBitVec) (i := rG) (us := xc.img.us)
      (by xent) (Nat.lt_of_le_of_lt (Nat.le_add_right _ 3) hwG')) (fun _ => ?_)
    xstep 2
    · rename_i hc
      rw [hG8] at hc
      exact absurd hc (by decide)
    refine ConLecheX86.F2.Store.Given.wpS_rd (ConLecheX86.F2.Store.Given.rd_unit (B := s.regs.r15.toBitVec) (i := rG) (us := xc.img.us)
      12 3 (by xent) rfl hwG') (fun _ => ?_)
    xstep 1
    refine ConLecheX86.F2.Store.Given.wpS_rd (ConLecheX86.F2.Store.Given.rd_pair (B := s.regs.r15.toBitVec)
      (i := BitVec.setWidth 64 (xc.img.us.getD (rG.toNat + 3) 0#32)) (us := xc.img.us) 8 2 (by xent) rfl hrU) (fun _ => ?_)
    xstep 1
    by_cases hl1 : l.length = 1
    · have hL1 : (u64At xc.img.us ((BitVec.setWidth 64 (xc.img.us.getD (rG.toNat + 3) 0#32)).toNat + 2) ==
          1#64) = true := by
        rw [hL, hl1] <;> decide
      have hR1 := hslot_rd hHr (c := 8436#64) (d := 244#64) (by decide)
        (by rw [show (244#64 : BitVec 64).toNat = 244 from rfl]; lia)
      have hR2 := hslot_rd hHr (c := 8440#64) (d := 248#64) (by decide)
        (by rw [show (248#64 : BitVec 64).toNat = 248 from rfl]; lia)
      have hri' := ri32 hri
      xstep 1
      · rename_i hc
        rw [hL1] at hc
        cases hc
      refine ConLecheX86.F2.Store.Given.wpS_rd (ConLecheX86.F2.Store.Given.rd_unit (B := s.regs.r15.toBitVec) (i := rG) (us := xc.img.us)
        8 2 (by xent) rfl (Nat.lt_of_succ_lt hwG')) (fun _ => ?_)
      xrunH hk
      · rename_i hq
        xcut (Cut.two c f y g a nm F σc xc φc)
        case pre =>
          exact ⟨⟨hsp, hal, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, hlim, hge, hφn, hφt,
            hacc, harea, hbx, hbp, hrep, hgeo, hext, hφ, hext_pk, hls⟩, hvc, hvf, hF, hdn, hri,
            hM.trans (htwo.trans (if_pos ⟨hl1, by first | simp [slot_eq hri' hq] | simp [slot_eq2 hri hq]⟩))⟩
        case mem => simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm
        case meas => lia
      · rename_i hq1 hq2
        first | (have hn1 := slot_ne hri' hq1; have hn2 := slot_ne hri' hq2) | (have hn1 := slot_ne2 hri hq1; have hn2 := slot_ne2 hri hq2)
        xcut (Cut.no σc xc φc)
        case pre =>
          exact ⟨hsp, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, h24, harea,
            hM.trans (htwo.trans (if_neg (ann_no hn1 hn2))), hrep, hgeo, hext, hφ, hext_pk⟩
        case mem => simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm
        case meas => lia
      · rename_i hq
        xcut (Cut.two c f y g a nm F σc xc φc)
        case pre =>
          exact ⟨⟨hsp, hal, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, hlim, hge, hφn, hφt,
            hacc, harea, hbx, hbp, hrep, hgeo, hext, hφ, hext_pk, hls⟩, hvc, hvf, hF, hdn, hri,
            hM.trans (htwo.trans (if_pos ⟨hl1, by first | simp [slot_eq hri' hq] | simp [slot_eq2 hri hq]⟩))⟩
        case mem => simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm
        case meas => lia
    · have hL1 : (u64At xc.img.us ((BitVec.setWidth 64 (xc.img.us.getD (rG.toNat + 3) 0#32)).toNat + 2) ==
          1#64) = false := by
        rw [hL]
        have h4 : l.length < 2 ^ 64 := by
          have h3 : @LE.le Nat instLENat (us + (2 + (l.length + 1) / 2)) σc.store.cap := span_ls hwf1 hl
          exact len_lt64 h3 hcap
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h
        apply hl1
        have h5 := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at h5
        exact eq_one_of_mod h4 h5
      ann_has_u64At
      clear hL hLw hgg
      generalize u64At xc.img.us ((BitVec.setWidth 64 (xc.img.us.getD (rG.toNat + 3) 0#32)).toNat + 2) = A at *
      xrunH hk
      xcut (Cut.no σc xc φc)
      case pre =>
        exact ⟨hsp, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, h24, harea,
          hM.trans (htwo.trans (if_neg (fun h => hl1 h.1))), hrep, hgeo, hext, hφ, hext_pk⟩
      case mem => simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; rw [← hS, ← hB]; xsep hm
      case meas => lia
  all_goals
    subst hvk''
    exact key ⟨by rw [hG8]; simp [Store.tagOf], by simp [etag]⟩

end ConLecheX86.F2.Prove.F11.Iota.AnnEq
