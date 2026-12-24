import ConLecheX86.F2.Prove.F7.StepBase2
import ConLecheX86.F2.Prove.F7.StepRec
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Store.GivenUnits
import ConLecheX86.F2.Store.GivenWords

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Step
open_if_ns ConLecheX86.Prove

open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm
open ConLecheX86.F2.Prove.F7.Loop (UnfoldM stepUC uwlC HDL limW resUW costUW wpS_callKJ)

noncomputable section

section Regions

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (UW : UnfoldM)

theorem r_out {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees V K UW nu n) (y : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sl : List (BitVec 64)) (σc : RState) (xc : KImg V) (φc : Nat) (v : DeltaStepH) :
    (cuts V K UW n y R ra t).Region ((stepUC V K UW n).Outcome 0 y R ra t) (.out sl σc xc φc v) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, -, hS, hB, hal, hlo1, harea, hlo, hφn, hφt, -, -⟩, hlen, hM, hres,
    hrep, hgeo, hext, hφ, hext_pk, hacc⟩ := hpre
  have hsl : cStackSlack = 331776 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hb : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 104#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [CutMem, FrameS] at hmem ⊢
  rw [← hsp] at hmem ⊢
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  xrun hk
  xend
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret V v σc xc φc ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ⟨hM, hres, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  · rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · rw [hb]
    exact ret_mem hlen (by have := harea.1; lia) (by have := harea.2.1; lia) hm

set_option maxHeartbeats 4000000 in
theorem r_quick {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees V K UW nu n) (y : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sl : List (BitVec 64)) (σc : RState) (xc : KImg V) (φc p q : Nat) :
    (cuts V K UW n y R ra t).Region ((stepUC V K UW n).Outcome 0 y R ra t) (.quick sl σc xc φc p q) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hlp, hlq, hM, hrep, hgeo, hext, hφ, hext_pk, hacc⟩ := hpre
  have hsl : cStackSlack = 331776 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hwf := hrep.1.wf
  have hp32 := hlp.lt32 hwf
  have hq32 := hlq.lt32 hwf
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  obtain ⟨vp, hvp⟩ := Option.isSome_iff_exists.mp hlp
  obtain ⟨vq, hvq⟩ := Option.isSome_iff_exists.mp hlq
  have hspp := span_of_viewE hrep.1 hvp
  have hspq := span_of_viewE hrep.1 hvq
  obtain ⟨⟨-, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hwB' : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := by rw [h15s]; exact hwB
  have hiPL : s.regs.rbx.toBitVec.toNat < xc.img.us.length := by rw [hbx]; lia
  have hiQL : s.regs.rbp.toBitVec.toNat < xc.img.us.length := by rw [hbp]; lia
  simp only [CutMem, FrameS, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := xc.img.us) (by xent) hwB' (fun hU => ?_)
  obtain ⟨rd1, ra1⟩ := hU.tag s.regs.rbp.toBitVec hiQL
  obtain ⟨rd0, ra0⟩ := hU.tag s.regs.rbx.toBitVec hiPL
  xrun hk
  all_goals first
  |
    have hAp : BitVec.setWidth 8 (xc.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) = 5#8 := by assumption
    have hAq : BitVec.setWidth 8 (xc.img.us.getD s.regs.rbp.toBitVec.toNat 0#32) = 5#8 := by assumption
    have hne : p ≠ q := by
      first
      | (have h : (BitVec.setWidth 32 s.regs.rbx.toBitVec == BitVec.setWidth 32 s.regs.rbp.toBitVec) = false := by
            assumption
         intro he; rw [beq_eq_false_iff_ne] at h; exact h ((lo32_eq_iff hbx hbp hp32 hq32).mpr he))
      | (have h : (BitVec.setWidth 32 s.regs.rbp.toBitVec == BitVec.setWidth 32 s.regs.rbx.toBitVec) = false := by
            assumption
         intro he; rw [beq_eq_false_iff_ne] at h; exact h ((lo32_eq_iff hbp hbx hq32 hp32).mpr he.symm))
    rw [hbx] at hAp
    rw [hbp] at hAq
    have hq0 := qd_app_app (k := K y.fe n y.e) (d := y.a.d) hne (isApp_of_tag8 hrep.1.arena hlp hAp)
      (isApp_of_tag8 hrep.1.arena hlq hAq)
    have hdq := dq_run hq0
    xcut (.out sl σc xc φc (.cont p q))
    · refine ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt, hla,
        hlb⟩, hlen, hM.trans hdq, ⟨rfl, ?_, hp32, hq32, hlp, hlq⟩, hrep, hgeo, hext, hφ, hext_pk, hacc⟩
      show (s.regs.rbp.toBitVec <<< 32 ||| s.regs.rbx.toBitVec).toNat = p + q * 2 ^ 32
      rw [toNat_shl_or (A := s.regs.rbx.toBitVec) (B := s.regs.rbp.toBitVec) (by rw [hbx]; exact hp32) (by rw [hbp]; exact hq32), hbx, hbp]
    · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
  |
    scallK hc.quick with (⟨y.S, y.B, y.fe, xc, σc, φc, y.e, y.lo, y.lim, ⟨p, q, y.a.d⟩⟩ : KArgs V HHD) (frame := F1)
    case hmem =>
      simp only [KAt, KCells, StoreCells2]; rw [← h15s]
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hbx, hbp, h12, hlp, hlq⟩
    case hrep => exact hrep
    case hn => show φc ≤ n; lia
    case htop => show φc ≤ fuelTop; lia
    case hlo => exact hlo
    case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hacc
    case hxacc => trivial
    case harea =>
      have := harea.below (n := 112) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (any_absorb hm')))
    case hret =>
      intro s1 o σ1 x1 φ1 hq hres hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [KAt]
      have hdq := dq_run hq
      xrun hk
      all_goals first
      |
        have ho : o = none := ob_two hres (by assumption) (by assumption)
        subst ho
        xcut (.out sl σ1 x1 φ1 (.cont p q))
        · refine ⟨⟨hsp, rfl, hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen,
            hM.trans hdq, ⟨rfl, ?_, hp32, hq32, hlp.ext hext1, hlq.ext hext1⟩,
            hrep1, hgeo.trans hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hacc.of_geom hgeo1⟩
          show (s.regs.rbp.toBitVec <<< 32 ||| s.regs.rbx.toBitVec).toNat = p + q * 2 ^ 32
          rw [toNat_shl_or (A := s.regs.rbx.toBitVec) (B := s.regs.rbp.toBitVec) (by rw [hbx]; exact hp32) (by rw [hbp]; exact hq32), hbx, hbp]
        · simp only [CutMem, FrameS]; rw [← hsp]; xsep hm
      |
        have ho : o = some true := ob_one hres (by assumption)
        subst ho
        xcut (.out sl σ1 x1 φ1 .eq)
        · exact ⟨⟨hsp, rfl, hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen,
            hM.trans hdq, rfl, hrep1, hgeo.trans hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hacc.of_geom hgeo1⟩
        · simp only [CutMem, FrameS]; rw [← hsp]; xsep hm
      |
        have ho : o = some false := ob_zero hres (by assumption)
        subst ho
        xcut (.out sl σ1 x1 φ1 .diff)
        · exact ⟨⟨hsp, rfl, hkept, h14, h15, h12, hS, hB, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen,
            hM.trans hdq, rfl, hrep1, hgeo.trans hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hacc.of_geom hgeo1⟩
        · simp only [CutMem, FrameS]; rw [← hsp]; xsep hm

omit [XHost] in
theorem const_name_unit {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h n us : Handle}
    (hv : st.viewE? h = some (.const n us)) :
    img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 n ∧ n < 2 ^ 32 ∧ h + 8 ≤ img.us.length := by
  obtain ⟨-, -, hn32, -, hpk⟩ := ha_viewE_const2 hok hv
  obtain ⟨-, -, -, hend, -⟩ := live_facts2 hok hv
  have hu4 : (Node.e (NodeE.const n us)).units = 8 := by simp [Node.units, Node.small, Node.words]
  refine ⟨?_, hn32, by rw [hu4] at hend; exact hend⟩
  have h1 := ConLecheX86.Prove.Store.u64At_low img.us (h + 2)
  rw [hpk] at h1
  apply BitVec.eq_of_toNat_eq
  rw [show (0#32 : BitVec 32) = 0 from rfl, ← h1, BitVec.toNat_ofNat]
  simp only [pack, BitVec.toNat_ofNat]
  lia

set_option maxHeartbeats 4000000 in
/-- The dispatch with at most one side unfoldable. -/
theorem r_disp_one {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees V K UW nu n) (hfv : ViewFindStable V) (y : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA : Nat) (ub : Bool) (hintB : ReducibilityHint) (hB φc : Nat) (hnt : ¬ (ua = true ∧ ub = true)) :
    (cuts V K UW n y R ra t).Region ((stepUC V K UW n).Outcome 0 y R ra t) (.disp sl ua hintA hA ub hintB hB φc) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hHA, hSA, hHB, hSB, hφ, hrep, hacc⟩ := hpre
  have hsl : cStackSlack = 331776 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  obtain ⟨e0, e2, e3, e4⟩ := hSA
  obtain ⟨e1, e5, e6, e7⟩ := hSB
  simp only [show 2 + 3 * 0 = 2 from rfl, show 3 + 3 * 0 = 3 from rfl,
    show 4 + 3 * 0 = 4 from rfl, show 2 + 3 * 1 = 5 from rfl, show 3 + 3 * 1 = 6 from rfl,
    show 4 + 3 * 1 = 7 from rfl] at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [CutMem, FrameS, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  obtain ⟨happA, hlhA, huA, hhA, hhtA⟩ := hHA
  obtain ⟨happB, hlhB, huB, hhB, hhtB⟩ := hHB
  cases ua <;> cases ub <;> simp only [Bool.toNat_false, Bool.toNat_true] at e2 e5
  ·
    xrun hk
    xcut (.out sl y.σ y.x φc .unknown)
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, step_ff huA huB, rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ, fun _ _ _ => rfl, hacc⟩
    · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
  ·
    obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hlhA
    have hwf := hrep.1.wf
    have ha32 := hla.lt32 hwf
    have hb32 := hlb.lt32 hwf
    have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 112) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    obtain ⟨nx, hnx, hsox⟩ := hc.sox
    xrun hk
    ·
      scallK hsox with
        (⟨y.S, y.B, y.fe, y.x, y.σ, φc, y.e, y.lo, y.lim, ⟨y.a.a, y.a.b⟩⟩ : KArgs V ConLecheX86.Prove.F7.HH) (frame := F1)
      case hmem => simp only [KAt, KCells, StoreCells2]; rw [← h15s]; xent
      case h14 => rw [h14]; exact hS
      case h15 => rw [h15]; exact hB15
      case hregs =>
        simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hbx, hbp, hla, hlb⟩
      case hrep => exact hrep
      case hn => exact Nat.le_trans hφ hφt
      case htop => exact Nat.le_trans hφ hφt
      case hlo => exact hlo
      case hneed => show y.lo.toNat + nx + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact hacc
      case hxacc => trivial
      case harea => exact harea'
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (any_absorb hm')))
      case hret =>
        intro s1 o σ1 x1 φ1 hx1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
        have hacc1 := hacc.of_geom hgeo1
        have hva1 := hext1.viewE? hva
        have hsp1 := span_of_viewE hrep1.1 hva1
        have happ1 := ConLecheX86.F2.Prove.F7.Arm.appFnS_extH hext1 _ happA
        have hlX1 := hla.ext hext1
        obtain ⟨⟨-, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc1
        have hwB' : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by rw [h15s]; exact hwB
        have hi0 : (sl.getD 0 0#64).toNat = hA := by
          rw [e0]; simp only [BitVec.toNat_ofNat]; lia
        have hiL : (sl.getD 0 0#64).toNat < x1.img.us.length := by rw [hi0]; lia
        have ht1 := tag8 hrep1.1.arena hva1
        simp only [KAt, KCells, StoreCells2]
        rw [← h15s]
        xnorm
        refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x1.img.us) (by xent) hwB' (fun hU => ?_)
        obtain ⟨rd0, ra0⟩ := hU.tag (sl.getD 0 0#64) hiL
        xrun hk
        ·
          obtain ⟨r', ho, hr1, hrl⟩ := resOHs_ne32 hres1 (by assumption)
          subst ho
          xcut (.quick sl σ1 x1 φ1 r' y.a.b)
          · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn,
                  hφt, hla, hlb⟩, hlen, hr1, hbp, hrl, hlb.ext hext1,
              step_ft_lit huA huB hx1, hrep1, hgeo1, hext1, Nat.le_trans hφ1 hφ, hext1_pk, hacc1⟩
          · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
        ·
          have ho : o = none := resOHs_zero32 hrep1.1 hres1 (by assumption)
          subst ho
          rename_i hne
          rw [hi0, ht1] at hne
          have hnp : headIsProjH y.a.a σ1 = .ok (false, σ1) := by
            rw [headIsProj_tag happ1 hva1]
            have : tagOf (.e va) ≠ 11 := fun h => by rw [h] at hne; exact absurd hne (by decide)
            rw [beq_eq_false_iff_ne.mpr this]
          xcut (.unfB sl σ1 x1 φ1)
          · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn,
                  hφt, hla, hlb⟩, hlen, hbx, hbp,
              step_ft_np huA huB hx1 hnp, ⟨hrep1, hgeo1, hext1, Nat.le_trans hφ1 hφ, hext1_pk, hacc1⟩,
              ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_ext hext1 (hfv hrep.2.2.1 hrep1.2.2.1) huB⟩
          · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
        ·
          have ho : o = none := resOHs_zero32 hrep1.1 hres1 (by assumption)
          subst ho
          have htag : BitVec.setWidth 8 (x1.img.us.getD (sl.getD 0 0#64).toNat 0#32) = 11#8 := by assumption
          rw [hi0, ht1, tag8_eq_iff _ _ (by decide : 11 < 32)] at htag
          have hp : headIsProjH y.a.a σ1 = .ok (true, σ1) := by
            rw [headIsProj_tag happ1 hva1, htag]; rfl
          scallK hc.knot with
            (⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim, ⟨y.a.a, false, y.a.d⟩⟩ : KArgs V HFD) (frame := F2)
          case hmem => simp only [KAt, KCells, StoreCells2]; rw [← h15s]; xent
          case h14 => rw [h14]; exact hS
          case h15 => rw [h15]; exact hB15
          case hregs =>
            simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            exact ⟨hbx, rfl, h12, hlX1⟩
          case hrep => exact hrep1
          case hn => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφn)
          case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
          case hlo => exact hlo
          case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
          case hacc => exact hacc1
          case hxacc => trivial
          case harea => exact harea'
          case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
          case hdf => first | rfl | exact hdf
          case hend =>
            intro ra' a' s' hg' hm'
            exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (any_absorb hm')))
          case hret =>
            intro s2 r' σ2 x2 φ2 hw hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
            simp only [KAt]
            have h2_32 := hres2.2.lt32 hrep2.1.wf
            xrun hk
            ·
              rename_i heq
              have hr' : r' = y.a.a := ((lo32_eq_iff hbx hres2.1 ha32 h2_32).mp heq).symm
              subst hr'
              xcut (.unfB sl σ2 x2 φ2)
              · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn,
                      hφt, hla, hlb⟩, hlen, hbx, hbp,
                  step_ft_same huA huB hx1 hp hw, ⟨hrep2, hgeo1.trans hgeo2, hext1.trans hext2,
                      Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk, hacc1.of_geom hgeo2⟩,
                  ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_ext (hext1.trans hext2) (hfv hrep.2.2.1 hrep2.2.2.1) huB⟩
              · simp only [CutMem, FrameS]; rw [← hsp]; xsep hm
            ·
              rename_i hne
              have hne' : r' ≠ y.a.a := fun h => by
                rw [beq_eq_false_iff_ne] at hne; exact hne ((lo32_eq_iff hbx hres2.1 ha32 h2_32).mpr h.symm)
              xcut (.quick sl σ2 x2 φ2 r' y.a.b)
              · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn,
                      hφt, hla, hlb⟩, hlen, hres2.1, hbp, hres2.2, hlb.ext (hext1.trans hext2),
                  step_ft_proj huA huB hx1 hp hw hne', hrep2, hgeo1.trans hgeo2, hext1.trans hext2,
                      Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk, hacc1.of_geom hgeo2⟩
              · simp only [CutMem, FrameS]; rw [← hsp]; xsep hm
    ·
      exfalso; rename_i h5; rw [e5] at h5; exact absurd h5 (by decide)
  ·
    obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlhB
    have hwf := hrep.1.wf
    have ha32 := hla.lt32 hwf
    have hb32 := hlb.lt32 hwf
    have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 112) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    obtain ⟨nx, hnx, hsox⟩ := hc.sox
    xrun hk
    ·
      scallK hsox with
        (⟨y.S, y.B, y.fe, y.x, y.σ, φc, y.e, y.lo, y.lim, ⟨y.a.b, y.a.a⟩⟩ : KArgs V ConLecheX86.Prove.F7.HH) (frame := F1)
      case hmem => simp only [KAt, KCells, StoreCells2]; rw [← h15s]; xent
      case h14 => rw [h14]; exact hS
      case h15 => rw [h15]; exact hB15
      case hregs =>
        simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hbp, hbx, hlb, hla⟩
      case hrep => exact hrep
      case hn => exact Nat.le_trans hφ hφt
      case htop => exact Nat.le_trans hφ hφt
      case hlo => exact hlo
      case hneed => show y.lo.toNat + nx + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact hacc
      case hxacc => trivial
      case harea => exact harea'
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (any_absorb hm')))
      case hret =>
        intro s1 o σ1 x1 φ1 hx1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
        have hacc1 := hacc.of_geom hgeo1
        have hvb1 := hext1.viewE? hvb
        have hsp1 := span_of_viewE hrep1.1 hvb1
        have happ1 := ConLecheX86.F2.Prove.F7.Arm.appFnS_extH hext1 _ happB
        have hlX1 := hlb.ext hext1
        obtain ⟨⟨-, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc1
        have hwB' : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by rw [h15s]; exact hwB
        have hi0 : (sl.getD 1 0#64).toNat = hB := by
          rw [e1]; simp only [BitVec.toNat_ofNat]; lia
        have hiL : (sl.getD 1 0#64).toNat < x1.img.us.length := by rw [hi0]; lia
        have ht1 := tag8 hrep1.1.arena hvb1
        simp only [KAt, KCells, StoreCells2]
        rw [← h15s]
        xnorm
        refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x1.img.us) (by xent) hwB' (fun hU => ?_)
        obtain ⟨rd0, ra0⟩ := hU.tag (sl.getD 1 0#64) hiL
        xrun hk
        ·
          obtain ⟨r', ho, hr1, hrl⟩ := resOHs_ne32 hres1 (by assumption)
          subst ho
          xcut (.quick sl σ1 x1 φ1 y.a.a r')
          · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn,
                  hφt, hla, hlb⟩, hlen, hbx, hr1, hla.ext hext1, hrl,
              step_tf_lit huA huB hx1, hrep1, hgeo1, hext1, Nat.le_trans hφ1 hφ, hext1_pk, hacc1⟩
          · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
        ·
          have ho : o = none := resOHs_zero32 hrep1.1 hres1 (by assumption)
          subst ho
          rename_i hne
          rw [hi0, ht1] at hne
          have hnp : headIsProjH y.a.b σ1 = .ok (false, σ1) := by
            rw [headIsProj_tag happ1 hvb1]
            have : tagOf (.e vb) ≠ 11 := fun h => by rw [h] at hne; exact absurd hne (by decide)
            rw [beq_eq_false_iff_ne.mpr this]
          xcut (.unfA sl σ1 x1 φ1)
          · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn,
                  hφt, hla, hlb⟩, hlen, hbx, hbp,
              step_tf_np huA huB hx1 hnp, ⟨hrep1, hgeo1, hext1, Nat.le_trans hφ1 hφ, hext1_pk, hacc1⟩,
              ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_ext hext1 (hfv hrep.2.2.1 hrep1.2.2.1) huA⟩
          · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
        ·
          have ho : o = none := resOHs_zero32 hrep1.1 hres1 (by assumption)
          subst ho
          have htag : BitVec.setWidth 8 (x1.img.us.getD (sl.getD 1 0#64).toNat 0#32) = 11#8 := by assumption
          rw [hi0, ht1, tag8_eq_iff _ _ (by decide : 11 < 32)] at htag
          have hp : headIsProjH y.a.b σ1 = .ok (true, σ1) := by
            rw [headIsProj_tag happ1 hvb1, htag]; rfl
          scallK hc.knot with
            (⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim, ⟨y.a.b, false, y.a.d⟩⟩ : KArgs V HFD) (frame := F2)
          case hmem => simp only [KAt, KCells, StoreCells2]; rw [← h15s]; xent
          case h14 => rw [h14]; exact hS
          case h15 => rw [h15]; exact hB15
          case hregs =>
            simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            exact ⟨hbp, rfl, h12, hlX1⟩
          case hrep => exact hrep1
          case hn => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφn)
          case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
          case hlo => exact hlo
          case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
          case hacc => exact hacc1
          case hxacc => trivial
          case harea => exact harea'
          case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
          case hdf => first | rfl | exact hdf
          case hend =>
            intro ra' a' s' hg' hm'
            exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (any_absorb hm')))
          case hret =>
            intro s2 r' σ2 x2 φ2 hw hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
            simp only [KAt]
            have h2_32 := hres2.2.lt32 hrep2.1.wf
            xrun hk
            ·
              rename_i heq
              have hr' : r' = y.a.b := ((lo32_eq_iff hbp hres2.1 hb32 h2_32).mp heq).symm
              subst hr'
              xcut (.unfA sl σ2 x2 φ2)
              · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn,
                      hφt, hla, hlb⟩, hlen, hbx, hbp,
                  step_tf_same huA huB hx1 hp hw, ⟨hrep2, hgeo1.trans hgeo2, hext1.trans hext2,
                      Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk, hacc1.of_geom hgeo2⟩,
                  ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_ext (hext1.trans hext2) (hfv hrep.2.2.1 hrep2.2.2.1) huA⟩
              · simp only [CutMem, FrameS]; rw [← hsp]; xsep hm
            ·
              rename_i hne
              have hne' : r' ≠ y.a.b := fun h => by
                rw [beq_eq_false_iff_ne] at hne; exact hne ((lo32_eq_iff hbp hres2.1 hb32 h2_32).mpr h.symm)
              xcut (.quick sl σ2 x2 φ2 y.a.a r')
              · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn,
                      hφt, hla, hlb⟩, hlen, hbx, hres2.1, hla.ext (hext1.trans hext2), hres2.2,
                  step_tf_proj huA huB hx1 hp hw hne', hrep2, hgeo1.trans hgeo2, hext1.trans hext2,
                      Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk, hacc1.of_geom hgeo2⟩
              · simp only [CutMem, FrameS]; rw [← hsp]; xsep hm
    ·
      exfalso; rename_i h2 _; rw [e2] at h2; exact absurd h2 (by decide)
  · exact absurd ⟨rfl, rfl⟩ hnt

/-- The block `lazy_delta_step__a_unf` stands in the routine's code. -/
theorem code_aUnf {k : Nat} (hk : XInfixAt code k) : ∃ j, XInfixAt b8 j := by
  unfold code at hk
  iterate 15 replace hk := X86WP.infix_append_left hk
  exact ⟨_, X86WP.infix_append_right hk⟩

theorem code_both {k : Nat} (hk : XInfixAt code k) :
    XInfixAt b10 (k + b0.length + b1.length + b2.length + b3.length + b4.length + b5.length + b6.length + b7.length +
      b8.length + b9.length) := by
  unfold code at hk
  iterate 13 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by simp only [List.length_append, Nat.add_assoc])

set_option maxHeartbeats 8000000 in
/-- The dispatch with both sides unfoldable: the two hint bytes, for two regular hints the heights in the two records. -/
theorem r_disp_tt (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW nu n) (hfv : ViewFindStable (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sl : List (BitVec 64))
    (hintA : ReducibilityHint) (hA : Nat) (hintB : ReducibilityHint) (hB φc : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n y R ra t).Region ((stepUC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 y R ra t) (.disp sl true hintA hA true hintB hB φc) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hHA, hSA, hHB, hSB, hφ, hrep, hacc⟩ := hpre
  have hsl : cStackSlack = 331776 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  obtain ⟨e0, e2, e3, e4⟩ := hSA
  obtain ⟨e1, e5, e6, e7⟩ := hSB
  rw [show 2 + 3 * 0 = 2 from rfl] at e2
  rw [show 2 + 3 * 1 = 5 from rfl] at e5
  rw [show 3 + 3 * 0 = 3 from rfl] at e3
  rw [show 4 + 3 * 0 = 4 from rfl] at e4
  rw [show 3 + 3 * 1 = 6 from rfl] at e6
  rw [show 4 + 3 * 1 = 7 from rfl] at e7
  simp only [CutMem, FrameS, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  obtain ⟨happA, hlhA, huA, hhA, hhtA⟩ := hHA
  obtain ⟨happB, hlhB, huB, hhB, hhtB⟩ := hHB
  have e3 := e3 rfl
  have e6 := e6 rfl
  have hwf := hrep.1.wf
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hlhA
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlhB
  obtain ⟨n₁, us₁, rfl⟩ := head_const_of_unf happA hva huA
  obtain ⟨n₂, us₂, rfl⟩ := head_const_of_unf happB hvb huB
  obtain ⟨wa, hwa⟩ := Option.isSome_iff_exists.mp hla
  obtain ⟨wb, hwb⟩ := Option.isSome_iff_exists.mp hlb
  have hspa := span_of_viewE hrep.1 hva
  have hspb := span_of_viewE hrep.1 hvb
  have hspa' := span_of_viewE hrep.1 hwa
  have hspb' := span_of_viewE hrep.1 hwb
  have hn₁ := const_name_lt hwf hva
  have hn₂ := const_name_lt hwf hvb
  obtain ⟨hfa, hc1, hea⟩ := const_name_unit hrep.1 hva
  obtain ⟨hfb, hc2, heb⟩ := const_name_unit hrep.1 hvb
  obtain ⟨⟨hwS, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hwB' : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact hwB
  have hwS' : WrOK s.regs.r14.toBitVec 4096 := by rw [h14, hS]; exact hwS
  have hia0 : (sl.getD 0 0#64).toNat = hA := by
    rw [e0]; simp only [BitVec.toNat_ofNat]; lia
  have hib0 : (sl.getD 1 0#64).toNat = hB := by
    rw [e1]; simp only [BitVec.toNat_ofNat]; lia
  have htWa := tag8 hrep.1.arena hwa
  have htWb := tag8 hrep.1.arena hwb
  have ha32 := hla.lt32 hwf
  have hb32 := hlb.lt32 hwf
  have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hcA := hcode_le hintA
  have hcB := hcode_le hintB
  have hrkA := hcode_rank hintA
  have hrkB := hcode_rank hintB
  have hb8A := kb8 e3 hcA
  have hb8B := kb8 e6 hcB
  have hiAL : s.regs.rbx.toBitVec.toNat < y.x.img.us.length := by rw [hbx]; lia
  have hiBL : s.regs.rbp.toBitVec.toNat < y.x.img.us.length := by rw [hbp]; lia
  have hiN0 : (sl.getD 0 0#64).toNat + 2 < y.x.img.us.length := by rw [hia0]; lia
  have hiN1 : (sl.getD 1 0#64).toNat + 2 < y.x.img.us.length := by rw [hib0]; lia
  have hs := sch_run hwf hwa hwb happA happB hva hvb
  have hWE : RdOK y.x.env.eb (8 * y.x.env.ews.length) := RdOK.of_wr hacc.2.2.1.1
  have hWR : RdOK y.x.env.rb (8 * y.x.env.rws.length) := RdOK.of_wr hacc.2.2.1.2.2.2
  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
  simp only [Env.EnvCells]
  have h14s : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  rw [← h14s]
  xstep 3
  rotate_left
  · exfalso; have h := ‹sl.getD 2 0#64 = 0#64›; rw [e2] at h; exact absurd h (by decide)
  obtain ⟨jA, hbA⟩ := code_aUnf hk
  refine X86WP.Loop.exit_goto_at hbA (X86WP.Loop.label_head hbA rfl) rfl ?_
  xstep 3
  rotate_left
  · exfalso; have h := ‹sl.getD 5 0#64 = 0#64›; rw [e5] at h; exact absurd h (by decide)
  have hbB := code_both hk
  refine X86WP.Loop.exit_goto_at hbB (X86WP.Loop.label_head hbB rfl) rfl ?_
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_rd (w := .W8) (ea := s.regs.rsp.toBitVec + 25#64) (v := BitVec.setWidth 8 (sl.getD 3 0#64 >>> 8))
    (X86WP.Heap.MemRd.of_words64_in_at (off := 25) (a := s.regs.rsp.toBitVec) (ws := sl) (w := .W8) (by xent)
      (by rw [X86WP.bv_add_sub_cancel_left]; rfl) (by decide) (by rw [hlen]; decide)) (fun rd25 => ?_)
  have ra25 : RdOK (s.regs.rsp.toBitVec + 25#64) 1 := ConLecheX86.F2.Store.Given.wd_acc (c := 25) hsr (by rw [X86WP.bv_add_sub_cancel_left]; rfl) (by decide)
  refine ConLecheX86.F2.Store.Given.wpS_rd (w := .W8) (ea := s.regs.rsp.toBitVec + 49#64) (v := BitVec.setWidth 8 (sl.getD 6 0#64 >>> 8))
    (X86WP.Heap.MemRd.of_words64_in_at (off := 49) (a := s.regs.rsp.toBitVec) (ws := sl) (w := .W8) (by xent)
      (by rw [X86WP.bv_add_sub_cancel_left]; rfl) (by decide) (by rw [hlen]; decide)) (fun rd49 => ?_)
  have ra49 : RdOK (s.regs.rsp.toBitVec + 49#64) 1 := ConLecheX86.F2.Store.Given.wd_acc (c := 49) hsr (by rw [X86WP.bv_add_sub_cancel_left]; rfl) (by decide)
  have hid := fun (_ : Unit) => (⟨hnu, hc, @hfv, hmem, hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea,
    hlo, hφn, hφt, hla, hlb, hbx, hbp, hφ, hrep, hacc, hsl, ht104, hsn, h15s, e4, e7, huA, hhA, hhtA, huB, hhB,
    hhtB, e3, e6, hspa, hspb, hspa', hspb', hn₁, hn₂, hfa, hc1, hfb, hc2, hwB', hia0, hib0, htWa, htWb, ha32, hb32,
    harea', hcA, hcB, hrkA, hrkB, hb8A, hb8B, hiAL, hiBL, hiN0, hiN1, hs, hWE, hWR, h14s⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  clear hnu hc hfv hmem hsp hdf hkept h14 h15 h12 hS hB15 hal hlo1 harea hlo hφn hφt hla hlb hbx hbp hφ hrep hacc
    hsl ht104 hsn h15s e0 e2 e4 e1 e5 e7 happA hlhA huA hhA hhtA happB hlhB huB hhB hhtB e3 e6 hwf hva hvb hwa hwb
    hspa hspb hspa' hspb' hn₁ hn₂ hfa hc1 hea hfb hc2 heb hwS hwB hwB' hia0 hib0 htWa htWb ha32 hb32 harea' hcA hcB
    hrkA hrkB hb8A hb8B hiAL hiBL hiN0 hiN1 hs hWE hWR h14s hbA hbB
  xstep 9
  all_goals (refine match hid () with
    | ⟨hnu, hc, hfv, hmem, hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb, hbx,
      hbp, hφ, hrep, hacc, hsl, ht104, hsn, h15s, e4, e7, huA, hhA, hhtA, huB, hhB, hhtB, e3, e6, hspa, hspb, hspa',
      hspb', hn₁, hn₂, hfa, hc1, hfb, hc2, hwB', hia0, hib0, htWa, htWb, ha32, hb32, harea', hcA, hcB, hrkA, hrkB,
      hb8A, hb8B, hiAL, hiBL, hiN0, hiN1, hs, hWE, hWR, h14s⟩ => ?_; clear hid)
  rotate_left
  ·
    rename_i h0 h1
    have hcc : hcode hintB = hcode hintA := (kh_iff hcB hcA).mp (e6.symm.trans (h0.trans e3))
    have nB2 : hcode hintB ≠ 2 := fun h => by rw [hb8B, h] at h1; exact absurd h1 (by decide)
    have hlt : ReducibilityHint.lt hintB hintA = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; lia)
    have hgt : ReducibilityHint.lt hintA hintB = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; lia)
    have hsr : ReducibilityHint.sameRegular hintA hintB = false :=
      Bool.eq_false_iff.mpr (fun h => by have := (sameRegular_char _ _).mp h; lia)
    xcut (.same sl y.σ y.x φc) <;> try (show (_ : Nat) < _; lia)
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, step_tt_nosp huA huB hhA hhB hlt hgt hs (by rw [hsr]; rfl), ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ, fun _ _ _ => rfl, hacc⟩, huA, huB⟩
    · simp only [CutMem, FrameS, KCells, StoreCells2]
      rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
      simp only [Env.EnvCells]
      rw [← h14s]
      xsep hm
  ·
    rename_i h0 h1
    have hcc : hcode hintB = hcode hintA := (kh_iff hcB hcA).mp (e6.symm.trans (h0.trans e3))
    have hB2 : hcode hintB = 2 := (ofNat8_iff hcB (by decide)).mp (hb8B.symm.trans h1)
    have hA2 : hcode hintA = 2 := hcc.symm.trans hB2
    have hrA : hrank hintA = 1 := by lia
    have hrB : hrank hintB = 1 := by lia
    have hpB := PlaceAt.get (e7 rfl hB2)
    have hpA := PlaceAt.get (e4 rfl hA2)
    refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp (ht_read hpB (by xent)) (ht_acc hpB hWE hWR))) WrM.reg64 ?_
    xstep 1
    refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp (ht_read hpA (by xent)) (ht_acc hpA hWE hWR))) WrM.reg64 ?_
    have hid := fun (_ : Unit) => (⟨hnu, hc, @hfv, hmem, hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea,
      hlo, hφn, hφt, hla, hlb, hbx, hbp, hφ, hrep, hacc, hsl, ht104, hsn, h15s, huA, hhA, hhtA, huB, hhB, hhtB, e3,
      e6, hspa, hspb, hspa', hspb', hn₁, hn₂, hfa, hc1, hfb, hc2, hia0, hib0, htWa, htWb, ha32, hb32, harea', hcA,
      hcB, hrkA, hrkB, hb8A, hb8B, hs, h14s, h0, h1, hB2, hA2, hrA, hrB⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _ ∧ _ ∧ _ ∧ _)
    clear hnu hc hfv hmem hsp hdf hkept h14 h15 h12 hS hB15 hal hlo1 harea hlo hφn hφt hla hlb hbx hbp hφ hrep hacc
      hsl ht104 hsn h15s e4 e7 huA hhA hhtA huB hhB hhtB e3 e6 hspa hspb hspa' hspb' hn₁ hn₂ hfa hc1 hfb hc2 hia0
      hib0 htWa htWb ha32 hb32 harea' hcA hcB hrkA hrkB hb8A hb8B hs hWE hWR h14s h0 h1 hcc hB2 hA2 hrA hrB hpB hpA
    xnorm
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := y.x.img.us) (by xent) hwB' (fun hU => ?_)
    obtain ⟨rd4, ra4⟩ := hU.unit (sl.getD 1 0#64) 8 2 rfl hiN1
    obtain ⟨rd3, ra3⟩ := hU.unit (sl.getD 0 0#64) 8 2 rfl hiN0
    obtain ⟨rd2, ra2⟩ := hU.tag s.regs.rbp.toBitVec hiBL
    obtain ⟨rd1, ra1⟩ := hU.tag s.regs.rbx.toBitVec hiAL
    xstep 15
    all_goals (refine match hid () with
      | ⟨hnu, hc, hfv, hmem, hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb,
        hbx, hbp, hφ, hrep, hacc, hsl, ht104, hsn, h15s, huA, hhA, hhtA, huB, hhB, hhtB, e3, e6, hspa, hspb, hspa',
        hspb', hn₁, hn₂, hfa, hc1, hfb, hc2, hia0, hib0, htWa, htWb, ha32, hb32, harea', hcA, hcB, hrkA, hrkB, hb8A,
        hb8B, hs, h14s, h0, h1, hB2, hA2, hrA, hrB⟩ => ?_; clear hid)
    ·
      rename_i h4
      simp only [ult_ofNat hhtB hhtA, decide_eq_true_eq] at h4
      have hlt : ReducibilityHint.lt hintB hintA = true := (lt_char _ _).mpr (Or.inr ⟨hrB, hrA, h4⟩)
      xcut (.unfA sl y.σ y.x φc) <;> try (show (_ : Nat) < _; lia)
      · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, step_tt_lt huA huB hhA hhB hlt, ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ, fun _ _ _ => rfl, hacc⟩, huA⟩
      · simp only [CutMem, FrameS, KCells, StoreCells2]
        rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h14s]
        xsep hm
    ·
      rename_i h4 h5
      simp only [ult_ofNat hhtB hhtA, ult_ofNat hhtA hhtB, decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at h4 h5
      have hlt : ReducibilityHint.lt hintB hintA = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; lia)
      have hgt : ReducibilityHint.lt hintA hintB = true := (lt_char _ _).mpr (Or.inr ⟨hrA, hrB, h5⟩)
      xcut (.unfB sl y.σ y.x φc) <;> try (show (_ : Nat) < _; lia)
      · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, step_tt_gt huA huB hhA hhB hlt hgt, ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ, fun _ _ _ => rfl, hacc⟩, huB⟩
      · simp only [CutMem, FrameS, KCells, StoreCells2]
        rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h14s]
        xsep hm
    ·
      rename_i h4 h5 h6
      simp only [ult_ofNat hhtB hhtA, ult_ofNat hhtA hhtB, decide_eq_false_iff_not, Nat.not_lt] at h4 h5
      rw [hbx, htWa] at h6
      have ht : tagOf (.e wa) ≠ 5 := fun h => by rw [h] at h6; exact absurd h6 (by decide)
      have hlt : ReducibilityHint.lt hintB hintA = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; lia)
      have hgt : ReducibilityHint.lt hintA hintB = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; lia)
      xcut (.same sl y.σ y.x φc) <;> try (show (_ : Nat) < _; lia)
      · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, step_tt_nosp huA huB hhA hhB hlt hgt hs (by simp only [beq_eq_false_iff_ne.mpr ht, Bool.false_and, Bool.and_false]), ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ, fun _ _ _ => rfl, hacc⟩, huA, huB⟩
      · simp only [CutMem, FrameS, KCells, StoreCells2]
        rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h14s]
        xsep hm
    ·
      rename_i h4 h5 h6 h7
      simp only [ult_ofNat hhtB hhtA, ult_ofNat hhtA hhtB, decide_eq_false_iff_not, Nat.not_lt] at h4 h5
      rw [hbp, htWb] at h7
      have ht : tagOf (.e wb) ≠ 5 := fun h => by rw [h] at h7; exact absurd h7 (by decide)
      have hlt : ReducibilityHint.lt hintB hintA = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; lia)
      have hgt : ReducibilityHint.lt hintA hintB = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; lia)
      xcut (.same sl y.σ y.x φc) <;> try (show (_ : Nat) < _; lia)
      · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, step_tt_nosp huA huB hhA hhB hlt hgt hs (by simp only [beq_eq_false_iff_ne.mpr ht, Bool.false_and, Bool.and_false]), ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ, fun _ _ _ => rfl, hacc⟩, huA, huB⟩
      · simp only [CutMem, FrameS, KCells, StoreCells2]
        rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h14s]
        xsep hm
    ·
      rename_i h4 h5 h6 h7 h8
      simp only [ult_ofNat hhtB hhtA, ult_ofNat hhtA hhtB, decide_eq_false_iff_not, Nat.not_lt] at h4 h5
      rw [hia0, hib0, hfa, hfb] at h8
      have hn : n₁ ≠ n₂ := fun h => by rw [h] at h8; exact absurd h8 (by simp)
      have hlt : ReducibilityHint.lt hintB hintA = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; lia)
      have hgt : ReducibilityHint.lt hintA hintB = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; lia)
      xcut (.same sl y.σ y.x φc) <;> try (show (_ : Nat) < _; lia)
      · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, step_tt_nosp huA huB hhA hhB hlt hgt hs (by simp only [beq_eq_false_iff_ne.mpr hn, Bool.and_false]), ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ, fun _ _ _ => rfl, hacc⟩, huA, huB⟩
      · simp only [CutMem, FrameS, KCells, StoreCells2]
        rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h14s]
        xsep hm
    ·
      rename_i h4 h5 h6 h7 h8
      simp only [ult_ofNat hhtB hhtA, ult_ofNat hhtA hhtB, decide_eq_false_iff_not, Nat.not_lt] at h4 h5
      rw [hbx, htWa, tag8_eq_iff _ _ (by decide : 5 < 32)] at h6
      rw [hbp, htWb, tag8_eq_iff _ _ (by decide : 5 < 32)] at h7
      rw [hia0, hib0, hfa, hfb, ConLecheX86.F2.Prove.F7.Step.ofNat32_inj hc1 hc2] at h8
      have hlt : ReducibilityHint.lt hintB hintA = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; lia)
      have hgt : ReducibilityHint.lt hintA hintB = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; lia)
      have hsr : ReducibilityHint.sameRegular hintA hintB = true :=
        (sameRegular_char _ _).mpr ⟨hrA, hrB, by lia⟩
      have hs' : sameConstHeadsH y.a.a y.a.b y.σ = .ok (true, y.σ) := by
        rw [hs, h6, h7, h8]; simp only [beq_self_eq_true, Bool.and_self]
      scallK hc.spine with (⟨y.S, y.B, y.fe, y.x, y.σ, φc, y.e, y.lo, y.lim, y.a⟩ : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (frame := F2)
      case hmem =>
        simp only [KAt, KCells, StoreCells2]
        rw [← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h14s]; xent
      case h14 => rw [h14]; exact hS
      case h15 => rw [h15]; exact hB15
      case hregs =>
        simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hbx, hbp, h12, hla, hlb⟩
      case hrep => exact hrep
      case hn => exact Nat.le_trans hφ hφn
      case htop => exact Nat.le_trans hφ hφt
      case hlo => exact hlo
      case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact hacc
      case hxacc => trivial
      case harea => exact harea'
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
      case hdf => exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (any_absorb hm')))
      case hret =>
        intro s2 r σ2 x2 φ2 hsp2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        simp only [KAt]
        have hM := step_tt_sp (eager := y.e) (uw := UW y.e (K y.fe n y.e) y.fe) huA huB hhA hhB hlt hgt hs' hsr hsp2
        have hr : s2.regs.rax.toBitVec.toNat = r.toNat := hres2
        have hr32 : BitVec.setWidth 32 s2.regs.rax.toBitVec = BitVec.ofNat 32 r.toNat :=
          lo32_of_toNat hr (by cases r <;> decide)
        xrun hk
        all_goals first
        |
          rename_i h0
          rw [hr32] at h0
          cases r
          · xcut (.same sl σ2 x2 φ2) <;> try (show (_ : Nat) < _; lia)
            · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, hM, ⟨hrep2, hgeo2, hext2, Nat.le_trans hφ2 hφ, hext2_pk, hacc.of_geom hgeo2⟩, ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_ext hext2 (hfv hrep.2.2.1 hrep2.2.2.1) huA, ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_ext hext2 (hfv hrep.2.2.1 hrep2.2.2.1) huB⟩
            · simp only [CutMem, FrameS]; rw [← hsp]; xsep hm
          · exact absurd h0 (by decide)
        |
          rename_i h0
          rw [hr32] at h0
          cases r
          · exact absurd h0 (by decide)
          · xcut (.out sl σ2 x2 φ2 .eq) <;> try (show (_ : Nat) < _; lia)
            · exact ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hM, rfl, hrep2, hgeo2, hext2, Nat.le_trans hφ2 hφ, hext2_pk, hacc.of_geom hgeo2⟩
            · simp only [CutMem, FrameS]; rw [← hsp]; xsep hm
  have hid := fun (_ : Unit) => (⟨hnu, hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt,
    hla, hlb, hbx, hbp, hφ, hrep, hacc, hsl, ht104, hsn, h15s, huA, hhA, hhtA, huB, hhB, hhtB, e3, e6, hspa, hspb,
    hspa', hspb', hn₁, hn₂, hc1, hc2, hwB', ha32, hb32, hcA, hcB, hrkA, hrkB, hb8A, hb8B, hiAL, hiBL, hiN0, hiN1,
    h14s⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    _ ∧ _)
  clear hnu hc hfv hmem hsp hdf hkept h14 h15 h12 hS hB15 hal hlo1 harea hlo hφn hφt hla hlb hbx hbp hφ hrep hacc
    hsl ht104 hsn h15s e4 e7 huA hhA hhtA huB hhB hhtB e3 e6 hspa hspb hspa' hspb' hn₁ hn₂ hfa hc1 hfb hc2 hwB' hia0
    hib0 htWa htWb ha32 hb32 harea' hcA hcB hrkA hrkB hb8A hb8B hiAL hiBL hiN0 hiN1 hs hWE hWR h14s
  all_goals xrun hk
  all_goals (refine match hid () with
    | ⟨hnu, hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb, hbx, hbp, hφ, hrep,
      hacc, hsl, ht104, hsn, h15s, huA, hhA, hhtA, huB, hhB, hhtB, e3, e6, hspa, hspb, hspa', hspb', hn₁, hn₂, hc1,
      hc2, hwB', ha32, hb32, hcA, hcB, hrkA, hrkB, hb8A, hb8B, hiAL, hiBL, hiN0, hiN1, h14s⟩ => ?_; clear hid)
  ·
    rename_i h0 h1
    have hne : hcode hintB ≠ hcode hintA := fun h => by rw [e6, e3, h] at h0; simp at h0
    have hB1 : hcode hintB = 1 := (ofNat8_iff hcB (by decide)).mp (hb8B.symm.trans h1)
    have hlt : ReducibilityHint.lt hintB hintA = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; lia)
    have hgt : ReducibilityHint.lt hintA hintB = true := (lt_char _ _).mpr (Or.inl (by lia))
    xcut (.unfB sl y.σ y.x φc) <;> try (show (_ : Nat) < _; lia)
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, step_tt_gt huA huB hhA hhB hlt hgt, ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ, fun _ _ _ => rfl, hacc⟩, huB⟩
    · simp only [CutMem, FrameS, KCells, StoreCells2]
      rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
      simp only [Env.EnvCells]
      rw [← h14s]
      xsep hm
  ·
    rename_i h0 h1 h2
    have hne : hcode hintB ≠ hcode hintA := fun h => by rw [e6, e3, h] at h0; simp at h0
    have nB1 : hcode hintB ≠ 1 := fun h => by rw [hb8B, h] at h1; exact absurd h1 (by decide)
    have hA1 : hcode hintA = 1 := (ofNat8_iff hcA (by decide)).mp (hb8A.symm.trans h2)
    have hlt : ReducibilityHint.lt hintB hintA = true := (lt_char _ _).mpr (Or.inl (by lia))
    xcut (.unfA sl y.σ y.x φc) <;> try (show (_ : Nat) < _; lia)
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, step_tt_lt huA huB hhA hhB hlt, ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ, fun _ _ _ => rfl, hacc⟩, huA⟩
    · simp only [CutMem, FrameS, KCells, StoreCells2]
      rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
      simp only [Env.EnvCells]
      rw [← h14s]
      xsep hm
  ·
    rename_i h0 h1 h2 h3
    have hne : hcode hintB ≠ hcode hintA := fun h => by rw [e6, e3, h] at h0; simp at h0
    have nB1 : hcode hintB ≠ 1 := fun h => by rw [hb8B, h] at h1; exact absurd h1 (by decide)
    have nA1 : hcode hintA ≠ 1 := fun h => by rw [hb8A, h] at h2; exact absurd h2 (by decide)
    have hB2 : hcode hintB = 2 := (ofNat8_iff hcB (by decide)).mp (hb8B.symm.trans h3)
    have hlt : ReducibilityHint.lt hintB hintA = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; lia)
    have hgt : ReducibilityHint.lt hintA hintB = true := (lt_char _ _).mpr (Or.inl (by lia))
    xcut (.unfB sl y.σ y.x φc) <;> try (show (_ : Nat) < _; lia)
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, step_tt_gt huA huB hhA hhB hlt hgt, ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ, fun _ _ _ => rfl, hacc⟩, huB⟩
    · simp only [CutMem, FrameS, KCells, StoreCells2]
      rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
      simp only [Env.EnvCells]
      rw [← h14s]
      xsep hm
  ·
    rename_i h0 h1 h2 h3 h4
    have hne : hcode hintB ≠ hcode hintA := fun h => by rw [e6, e3, h] at h0; simp at h0
    have nB1 : hcode hintB ≠ 1 := fun h => by rw [hb8B, h] at h1; exact absurd h1 (by decide)
    have nA1 : hcode hintA ≠ 1 := fun h => by rw [hb8A, h] at h2; exact absurd h2 (by decide)
    have nB2 : hcode hintB ≠ 2 := fun h => by rw [hb8B, h] at h3; exact absurd h3 (by decide)
    have hA2 : hcode hintA = 2 := (ofNat8_iff hcA (by decide)).mp (hb8A.symm.trans h4)
    have hlt : ReducibilityHint.lt hintB hintA = true := (lt_char _ _).mpr (Or.inl (by lia))
    xcut (.unfA sl y.σ y.x φc) <;> try (show (_ : Nat) < _; lia)
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, step_tt_lt huA huB hhA hhB hlt, ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ, fun _ _ _ => rfl, hacc⟩, huA⟩
    · simp only [CutMem, FrameS, KCells, StoreCells2]
      rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
      simp only [Env.EnvCells]
      rw [← h14s]
      xsep hm
  ·
    rename_i h0 h1 h2 h3 h4
    have hne : hcode hintB ≠ hcode hintA := fun h => by rw [e6, e3, h] at h0; simp at h0
    have nB1 : hcode hintB ≠ 1 := fun h => by rw [hb8B, h] at h1; exact absurd h1 (by decide)
    have nA1 : hcode hintA ≠ 1 := fun h => by rw [hb8A, h] at h2; exact absurd h2 (by decide)
    have nB2 : hcode hintB ≠ 2 := fun h => by rw [hb8B, h] at h3; exact absurd h3 (by decide)
    have nA2 : hcode hintA ≠ 2 := fun h => by rw [hb8A, h] at h4; exact absurd h4 (by decide)
    exfalso; lia

theorem r_disp (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW nu n) (hfv : ViewFindStable (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA : Nat) (ub : Bool) (hintB : ReducibilityHint) (hB φc : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n y R ra t).Region ((stepUC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 y R ra t) (.disp sl ua hintA hA ub hintB hB φc) := by
  by_cases h : ua = true ∧ ub = true
  · obtain ⟨rfl, rfl⟩ := h
    exact r_disp_tt K UW W hk hnu hc hfv y R ra t sl hintA hA hintB hB φc
  · exact r_disp_one _ K UW hk hnu hc hfv y R ra t sl ua hintA hA ub hintB hB φc h

end Regions

end

end ConLecheX86.F2.Prove.F7.Step
