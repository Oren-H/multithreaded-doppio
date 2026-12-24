import ConLecheX86.F2.Prove.F7.Infer.LetIO
import ConLecheX86.F2.Prove.F7.Infer.BindLoop
import ConLecheX86.F2.Prove.F7.Infer.ClosedVals

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLeche.Cached (peelFuel)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.LetNest
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer ConLecheX86.F2.Prove.F7.Infer.Body
open ConLecheX86.F2.Prove.F7.Infer.Body.Bind (StOK BRest bKCells_eq bend_any ofNat_of_toNat setWidth_ofNat32 words32_single
  blive_facts peelFuel_val)
open ConLecheX86.F2.Prove.F7.Infer.Body.Bind.Loop (range_cells range_model dec_of_live dec_of_live32 slack_val)

theorem nOf_val (nm : Nat) : nOf nm = (4 * nm + 47) / 16 * 16 := rfl

section
variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The buffer's places: `rbp` and the cells below it, the array, the stack under it. -/
theorem buf_geo {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {t : MachineData} {ty v b : Handle} {nm : Nat} {s : MachineData}
    (hr : NBufRegs W y t nm s) (hb : NBase W n y t ty v b s) (hnF : nm ≤ peelFuel + 1) :
    s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 32 ∧ y.lo.toNat + cStackSlack ≤ s.regs.rsp.toBitVec.toNat ∧
      WrOK (s.regs.rbp.toBitVec - 32#64) 32 ∧ WrOK s.regs.rbp.toBitVec (4 * nm) ∧ StackArea y.lo (s.regs.rsp.toBitVec - 8#64) ∧
      s.regs.rsp.toBitVec.toNat % 16 = 0 ∧ s.regs.rsp.toBitVec + 8#64 = s.regs.rbp.toBitVec - 24#64 ∧
      s.regs.rsp.toBitVec + 16#64 = s.regs.rbp.toBitVec - 16#64 ∧ s.regs.rsp.toBitVec + 24#64 = s.regs.rbp.toBitVec - 8#64 := by
  obtain ⟨hsz, hbp, hlimr⟩ := hr
  obtain ⟨-, -, -, -, -, hent, -⟩ := hb
  obtain ⟨-, -, hal, hlimt, harea, hslack, -, -, -, -⟩ := hent
  have hnB : nm ≤ 16777217 := by rw [peelFuel_val] at hnF; omega
  have hrspL := s.regs.rsp.toBitVec.isLt
  have htrL := t.regs.rsp.toBitVec.isLt
  have hcv := nOf_val nm
  have hsv := slack_val
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 32 := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨hbpN, by omega, harea.2.2.within ?_, harea.2.2.within ?_, ⟨?_, ?_, harea.2.2.within ?_⟩, by omega, ?_, ?_, ?_⟩
  · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  · simp only [BitVec.toNat_sub]; omega
  · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hbpN]
    omega

set_option maxHeartbeats 4000000 in
/-- **`infer_body__lets_loop`.** -/
theorem r_loop {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    {nir : Nat} (hnir : nir + 512 ≤ cStackSlack)
    (hir : (instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nir).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    {nrc : Nat} (hnrc : nrc + 512 ≤ cStackSlack)
    (hrc : (instRevRangeCK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nrc).Meets 0 (Kraken.Labels.label! "inst_rev_range_c"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b : Handle)
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm p tp : Nat) (vs : List Handle) (gf : List (BitVec 32)) (w16 w8 : BitVec 64) :
    (cuts L W K n y R ra t ty v b).Region ((bodyC L W K n).Outcome 0 y R ra t) (.loop σc xc φc nm p tp vs gf w16 w8) := by
  xenter hk
  obtain ⟨⟨hsz, hbp, hlimr⟩, ⟨hdf, hkept, h14, h15, h12, hent, hf, hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, hbx, h13, hmod,
    hvl, hgfl, hvs, hpe, hp1, hpn, hnF, hcl⟩ := hpre
  obtain ⟨hbpN, hlo1, hw1, hw2, harea8, hal0, e8, e16, e24⟩ := buf_geo W ⟨hsz, hbp, hlimr⟩ ⟨hdf, hkept, h14, h15, h12, hent, hf, hview, hacc⟩ hnF
  obtain ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent
  have hBs : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hSs : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have hnB : nm ≤ 16777217 := by rw [peelFuel_val] at hnF; omega
  have hwf := hrep.1.wf
  have hwf2 := hrep.1.wf2
  have h32 : ∀ a ∈ vs, a < 2 ^ 32 := fun a ha => (hvs a ha).lt32 hwf
  have hBw : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := hBs ▸ (hacc.of_geom hG).1.2.1
  have hrspL := s.regs.rsp.toBitVec.isLt
  have htrL := t.regs.rsp.toBitVec.isLt
  have hcv := nOf_val nm
  have hsv := slack_val
  have hc32 : 32 + 4 * nm ≤ nOf nm := by omega
  have hlo0 : y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  delta NLMem
  rw [← hBs, e8, e16, e24]
  xrun hk
  case ht =>
    rename_i hge
    have hpn' : p = nm := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, h13, decide_eq_false_iff_not, Nat.not_lt] at hge
      omega
    have hgf0 : gf = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hgf0
    rw [show nm - p = 0 by omega] at hpe
    have hstop := hpe.zero
    xcut (.leaf σc xc φc nm tp vs w16 w8)
    case pre =>
      refine ⟨⟨hsz, hbp, hlimr⟩, ⟨hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64,
        hi32⟩, hf, hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, hbx, by rw [h13, hpn'], ?_, by omega, hvs, hstop.1, by omega, hnF, fun h0 => (hcl h0).1⟩
      rw [hmod, hpn']
      exact lets_leaf hstop (by omega) hnF
    case mem =>
      delta NFMem
      rw [← hBs, e8, e16, e24]
      simp only [X86WP.Heap.pointsToWords32_nil, emp_sepConj] at hm
      xsep hm
    case meas => omega
  rename_i hlt
  have hpl : p < nm := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, h13, decide_eq_true_eq] at hlt
    omega
  obtain ⟨ty', v', b', hvt, hpe'⟩ := LPeelEnd.succ (show LPeelEnd σc.store nm tp (nm - (p + 1) + 1) by
    rwa [show nm - (p + 1) + 1 = nm - p by omega])
  have htpl : LiveE σc.store tp := by show (σc.store.viewE? tp).isSome = true; rw [hvt]; rfl
  obtain ⟨-, htp8, hlen⟩ := LetIO.view_spanW hrep.1 hvt 8 rfl
  obtain ⟨hty'i, hv'i, hb'i, hty', hv'l, hb'l⟩ := ConLecheX86.Prove.F7.Infer.Body.LetIO.let_kids hwf hvt
  have htp32 : tp < 2 ^ 32 := by have : tp < xc.img.us.length := by simp only [handle_eq] at *; omega
                                 omega
  replace hty'i := ConLecheX86.Prove.F7.Infer.Body.LetIO.natLT hty'i
  replace hv'i := ConLecheX86.Prove.F7.Infer.Body.LetIO.natLT hv'i
  replace hb'i := ConLecheX86.Prove.F7.Infer.Body.LetIO.natLT hb'i
  have hfu := LetIO.let_units (LetIO.view_fields hrep.1 hvt) (by omega) (by omega) (by omega)
  have hlenm : (vs.map (BitVec.ofNat 32)).length = p := by rw [List.length_map, hvl]
  have hxc := range_cells ty' s.regs.rbp.toBitVec s.regs.r13.toBitVec (vs.map (BitVec.ofNat 32)) 0
    (by rw [hlenm, h13]) (by rw [hlenm]; omega)
  xrun hk
  · rename_i hz
    obtain ⟨hv0, -, -⟩ := hcl hz
    rw [hxc]
    xcallK hrc with ({ y with x := xc, σ := σc, φ := φc, a := (⟨ty', s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64, vs.map (BitVec.ofNat 32), 0⟩ : RangeA) } :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RangeA) (frame := F1)
    case hmem =>
      simp only [KAt, bKCells_eq]
      rw [← hBs]
      xent
    case h14 => exact hSs
    case h15 => exact hBs
    case hregs =>
      refine ⟨⟨?_, rfl, ?_, rfl, ?_, dec_of_live hwf2 hty', dec_of_live32 hwf2 hvs h32⟩, LClosed.cells hv0 h32, Or.inl rfl⟩
      · show (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = ty'
        exact LetIO.uval hbx rfl hfu.1
      · show s.regs.r13.toBitVec.toNat = _
        rw [hlenm, h13]
      · show 4 * (vs.map (BitVec.ofNat 32)).length ≤ (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64).toNat
        rw [hlenm]
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h13, hbpN]
        omega
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hslack
    case hneed => show y.lo.toNat + nrc + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact hacc.of_geom hG
    case hxacc =>
      show RdOK _ (4 * (vs.map (BitVec.ofNat 32)).length)
      refine RdOK.within_wr hw2 ?_
      rw [hlenm]
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, h13, hbpN]
      omega
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
    case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    dsimp only at hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    obtain ⟨hr1, hl1⟩ := hres1
    replace hr1 : s1.regs.rax.toBitVec.toNat = v1 := hr1
    have hm1' : instListRevHF2 ty' vs.toArray 0 σc = .ok (v1, σ1) := by
      rw [← range_model ty' (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64) h32]; exact hm1
    simp only [KAt, bKCells_eq]
    rw [← hBs]
    xrun hk
    · xcut (.tyPut σ1 x1 φ1 nm p tp vs gf w16 w8 ty' v' b' v1)
      case pre =>
        refine ⟨⟨⟨hsz, hbp, hlimr⟩, ⟨by first | rfl | exact hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩, hf,
          hview, hacc⟩, ⟨hrep1, hG.trans hgeo1, hX.trans hext1, Nat.le_trans hφ1 hφ, ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext1 hX_pk hext1_pk⟩,
          hbx, h13, hext1.viewE? hvt, hvl, hgfl, fun a ha => (hvs a ha).ext hext1, hpe'.ext hext1, hp1, hpl, hnF,
          hcl.ext hwf2 hext1 hvs htpl⟩, hr1, hl1, ?_⟩
        intro tty w u vo tv σ2 σ3 σ4 σ5 σ6 hm2 hm3 hu hm4 hm5 hm6
        rw [hmod, show peelFuel - (p - 1) = peelFuel - p + 1 by omega, lets_step hvt hm1' hm2 hm3 hu hm4 hm5 hm6]
      case mem =>
        delta NLMem
        rw [← hBs, e8, e16, e24]
        rw [← hxc] at hm
        xsep hm
      case meas => omega
  · rename_i hz
    rw [hxc]
    xcallK hir with ({ y with x := xc, σ := σc, φ := φc, a := (⟨ty', s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64, vs.map (BitVec.ofNat 32), 0⟩ : RangeA) } :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RangeA) (frame := F1)
    case hmem =>
      simp only [KAt, bKCells_eq]
      rw [← hBs]
      xent
    case h14 => exact hSs
    case h15 => exact hBs
    case hregs =>
      refine ⟨?_, rfl, ?_, rfl, ?_, dec_of_live hwf2 hty', dec_of_live32 hwf2 hvs h32⟩
      · show (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = ty'
        exact LetIO.uval hbx rfl hfu.1
      · show s.regs.r13.toBitVec.toNat = _
        rw [hlenm, h13]
      · show 4 * (vs.map (BitVec.ofNat 32)).length ≤ (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64).toNat
        rw [hlenm]
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h13, hbpN]
        omega
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hslack
    case hneed => show y.lo.toNat + nir + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact hacc.of_geom hG
    case hxacc =>
      show RdOK _ (4 * (vs.map (BitVec.ofNat 32)).length)
      refine RdOK.within_wr hw2 ?_
      rw [hlenm]
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, h13, hbpN]
      omega
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
    case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    dsimp only at hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    obtain ⟨hr1, hl1⟩ := hres1
    replace hr1 : s1.regs.rax.toBitVec.toNat = v1 := hr1
    have hm1' : instListRevHF2 ty' vs.toArray 0 σc = .ok (v1, σ1) := by
      rw [← range_model ty' (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64) h32]; exact hm1
    simp only [KAt, bKCells_eq]
    rw [← hBs]
    xrun hk
    · xcut (.tyPut σ1 x1 φ1 nm p tp vs gf w16 w8 ty' v' b' v1)
      case pre =>
        refine ⟨⟨⟨hsz, hbp, hlimr⟩, ⟨by first | rfl | exact hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩, hf,
          hview, hacc⟩, ⟨hrep1, hG.trans hgeo1, hX.trans hext1, Nat.le_trans hφ1 hφ, ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext1 hX_pk hext1_pk⟩,
          hbx, h13, hext1.viewE? hvt, hvl, hgfl, fun a ha => (hvs a ha).ext hext1, hpe'.ext hext1, hp1, hpl, hnF,
          hcl.ext hwf2 hext1 hvs htpl⟩, hr1, hl1, ?_⟩
        intro tty w u vo tv σ2 σ3 σ4 σ5 σ6 hm2 hm3 hu hm4 hm5 hm6
        rw [hmod, show peelFuel - (p - 1) = peelFuel - p + 1 by omega, lets_step hvt hm1' hm2 hm3 hu hm4 hm5 hm6]
      case mem =>
        delta NLMem
        rw [← hBs, e8, e16, e24]
        rw [← hxc] at hm
        xsep hm
      case meas => omega

set_option maxHeartbeats 4000000 in
/-- **`infer_body__lets_ty_put`.** -/
theorem r_tyPut {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n) {nir : Nat} (hnir : nir + 512 ≤ cStackSlack)
    (hir : (instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nir).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    {nrc : Nat} (hnrc : nrc + 512 ≤ cStackSlack)
    (hrc : (instRevRangeCK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nrc).Meets 0 (Kraken.Labels.label! "inst_rev_range_c"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b : Handle)
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm p tp : Nat) (vs : List Handle) (gf : List (BitVec 32)) (w16 w8 : BitVec 64)
    (ty' v' b' tyo : Handle) :
    (cuts L W K n y R ra t ty v b).Region ((bodyC L W K n).Outcome 0 y R ra t) (.tyPut σc xc φc nm p tp vs gf w16 w8 ty' v' b' tyo) := by
  xenter hk
  obtain ⟨⟨⟨hsz, hbp, hlimr⟩, ⟨hdf, hkept, h14, h15, h12, hent, hf, hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, hbx, h13, hvt,
    hvl, hgfl, hvs, hpe', hp1, hpl, hnF, hcl⟩, hrax, htyo, hrest⟩ := hpre
  obtain ⟨hbpN, hlo1, hw1, hw2, harea8, hal0, e8, e16, e24⟩ := buf_geo W ⟨hsz, hbp, hlimr⟩ ⟨hdf, hkept, h14, h15, h12, hent, hf, hview, hacc⟩ hnF
  obtain ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent
  have hBs : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hSs : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have hnB : nm ≤ 16777217 := by rw [peelFuel_val] at hnF; omega
  have hwf := hrep.1.wf
  have hwf2 := hrep.1.wf2
  have h32 : ∀ a ∈ vs, a < 2 ^ 32 := fun a ha => (hvs a ha).lt32 hwf
  have hBw : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := hBs ▸ (hacc.of_geom hG).1.2.1
  have hrspL := s.regs.rsp.toBitVec.isLt
  have htrL := t.regs.rsp.toBitVec.isLt
  have hcv := nOf_val nm
  have hsv := slack_val
  have hc32 : 32 + 4 * nm ≤ nOf nm := by omega
  have hlo0 : y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have htpl : LiveE σc.store tp := by show (σc.store.viewE? tp).isSome = true; rw [hvt]; rfl
  have hty32 : tyo < 2 ^ 32 := htyo.lt32 hwf
  obtain ⟨-, htp8, hlen⟩ := LetIO.view_spanW hrep.1 hvt 8 rfl
  obtain ⟨hty'i, hv'i, hb'i, hty', hv'l, hb'l⟩ := ConLecheX86.Prove.F7.Infer.Body.LetIO.let_kids hwf hvt
  have htp32 : tp < 2 ^ 32 := by have : tp < xc.img.us.length := by simp only [handle_eq] at *; omega
                                 omega
  replace hty'i := ConLecheX86.Prove.F7.Infer.Body.LetIO.natLT hty'i
  replace hv'i := ConLecheX86.Prove.F7.Infer.Body.LetIO.natLT hv'i
  replace hb'i := ConLecheX86.Prove.F7.Infer.Body.LetIO.natLT hb'i
  have hfu := LetIO.let_units (LetIO.view_fields hrep.1 hvt) (by omega) (by omega) (by omega)
  have hlenm : (vs.map (BitVec.ofNat 32)).length = p := by rw [List.length_map, hvl]
  have hxc2 := range_cells v' s.regs.rbp.toBitVec s.regs.r13.toBitVec (vs.map (BitVec.ofNat 32)) 0
    (by rw [hlenm, h13]) (by rw [hlenm]; omega)
  delta NLMem
  rw [← hBs, e8, e16, e24]
  xrun hk
  xcallK hKM.infer with ({ y with x := xc, σ := σc, φ := φc, a := ⟨tyo, false, y.a.d⟩ } :
      KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (frame := F2)
  case hmem =>
    simp only [KAt, bKCells_eq]
    rw [← hBs]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs => exact ⟨zx32 hrax hty32, rfl, h12, htyo⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφn
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hslack
  case hneed => exact hlo0
  case hacc => exact hacc.of_geom hG
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
  case hret =>
  intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
  dsimp only at hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
  simp only [Bool.false_eq_true, ↓reduceIte] at hm2
  obtain ⟨hr2, hl2⟩ := hres2
  replace hr2 : s2.regs.rax.toBitVec.toNat = v2 := hr2
  have hv2 : v2 < 2 ^ 32 := hl2.lt32 hrep2.1.wf
  have hG2 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x2 := hG.trans hgeo2
  have hX2 : y.σ.store.Ext σ2.store := hX.trans hext2
  have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext2 hX_pk hext2_pk)
  have hXc2 : σc.store.Ext σ2.store := hext2
  have hBw2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := hBs ▸ (hacc.of_geom hG2).1.2.1
  simp only [KAt, bKCells_eq]
  rw [← hBs]
  xrun hk
  xcallK hKM.whnf with ({ y with x := x2, σ := σ2, φ := φ2, a := (⟨v2, y.a.d⟩ : HD) } :
      KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (frame := F3)
  case hmem =>
    simp only [KAt, bKCells_eq]
    rw [← hBs]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs => exact ⟨zx32 hr2 hv2, h12, hl2⟩
  case hrep => exact hrep2
  case hn => exact Nat.le_trans hφ2 (Nat.le_trans hφ hφn)
  case htop => exact Nat.le_trans hφ2 (Nat.le_trans hφ hφt)
  case hlo => exact hslack
  case hneed => exact hlo0
  case hacc => exact hacc.of_geom hG2
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
  case hret =>
  intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
  dsimp only at hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
  obtain ⟨hr3, hl3⟩ := hres3
  replace hr3 : s3.regs.rax.toBitVec.toNat = v3 := hr3
  have hv3 : v3 < 2 ^ 32 := hl3.lt32 hrep3.1.wf
  obtain ⟨-, hv33, hlen3, hv3l, -⟩ := blive_facts hrep3.1 hl3
  have hG3 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x3 := hG2.trans hgeo3
  have hX3 : y.σ.store.Ext σ3.store := hX2.trans hext3
  have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)
  have hXc3 : σc.store.Ext σ3.store := hXc2.trans hext3
  have hBw3 : RdOK s.regs.r15.toBitVec (4 * x3.img.us.length) := hBs ▸ (hacc.of_geom hG3).1.2.1
  have hvt3 := hXc3.viewE? hvt
  obtain ⟨-, htp83, -⟩ := LetIO.view_spanW hrep3.1 hvt3 8 rfl
  have hfu3 := LetIO.let_units (LetIO.view_fields hrep3.1 hvt3) (by omega) (by omega) (by omega)
  have hvs3 : ∀ a ∈ vs, LiveE σ3.store a := fun a ha => (hvs a ha).ext hXc3
  simp only [KAt, bKCells_eq]
  rw [← hBs]
  xrun hk
  · xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.reject h14 h15
      (by first | rfl | exact hdf) hkept (bend_any hm (by xent))
  · rename_i htag _ hz
    obtain ⟨u, hu⟩ := LetIO.sort_of_tag hrep3.1 hr3 hl3 htag
    obtain ⟨hv0, hlt, hlts⟩ := (hcl.ext hwf2 hXc3 hvs htpl) hz
    have hlv := (Bind.lbr_let hrep3.1.wf hvt3 hlt hlts).2.1
    rw [hxc2]
    xcallK hrc with ({ y with x := x3, σ := σ3, φ := φ3, a := (⟨v', s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64, vs.map (BitVec.ofNat 32), 0⟩ : RangeA) } :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RangeA) (frame := F4)
    case hmem =>
      simp only [KAt, bKCells_eq]
      rw [← hBs]
      xent
    case h14 => exact hSs
    case h15 => exact hBs
    case hregs =>
      refine ⟨⟨?_, rfl, ?_, rfl, ?_, dec_of_live hrep3.1.wf2 (hv'l.ext hXc3), dec_of_live32 hrep3.1.wf2 hvs3 h32⟩, LClosed.cells hv0 h32, Or.inl rfl⟩
      · show (BitVec.setWidth 64 (x3.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = v'
        exact LetIO.uval hbx rfl hfu3.2.1
      · show s.regs.r13.toBitVec.toNat = _
        rw [hlenm, h13]
      · show 4 * (vs.map (BitVec.ofNat 32)).length ≤ (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64).toNat
        rw [hlenm]
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h13, hbpN]
        omega
    case hrep => exact hrep3
    case hn => exact Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ hφt))
    case htop => exact Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ hφt))
    case hlo => exact hslack
    case hneed => show y.lo.toNat + nrc + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact hacc.of_geom hG3
    case hxacc =>
      show RdOK _ (4 * (vs.map (BitVec.ofNat 32)).length)
      refine RdOK.within_wr hw2 ?_
      rw [hlenm]
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, h13, hbpN]
      omega
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
    case hret =>
    intro s4 v4 σ4 x4 φ4 hm4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
    dsimp only at hm4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
    obtain ⟨hr4, hl4⟩ := hres4
    replace hr4 : s4.regs.rax.toBitVec.toNat = v4 := hr4
    have hm4' : instListRevHF2 v' vs.toArray 0 σ3 = .ok (v4, σ4) := by
      rw [← range_model v' (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64) h32]; exact hm4
    have hv4z : w8 = 0#64 → σ4.store.lbr v4 = 0 := fun _ => Bind.lbr_inst hrep3.1.wf2 (dec_of_live hrep3.1.wf2 (hv'l.ext hXc3)) (fun a ha => dec_of_live hrep3.1.wf2 (hvs3 a ha)) hv0 hlv.1 hlv.2 hm4'
    have hXc4 : σc.store.Ext σ4.store := hXc3.trans hext4
    simp only [KAt, bKCells_eq]
    rw [← hBs]
    xrun hk
    · xcut (.valPut σ4 x4 φ4 nm p tp vs gf s.regs.rax.toBitVec w8 ty' v' b' tyo v4)
      case pre =>
        refine ⟨⟨⟨hsz, hbp, hlimr⟩, ⟨by first | rfl | exact hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩, hf,
          hview, hacc⟩, ⟨hrep4, hG3.trans hgeo4, hX3.trans hext4, by omega, ConLecheX86.F2.Prove.F7.KPadsKept.trans hX3 hext4 hX3_pk hext4_pk⟩,
          hbx, h13, hXc4.viewE? hvt, hvl, hgfl, fun a ha => (hvs a ha).ext hXc4, hpe'.ext hXc4, hp1, hpl, hnF,
          hcl.ext hwf2 hXc4 hvs htpl⟩, hr4, hl4, hv4z, hrax, htyo.ext hXc4, ?_⟩
        intro tv σ5 σ6 hm5 hm6
        exact hrest hm2 hm3 hu hm4' hm5 hm6
      case mem =>
        delta NLMem
        rw [← hBs, e8, e16, e24]
        rw [← hxc2] at hm
        xsep hm
      case meas => omega
  · rename_i htag _ hz
    obtain ⟨u, hu⟩ := LetIO.sort_of_tag hrep3.1 hr3 hl3 htag
    rw [hxc2]
    xcallK hir with ({ y with x := x3, σ := σ3, φ := φ3, a := (⟨v', s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64, vs.map (BitVec.ofNat 32), 0⟩ : RangeA) } :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RangeA) (frame := F4)
    case hmem =>
      simp only [KAt, bKCells_eq]
      rw [← hBs]
      xent
    case h14 => exact hSs
    case h15 => exact hBs
    case hregs =>
      refine ⟨?_, rfl, ?_, rfl, ?_, dec_of_live hrep3.1.wf2 (hv'l.ext hXc3), dec_of_live32 hrep3.1.wf2 hvs3 h32⟩
      · show (BitVec.setWidth 64 (x3.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = v'
        exact LetIO.uval hbx rfl hfu3.2.1
      · show s.regs.r13.toBitVec.toNat = _
        rw [hlenm, h13]
      · show 4 * (vs.map (BitVec.ofNat 32)).length ≤ (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64).toNat
        rw [hlenm]
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h13, hbpN]
        omega
    case hrep => exact hrep3
    case hn => exact Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ hφt))
    case htop => exact Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ hφt))
    case hlo => exact hslack
    case hneed => show y.lo.toNat + nir + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact hacc.of_geom hG3
    case hxacc =>
      show RdOK _ (4 * (vs.map (BitVec.ofNat 32)).length)
      refine RdOK.within_wr hw2 ?_
      rw [hlenm]
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, h13, hbpN]
      omega
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
    case hret =>
    intro s4 v4 σ4 x4 φ4 hm4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
    dsimp only at hm4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
    obtain ⟨hr4, hl4⟩ := hres4
    replace hr4 : s4.regs.rax.toBitVec.toNat = v4 := hr4
    have hm4' : instListRevHF2 v' vs.toArray 0 σ3 = .ok (v4, σ4) := by
      rw [← range_model v' (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64) h32]; exact hm4
    have hv4z : w8 = 0#64 → σ4.store.lbr v4 = 0 := fun h0 => absurd h0 (by simpa using hz)
    have hXc4 : σc.store.Ext σ4.store := hXc3.trans hext4
    simp only [KAt, bKCells_eq]
    rw [← hBs]
    xrun hk
    · xcut (.valPut σ4 x4 φ4 nm p tp vs gf s.regs.rax.toBitVec w8 ty' v' b' tyo v4)
      case pre =>
        refine ⟨⟨⟨hsz, hbp, hlimr⟩, ⟨by first | rfl | exact hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩, hf,
          hview, hacc⟩, ⟨hrep4, hG3.trans hgeo4, hX3.trans hext4, by omega, ConLecheX86.F2.Prove.F7.KPadsKept.trans hX3 hext4 hX3_pk hext4_pk⟩,
          hbx, h13, hXc4.viewE? hvt, hvl, hgfl, fun a ha => (hvs a ha).ext hXc4, hpe'.ext hXc4, hp1, hpl, hnF,
          hcl.ext hwf2 hXc4 hvs htpl⟩, hr4, hl4, hv4z, hrax, htyo.ext hXc4, ?_⟩
        intro tv σ5 σ6 hm5 hm6
        exact hrest hm2 hm3 hu hm4' hm5 hm6
      case mem =>
        delta NLMem
        rw [← hBs, e8, e16, e24]
        rw [← hxc2] at hm
        xsep hm
      case meas => omega

set_option maxHeartbeats 4000000 in
/-- **`infer_body__lets_val_put`.** -/
theorem r_valPut {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b : Handle)
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm p tp : Nat) (vs : List Handle) (gf : List (BitVec 32)) (w16 w8 : BitVec 64)
    (ty' v' b' tyo vo : Handle) :
    (cuts L W K n y R ra t ty v b).Region ((bodyC L W K n).Outcome 0 y R ra t) (.valPut σc xc φc nm p tp vs gf w16 w8 ty' v' b' tyo vo) := by
  xenter hk
  obtain ⟨⟨⟨hsz, hbp, hlimr⟩, ⟨hdf, hkept, h14, h15, h12, hent, hf, hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, hbx, h13, hvt,
    hvl, hgfl, hvs, hpe', hp1, hpl, hnF, hcl⟩, hrax, hvol, hvoz, hw16, htyo, hrest⟩ := hpre
  obtain ⟨hbpN, hlo1, hw1, hw2, harea8, hal0, e8, e16, e24⟩ := buf_geo W ⟨hsz, hbp, hlimr⟩ ⟨hdf, hkept, h14, h15, h12, hent, hf, hview, hacc⟩ hnF
  obtain ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent
  have hBs : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hSs : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have hnB : nm ≤ 16777217 := by rw [peelFuel_val] at hnF; omega
  have hwf := hrep.1.wf
  have hwf2 := hrep.1.wf2
  have h32 : ∀ a ∈ vs, a < 2 ^ 32 := fun a ha => (hvs a ha).lt32 hwf
  have hBw : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := hBs ▸ (hacc.of_geom hG).1.2.1
  have hrspL := s.regs.rsp.toBitVec.isLt
  have htrL := t.regs.rsp.toBitVec.isLt
  have hcv := nOf_val nm
  have hsv := slack_val
  have hc32 : 32 + 4 * nm ≤ nOf nm := by omega
  have hlo0 : y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have htpl : LiveE σc.store tp := by show (σc.store.viewE? tp).isSome = true; rw [hvt]; rfl
  have hvo32 : vo < 2 ^ 32 := hvol.lt32 hwf
  obtain ⟨-, htp8, hlen⟩ := LetIO.view_spanW hrep.1 hvt 8 rfl
  obtain ⟨hty'i, hv'i, hb'i, hty', hv'l, hb'l⟩ := ConLecheX86.Prove.F7.Infer.Body.LetIO.let_kids hwf hvt
  have htp32 : tp < 2 ^ 32 := by have : tp < xc.img.us.length := by simp only [handle_eq] at *; omega
                                 omega
  replace hty'i := ConLecheX86.Prove.F7.Infer.Body.LetIO.natLT hty'i
  replace hv'i := ConLecheX86.Prove.F7.Infer.Body.LetIO.natLT hv'i
  replace hb'i := ConLecheX86.Prove.F7.Infer.Body.LetIO.natLT hb'i
  have hfu := LetIO.let_units (LetIO.view_fields hrep.1 hvt) (by omega) (by omega) (by omega)
  have hlenm : (vs.map (BitVec.ofNat 32)).length = p := by rw [List.length_map, hvl]
  delta NLMem
  rw [← hBs, e8, e16, e24]
  have h4p : s.regs.r13.toBitVec * 4#64 = BitVec.ofNat 64 (4 * p) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, h13]
    omega
  obtain ⟨g0, gf', rfl⟩ : ∃ g0 gf', gf = g0 :: gf' := List.exists_cons_of_length_pos (by omega)
  rw [X86WP.Heap.pointsToWords32_cons, ← h4p]
  xrun hk
  xcallK hKM.infer with ({ y with x := xc, σ := σc, φ := φc, a := ⟨vo, false, y.a.d⟩ } :
      KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (frame := F5)
  case hmem =>
    simp only [KAt, bKCells_eq]
    rw [← hBs]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs => exact ⟨zx32 hrax hvo32, rfl, h12, hvol⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφn
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hslack
  case hneed => exact hlo0
  case hacc => exact hacc.of_geom hG
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
  case hret =>
  intro s5 v5 σ5 x5 φ5 hm5 hres5 hrep5 hgeo5 hext5 hφ5 hext5_pk
  dsimp only at hm5 hres5 hrep5 hgeo5 hext5 hφ5 hext5_pk
  simp only [Bool.false_eq_true, ↓reduceIte] at hm5
  obtain ⟨hr5, hl5⟩ := hres5
  replace hr5 : s5.regs.rax.toBitVec.toNat = v5 := hr5
  have hv5 : v5 < 2 ^ 32 := hl5.lt32 hrep5.1.wf
  have hG5 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x5 := hG.trans hgeo5
  have hX5 : y.σ.store.Ext σ5.store := hX.trans hext5
  have hX5_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext5 hX_pk hext5_pk)
  have hXc5 : σc.store.Ext σ5.store := hext5
  have hBw5 : RdOK s.regs.r15.toBitVec (4 * x5.img.us.length) := hBs ▸ (hacc.of_geom hG5).1.2.1
  have hl15 : LiveE σ5.store tyo := htyo.ext hext5
  simp only [KAt, bKCells_eq]
  rw [← hBs]
  xrun hk
  xcallK hKM.defeq with ({ y with x := x5, σ := σ5, φ := φ5, a := (⟨v5, tyo, y.a.d⟩ : HHD) } :
      KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (frame := F6)
  case hmem =>
    simp only [KAt, bKCells_eq]
    rw [← hBs]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs => exact ⟨zx32 hr5 hv5, hw16, h12, hl5, hl15⟩
  case hrep => exact hrep5
  case hn => exact Nat.le_trans hφ5 (Nat.le_trans hφ hφn)
  case htop => exact Nat.le_trans hφ5 (Nat.le_trans hφ hφt)
  case hlo => exact hslack
  case hneed => exact hlo0
  case hacc => exact hacc.of_geom hG5
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
  case hret =>
  intro s6 v6 σ6 x6 φ6 hm6 hres6 hrep6 hgeo6 hext6 hφ6 hext6_pk
  dsimp only at hm6 hres6 hrep6 hgeo6 hext6 hφ6 hext6_pk
  replace hres6 : s6.regs.rax.toBitVec.toNat = v6.toNat := hres6
  have hG6 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x6 := hG5.trans hgeo6
  have hX6 : y.σ.store.Ext σ6.store := hX5.trans hext6
  have hX6_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX5 hext6 hX5_pk hext6_pk)
  have hXc6 : σc.store.Ext σ6.store := hXc5.trans hext6
  have hBw6 : RdOK s.regs.r15.toBitVec (4 * x6.img.us.length) := hBs ▸ (hacc.of_geom hG6).1.2.1
  have hvt6 := hXc6.viewE? hvt
  obtain ⟨-, htp86, -⟩ := LetIO.view_spanW hrep6.1 hvt6 8 rfl
  have hfu6 := LetIO.let_units (LetIO.view_fields hrep6.1 hvt6) (by omega) (by omega) (by omega)
  simp only [KAt, bKCells_eq]
  rw [← hBs]
  xrun hk
  · xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.reject h14 h15
      (by first | rfl | exact hdf) hkept (bend_any hm (by xent))
  rename_i hb6
  have hbt := resB_true hres6 hb6
  subst hbt
  have hA : s.regs.rbp.toBitVec + BitVec.ofNat 64 (4 * (p + 1)) =
      s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64 + 4#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h13, hbpN]
    omega
  have hC : s.regs.rbp.toBitVec + BitVec.ofNat 64 (4 * p) = s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64 := by
    rw [h4p]
  have hvo32w : BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.ofNat 32 vo := by
    rw [ofNat_of_toNat hrax]; exact setWidth_ofNat32 hvo32
  have hr13 : (s.regs.r13.toBitVec + 1#64).toNat = p + 1 := by
    simp only [BitVec.toNat_add, h13, BitVec.toNat_ofNat]; omega
  have hgf' : gf'.length = nm - (p + 1) := by simp only [List.length_cons] at hgfl; omega
  have hvs6 : ∀ a ∈ vs ++ [vo], LiveE σ6.store a := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact (hvs a ha).ext hXc6
    · rw [List.mem_singleton.1 ha]; exact hvol.ext (hext5.trans hext6)
  xcut (.loop σ6 x6 φ6 nm (p + 1) b' (vs ++ [vo]) gf' w16 w8)
  case pre =>
    refine ⟨⟨hsz, hbp, hlimr⟩, ⟨by first | rfl | exact hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea,
      hslack, hφn, hφt, hd64, hi32⟩, hf, hview, hacc⟩, ⟨hrep6, hG6, hX6, by omega, hX6_pk⟩, LetIO.uval hbx rfl hfu6.2.2, hr13, ?_,
      by rw [List.length_append, hvl]; rfl, hgf', hvs6, hpe'.ext hXc6, by omega, by omega, hnF, ?_⟩
    · rw [Nat.add_sub_cancel]; exact hrest hm5 hm6
    · exact (hcl.ext hwf2 hXc6 hvs htpl).step hrep6.1.wf hvt6 fun h0 => by rw [lbr_live hwf2 hXc6 hvol]; exact hvoz h0
  case mem =>
    delta NLMem
    rw [← hBs, e8, e16, e24]
    simp only [List.map_append, List.map_cons, List.map_nil, WordList.words32_append, List.length_map, words32_single]
    rw [hvl, hA, hC]
    rw [hvo32w] at hm
    xsep hm
  case meas => omega

end

end ConLecheX86.F2.Prove.F7.Infer.Body.LetNest
