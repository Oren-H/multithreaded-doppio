import ConLecheX86.F2.Prove.F7.Infer.ClosedVals
import ConLecheX86.F2.Prove.F7.Infer.BindCuts
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLeche.Cached (peelFuel)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.Bind.Loop
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer ConLecheX86.F2.Prove.F7.Infer.Body
open ConLecheX86.F2.Prove.F7.Infer.Body.Bind

/-! ## Constants by `rfl` (no equation lemma of another module's definition) -/

theorem cOf_val (nm : Nat) : cOf nm = (8 * nm + 63) / 16 * 16 := rfl
theorem slack_val : cStackSlack = 331776 := rfl
theorem armTag_false : armTag false = 6 := rfl
theorem armTag_true : armTag true = 7 := rfl

/-! ## The range of `inst_rev_range_m` over `fvs` -/

theorem words32_heap (a : BitVec 64) (vs : List (BitVec 32)) :
    X86WP.Heap.pointsToWords32 a vs = ConLecheX86.Prove.Store.pointsToWords32 a vs := by
  induction vs generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil, ConLecheX86.Prove.Store.pointsToWords32_nil]
  | cons v vs ih =>
    rw [X86WP.Heap.pointsToWords32_cons, ConLecheX86.Prove.Store.pointsToWords32_cons, ih]

/-- The `fvs` array at `q` is the range cells of `inst_rev_range_m(e, q + 4 r, r, d)`. -/
theorem range_cells (e : Handle) (q r : BitVec 64) (cs : List (BitVec 32)) (d : Nat) (hr : r.toNat = cs.length)
    (_hc : 4 * cs.length < 2 ^ 64) :
    X86WP.Heap.pointsToWords32 q cs = RangeA.xcells ⟨e, q + r * 4#64, cs, d⟩ := by
  have e4 : r * 4#64 = BitVec.ofNat 64 (4 * cs.length) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hr]
    omega
  delta RangeA.xcells
  dsimp only
  rw [e4, BitVec.add_sub_cancel, words32_heap]

theorem map_toNat_ofNat32 {vs : List Handle} (h32 : ∀ a ∈ vs, a < 2 ^ 32) :
    (vs.map (BitVec.ofNat 32)).map BitVec.toNat = vs := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id vs]
  apply List.map_congr_left
  intro a ha
  simp only [Function.comp, BitVec.toNat_ofNat, id]
  exact Nat.mod_eq_of_lt (h32 a ha)

/-- The shared form's model (`Red.instRevRange` over the whole range, `d = 0`) is M3b's `instListRevH`, by the
definitions (`instListRevH e vs d = Red.instRevRange e vs 0 vs.size d` is `rfl`). -/
theorem range_model (e : Handle) (top : BitVec 64) {vs : List Handle} (h32 : ∀ a ∈ vs, a < 2 ^ 32) :
    Red.instRevRangeF2 e (RangeA.args ⟨e, top, vs.map (BitVec.ofNat 32), 0⟩) 0
        (vs.map (BitVec.ofNat 32)).length 0 = instListRevHF2 e vs.toArray 0 := by
  rw [show RangeA.args ⟨e, top, vs.map (BitVec.ofNat 32), 0⟩ =
    ((vs.map (BitVec.ofNat 32)).map BitVec.toNat).toArray from rfl, map_toNat_ofNat32 h32, List.length_map]
  have : vs.length = vs.toArray.size := (List.size_toArray (as := vs)).symm
  rw [this]
  rfl

theorem dec_of_live {st : Store} {h : Handle} (hwf : st.WF2) (hl : LiveE st h) : (st.decodeE h).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  exact ConLecheX86.Link.decodeE_isSome_of_view hwf.toWF hv

theorem dec_of_live32 {st : Store} (hwf : st.WF2) {vs : List Handle} (hl : ∀ a ∈ vs, LiveE st a)
    (h32 : ∀ a ∈ vs, a < 2 ^ 32) : ∀ v ∈ vs.map (BitVec.ofNat 32), (st.decodeE v.toNat).isSome := by
  intro v hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h32 a ha)]
  exact dec_of_live hwf (hl a ha)

/-- A unit read (`movl c(%r15,%r,4)`), zero-extended into the 64-bit register. -/
theorem unit_val {us : List (BitVec 32)} {j a : Nat} (hf : us.getD j 0 = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD j 0#32)).toNat = a := by
  rw [BitVec.toNat_setWidth, show (0#32 : BitVec 32) = 0 from rfl, hf, BitVec.toNat_ofNat]
  omega

/-- The same unit at the default `0#32` the stepper writes. -/
theorem unit_eq {us : List (BitVec 32)} {j a : Nat} (hf : us.getD j 0 = BitVec.ofNat 32 a) :
    us.getD j 0#32 = BitVec.ofNat 32 a := hf

theorem sort_unit {us : List (BitVec 32)} {h u : Nat} (hw : u64At us (h + 2) = pack u 0) (hu : u < 2 ^ 32) :
    us.getD (h + 2) 0#32 = BitVec.ofNat 32 u := by
  rw [← ConLecheX86.Prove.Store.WordsU.u64At_lo, hw]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, pack_lo hu (by decide), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hu]

section
variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (P : Handle) (pw : BitVec 64)

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    {nir : Nat} (hnir : nir + 512 ≤ cStackSlack)
    (hrc : (ConLecheX86.F2.Prove.F7.instRevRangeCK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nir).Meets 0 (Kraken.Labels.label! "inst_rev_range_c"))
    {nfv : Nat} (hnfv : nfv + 512 ≤ cStackSlack)
    (hfv : (ctxOpenC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nfv).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hcf : CtxFree (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (hSt : ∀ fe e, KnotSt (K fe n e))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (pi : Bool) (ty b : Handle)
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm p tp : Nat) (fvs ss : List Handle)
    (gf gs : List (BitVec 32)) (w24 w16 : BitVec 64) :
    (cuts L W K P pw n y R ra t pi ty b).Region ((armC L W K pi P n).Outcome 0 y R ra t)
      (.loop σc xc φc nm p tp fvs ss gf gs w24 w16) := by
  xenter hk
  obtain ⟨⟨hsz, hbp, hlimr⟩, ⟨hdf, hkept, h14, h15, h12, hent, hf, hd32, hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, hbx,
    h13, hmod, hfl, hsl, hgfl, hgsl, hfvs, hfo, hss, hpe, hp1, hpn, hnF⟩ := hpre
  obtain ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent
  have hBs : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hSs : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have hnB : nm ≤ 16777217 := by rw [peelFuel_val] at hnF; omega
  have hwf := hrep.1.wf
  have hwf2 := hrep.1.wf2
  have h32 : ∀ a ∈ fvs, a < 2 ^ 32 := fun a ha => (hfvs a ha).lt32 hwf
  have hBw : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := hBs ▸ (hacc.of_geom hG).1.2.1
  have hrspL := s.regs.rsp.toBitVec.isLt
  have htrL := t.regs.rsp.toBitVec.isLt
  have hcv := cOf_val nm
  have hsv := slack_val
  have hcO : cOf nm % 16 = 0 := by omega
  have hc48 : 48 + 8 * nm ≤ cOf nm := by omega
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 48 := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlo1 : y.lo.toNat + cStackSlack ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hw1 : WrOK (s.regs.rbp.toBitVec - 48#64) 48 := harea.2.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have hw2 : WrOK s.regs.rbp.toBitVec (8 * nm) := harea.2.2.within (by
    simp only [BitVec.toNat_sub]; omega)
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    refine ⟨?_, ?_, harea.2.2.within ?_⟩
    · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hlo0 : y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have e8 : s.regs.rsp.toBitVec + 8#64 = s.regs.rbp.toBitVec - 40#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hbpN]
    omega
  have e16 : s.regs.rsp.toBitVec + 16#64 = s.regs.rbp.toBitVec - 32#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hbpN]
    omega
  have e24 : s.regs.rsp.toBitVec + 24#64 = s.regs.rbp.toBitVec - 24#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hbpN]
    omega
  have e32 : s.regs.rsp.toBitVec + 32#64 = s.regs.rbp.toBitVec - 16#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hbpN]
    omega
  delta LMem
  rw [← hBs, e8, e16, e24, e32]
  xstep 3
  case ht =>
    rename_i hge
    have hpn' : p = nm := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, h13, decide_eq_false_iff_not, Nat.not_lt] at hge
      omega
    have hgf0 : gf = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hgs0 : gs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hgf0 hgs0
    rw [show nm - p = 0 by omega] at hpe
    have hstop := hpe.zero
    xcut (.leaf σc xc φc nm tp fvs ss w24 w16)
    case pre =>
      refine ⟨⟨hsz, hbp, hlimr⟩, ⟨hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64,
        hi32⟩, hf, hd32, hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, hbx, by rw [h13, hpn'], ?_, by omega, by omega, hfvs, hfo,
        hss, hstop, by omega, hnF⟩
      rw [hmod, hpn']
      rw [Nat.sub_self]
      exact under_congr teleW_leaf
    case mem =>
      delta BMem
      rw [← hBs, e8, e16, e24, e32]
      simp only [X86WP.Heap.pointsToWords32_nil, emp_sepConj] at hm
      xsep hm
    case meas => omega
  rename_i hlt
  have hpl : p < nm := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, h13, decide_eq_true_eq] at hlt
    omega
  obtain ⟨ty', b', hvt, hpe'⟩ := PeelEnd.succ (show PeelEnd σc.store pi tp (nm - (p + 1) + 1) by
    rwa [show nm - (p + 1) + 1 = nm - p by omega])
  have htpl : LiveE σc.store tp := by show (σc.store.viewE? tp).isSome = true; rw [hvt]; rfl
  obtain ⟨-, htp3, hlen, htpL, htp32⟩ := blive_facts hrep.1 htpl
  obtain ⟨hty', hb'l, hty'i, hb'i⟩ := kids_mkB hwf2 hvt
  have hw1t := word1_mkB hrep.1.arena hvt
  have hty'32 : ty' < 2 ^ 32 := Nat.lt_trans hty'i htp32
  have hb'32 : b' < 2 ^ 32 := Nat.lt_trans hb'i htp32
  have hlenm : (fvs.map (BitVec.ofNat 32)).length = p := by rw [List.length_map, hfl]
  have hxc := range_cells ty' s.regs.rbp.toBitVec s.regs.r13.toBitVec (fvs.map (BitVec.ofNat 32)) 0
    (by rw [hlenm, h13]) (by rw [hlenm]; omega)
  xrun hk
  rw [hxc]
  xcallK hrc with ({ y with
      x := xc, σ := σc, φ := φc,
      a := (⟨ty', s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64, fvs.map (BitVec.ofNat 32), 0⟩ : RangeA) } :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RangeA) (frame := F1)
  case hmem =>
    simp only [KAt, bKCells_eq]
    rw [← hBs]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs =>
    refine ⟨⟨?_, rfl, ?_, rfl, ?_, dec_of_live hwf2 hty', dec_of_live32 hwf2 hfvs h32⟩, hfo.ok.closed hwf h32, Or.inl rfl⟩
    · show (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat = ty'
      rw [hbx]; exact unit_val hw1t.1 hty'32
    · show s.regs.r13.toBitVec.toNat = _
      rw [hlenm, h13]
    · show 4 * (fvs.map (BitVec.ofNat 32)).length ≤ (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64).toNat
      rw [hlenm]
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h13, hbpN]
      omega
  case hrep => exact hrep
  case hn => show φc ≤ fuelTop; exact Nat.le_trans hφ hφt
  case htop => show φc ≤ fuelTop; exact Nat.le_trans hφ hφt
  case hlo => exact hslack
  case hneed => show y.lo.toNat + nir + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hacc.of_geom hG
  case hxacc =>
    show RdOK _ (4 * (fvs.map (BitVec.ofNat 32)).length)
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
  have hv1 : v1 < 2 ^ 32 := hl1.lt32 hrep1.1.wf
  have hm1' : instListRevHF2 ty' fvs.toArray 0 σc = .ok (v1, σ1) := by
    rw [← range_model ty' (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64) h32]; exact hm1
  have hG1 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x1 := hG.trans hgeo1
  have hX1 : ExtC y.σ.store σ1.store := hX.snoc hext1
  have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.transC hX (.of_ext hext1) hX_pk hext1_pk)
  have hN1 : FvN σ1 y.a.d fvs := hfo.step (hcf.strict hrep) (instRev_store hm1') hext1
  simp only [KAt, bKCells_eq]
  rw [← hBs]
  xrun hk
  xcallK hKM.infer with ({ y with x := x1, σ := σ1, φ := φ1, a := ⟨v1, false, y.a.d + p⟩ } :
      KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (frame := F2)
  case hmem =>
    simp only [KAt, bKCells_eq]
    rw [← hBs]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs =>
    refine ⟨zx32 hr1 hv1, rfl, ?_, hl1⟩
    show (s.regs.r12.toBitVec + s.regs.r13.toBitVec).toNat = y.a.d + p
    simp only [BitVec.toNat_add, h12, h13]
    omega
  case hrep => exact hrep1
  case hn => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφn)
  case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
  case hlo => exact hslack
  case hneed => exact hlo0
  case hacc => exact hacc.of_geom hG1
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
  have hG2 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x2 := hG1.trans hgeo2
  have hX2 : ExtC y.σ.store σ2.store := hX1.snoc hext2
  have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.transC hX1 (.of_ext hext2) hX1_pk hext2_pk)
  have hN2 : FvN σ2 y.a.d fvs := hN1.keep (((hSt y.fe y.e).infer _ _).kept (hcf.strict hrep1) hm2) (by rw [hfl]; exact Nat.le_refl _) hext2
  simp only [KAt, bKCells_eq]
  rw [← hBs]
  xrun hk
  xcallK hKM.whnf with ({ y with x := x2, σ := σ2, φ := φ2, a := (⟨v2, y.a.d + p⟩ : HD) } :
      KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (frame := F3)
  case hmem =>
    simp only [KAt, bKCells_eq]
    rw [← hBs]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs =>
    refine ⟨zx32 hr2 hv2, ?_, hl2⟩
    show (s.regs.r12.toBitVec + s.regs.r13.toBitVec).toNat = y.a.d + p
    simp only [BitVec.toNat_add, h12, h13]
    omega
  case hrep => exact hrep2
  case hn => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hφ hφn))
  case htop => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hφ hφt))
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
  have hX3 : ExtC y.σ.store σ3.store := hX2.snoc hext3
  have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.transC hX2 (.of_ext hext3) hX2_pk hext3_pk)
  have hN3 : FvN σ3 y.a.d fvs := hN2.keep (((hSt y.fe y.e).whnf _ _).kept (hcf.strict hrep2) hm3) (by rw [hfl]; exact Nat.le_refl _) hext3
  have hXc3 : σc.store.Ext σ3.store := (hext1.trans hext2).trans hext3
  have hXc3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hext1.trans hext2) hext3 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk) hext3_pk)
  have hBw3 : RdOK s.regs.r15.toBitVec (4 * x3.img.us.length) := accB hBw ((hgeo1.trans hgeo2).trans hgeo3)
  simp only [KAt, bKCells_eq]
  rw [← hBs]
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x3.img.us) (by xent) hBw3 (fun hU => ?_)
  obtain ⟨rt0, at0⟩ := hU.tag s3.regs.rax.toBitVec (by rw [hr3]; omega)
  obtain ⟨rt2, at2⟩ := hU.unit s3.regs.rax.toBitVec 8 2 rfl (by rw [hr3]; omega)
  xrun hk
  · xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.reject h14 h15
      (by first | rfl | exact hdf) hkept (bend_any hm (by xent))
  rename_i htag
  obtain ⟨u, hu⟩ := sort_of_tag hrep3.1.arena hl3 hr3 hv3 (by rw [ix4_0 hr3 hv3, ← hr3]; exact htag)
  have hul := sort_level hrep3.1.wf2 hu
  have hu32 : u < 2 ^ 32 := LiveL_lt32 hrep3.1.wf2 hul
  have hwu := word1_sort hrep3.1.arena hu
  have hl13 : LiveE σ3.store v1 := hl1.ext (hext2.trans hext3)
  have hs3 := hcf.strict hrep3
  have hdp : y.a.d + p = y.a.d + fvs.length := by rw [hfl]
  xcallKF2 hfv with ({ y with x := x3, σ := σ3, φ := φ3, a := (⟨y.a.d + p, v1, false⟩ : OA) } :
      KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) OA) (frame := F4)
  case hxi => trivial
  case hxf =>
    show AfterOne σ3 (y.a.d + p) false
    rw [hdp]
    exact hN3.nest.afterOne fun _ h => by rw [h] at hfl; simp at hfl; omega
  case hmem =>
    simp only [KAt, bKCells_eq]
    rw [← hBs]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs =>
    refine ⟨?_, hr1, ?_, hl13⟩
    · show (s.regs.r12.toBitVec + s.regs.r13.toBitVec).toNat = y.a.d + p
      simp only [BitVec.toNat_add, h12, h13]
      omega
    · refine ⟨fun h => (nomatch h), fun h => ?_⟩
      have := congrArg BitVec.toNat (show s.regs.r13.toBitVec = 0#64 from h)
      rw [h13, BitVec.toNat_ofNat] at this
      omega
  case hrep => exact hrep3
  case hn => show φ3 ≤ fuelTop; exact Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hφ hφt)))
  case htop => show φ3 ≤ fuelTop; exact Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hφ hφt)))
  case hlo => exact hslack
  case hneed => show y.lo.toNat + nfv + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hacc.of_geom hG3
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
  case hret =>
  intro s4 v4 σ4' x4 φ4 hm4 hres4 hrep4' hgeo4 hext4' hφ4 hext4_pk'
  dsimp only at hm4 hres4 hrep4' hgeo4 hext4' hφ4 hext4_pk'
  obtain ⟨hr4, hl4'⟩ := hres4
  have hstep := fun f => teleW_step (P := P) (pi := pi) (stk := ss.reverse) (f := f) hvt hm1' hm2 hm3 hu hs3 hrep3.1.wf2 hl13 hm4
  rw [hdp] at hm4
  obtain ⟨-, hext4, hnest4, kv, hfvv⟩ := openOK_opF2.opened hN3.nest hs3 hrep3.1.wf2 hl13 hm4 fun h => nomatch h
  rw [← hdp] at hext4 hnest4 hfvv
  obtain ⟨σ4, hσ4⟩ : ∃ σ4, putCtx σ4' (ctxAt (y.a.d + p) v4 σ3.store.ctx) = σ4 := ⟨_, rfl⟩
  have hrep4 : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x4 σ4 := hσ4 ▸ hcf.rep _ hrep4'
  have hl4 : LiveE σ4.store v4 := hσ4 ▸ hl4'
  have hul4 : LiveL σ4.store u := hσ4 ▸ LiveL_ext hext4' hul
  have hext4_pk : ConLecheX86.F2.Prove.F7.KPadsKept σ3.store σ4.store x3.img x4.img := hσ4 ▸ hext4_pk'
  rw [hσ4] at hstep hext4 hnest4 hfvv
  replace hr4 : s4.regs.rax.toBitVec.toNat = v4 := hr4
  have hv4 : v4 < 2 ^ 32 := hl4.lt32 hrep4.1.wf
  have hG4 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x4 := hG3.trans hgeo4
  have hX4 : ExtC y.σ.store σ4.store := hX3.trans hext4
  have hX4_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.transC hX3 hext4 hX3_pk hext4_pk)
  have hXc4 : ExtC σc.store σ4.store := (ExtC.of_ext hXc3).trans hext4
  have hBw4 : RdOK s.regs.r15.toBitVec (4 * x4.img.us.length) := accB hBw (((hgeo1.trans hgeo2).trans hgeo3).trans hgeo4)
  have hl4x : x4.img.us.length = xc.img.us.length := by rw [hG4.1.1, hG.1.1]
  have htp3' : tp + 3 ≤ x4.img.us.length := by omega
  have h4p : s.regs.r13.toBitVec * 4#64 = BitVec.ofNat 64 (4 * p) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, h13]
    omega
  have h4nm : BitVec.ofNat 64 nm * 4#64 = BitVec.ofNat 64 (4 * nm) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  obtain ⟨g0, gf', rfl⟩ : ∃ g0 gf', gf = g0 :: gf' := List.exists_cons_of_length_pos (by omega)
  obtain ⟨h0, gs', rfl⟩ : ∃ h0 gs', gs = h0 :: gs' := List.exists_cons_of_length_pos (by omega)
  simp only [KAt, bKCells_eq]
  rw [← hBs, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_cons, ← h4p, ← h4nm]
  have hrb := hsz
  have hA : s.regs.rbp.toBitVec + BitVec.ofNat 64 (4 * (p + 1)) =
      s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64 + 4#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h13, hbpN]
    omega
  have hB' : s.regs.rbp.toBitVec + BitVec.ofNat 64 (4 * nm) + BitVec.ofNat 64 (4 * (p + 1)) =
      s.regs.rbp.toBitVec + BitVec.ofNat 64 nm * 4#64 + s.regs.r13.toBitVec * 4#64 + 4#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h13, hbpN]
    omega
  have hC : s.regs.rbp.toBitVec + BitVec.ofNat 64 (4 * p) = s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64 := by
    rw [h4p]
  have hD : s.regs.rbp.toBitVec + BitVec.ofNat 64 (4 * nm) + BitVec.ofNat 64 (4 * p) =
      s.regs.rbp.toBitVec + BitVec.ofNat 64 nm * 4#64 + s.regs.r13.toBitVec * 4#64 := by
    rw [h4p, h4nm]
  have hE : s.regs.rbp.toBitVec + BitVec.ofNat 64 (4 * nm) = s.regs.rbp.toBitVec + BitVec.ofNat 64 nm * 4#64 := by
    rw [h4nm]
  have hw14 := word1_mkB hrep4.1.arena (hXc4.viewE? hvt)
  have hv4w : BitVec.setWidth 32 s4.regs.rax.toBitVec = BitVec.ofNat 32 v4 := by
    rw [ofNat_of_toNat hr4]; exact setWidth_ofNat32 hv4
  have huw : x3.img.us.getD (s3.regs.rax.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 u := by
    rw [hr3]; exact sort_unit hwu hu32
  have hdw : x4.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 ty' := by
    rw [hbx]; exact unit_eq hw14.1
  have hrbx : (BitVec.setWidth 64 (x4.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = b' := by
    rw [hbx]; exact unit_val hw14.2 hb'32
  have hr13 : (s.regs.r13.toBitVec + 1#64).toNat = p + 1 := by
    simp only [BitVec.toNat_add, h13, BitVec.toNat_ofNat]; omega
  have hgf' : gf'.length = nm - (p + 1) := by simp only [List.length_cons] at hgfl; omega
  have hgs' : gs'.length = nm - (p + 1) := by simp only [List.length_cons] at hgsl; omega
  have hfvs4 : ∀ v ∈ fvs ++ [v4], LiveE σ4.store v := by
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · exact LiveE.extC (hfvs v hv) hXc4
    · rw [List.mem_singleton.1 hv]; exact hl4
  have hfo4 : FvN σ4 y.a.d (fvs ++ [v4]) := by
    refine ⟨fun v hv => ?_, hnest4⟩
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨i, ty, he⟩ := hfo.ok v hv
      exact ⟨i, ty, hXc4.viewE? he⟩
    · rw [List.mem_singleton.1 hv]; exact ⟨_, _, hfvv⟩
  have hf4 : (fvs ++ [v4]).length = p + 1 := by rw [List.length_append, hfl]; rfl
  cases pi
  · rw [armTag_false]
    xrun hk
    xcut (.loop σ4 x4 φ4 nm (p + 1) b' (fvs ++ [v4]) (ss ++ [ty']) gf' gs' s1.regs.rax.toBitVec
      (BitVec.setWidth 64 (BitVec.ofNat 32 u)))
    case pre =>
      refine ⟨⟨hsz, hbp, hlimr⟩, ⟨by first | rfl | exact hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea,
        hslack, hφn, hφt, hd64, hi32⟩, hf, hd32, hview, hacc⟩, ⟨hrep4, hG4, hX4, by omega, hX4_pk⟩, hrbx, hr13, ?_, hf4,
        by rw [List.length_append, hsl]; rfl, hgf', hgs', hfvs4, hfo4, ?_, hpe'.extC hXc4, by omega, by omega, hnF⟩
      · rw [hmod, show nm - p = nm - (p + 1) + 1 by omega]
        refine (under_step (hstep _)).trans ?_
        rw [← cons_rev]
        try rfl
      · intro v hv
        rcases List.mem_append.1 hv with hv | hv
        · exact SOK.extC hXc4 (hss v hv)
        · rw [List.mem_singleton.1 hv]; exact LiveE.extC hty' hXc4
    case mem =>
      delta LMem
      rw [← hBs, e8, e16, e24, e32, armTag_false]
      simp only [List.map_append, List.map_cons, List.map_nil, WordList.words32_append, List.length_map,
        words32_single]
      rw [hfl, hsl, hB', hD, hA, hC, hE]
      rw [huw, hdw, hv4w, ← hxc] at hm
      xsep hm
    case meas => omega
  · rw [armTag_true]
    xrun hk
    xcut (.loop σ4 x4 φ4 nm (p + 1) b' (fvs ++ [v4]) (ss ++ [u]) gf' gs' s1.regs.rax.toBitVec
      (BitVec.setWidth 64 (BitVec.ofNat 32 u)))
    case pre =>
      refine ⟨⟨hsz, hbp, hlimr⟩, ⟨by first | rfl | exact hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea,
        hslack, hφn, hφt, hd64, hi32⟩, hf, hd32, hview, hacc⟩, ⟨hrep4, hG4, hX4, by omega, hX4_pk⟩, hrbx, hr13, ?_, hf4,
        by rw [List.length_append, hsl]; rfl, hgf', hgs', hfvs4, hfo4, ?_, hpe'.extC hXc4, by omega, by omega, hnF⟩
      · rw [hmod, show nm - p = nm - (p + 1) + 1 by omega]
        refine (under_step (hstep _)).trans ?_
        rw [← cons_rev]
        try rfl
      · intro v hv
        rcases List.mem_append.1 hv with hv | hv
        · exact SOK.extC hXc4 (hss v hv)
        · rw [List.mem_singleton.1 hv]; exact hul4
    case mem =>
      delta LMem
      rw [← hBs, e8, e16, e24, e32, armTag_true]
      simp only [List.map_append, List.map_cons, List.map_nil, WordList.words32_append, List.length_map,
        words32_single]
      rw [hfl, hsl, hB', hD, hA, hC, hE]
      rw [huw, hv4w, ← hxc] at hm
      xsep hm
    case meas => omega

end

end ConLecheX86.F2.Prove.F7.Infer.Body.Bind.Loop
