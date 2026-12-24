import ConLecheX86.F2.Prove.F7.Infer.BindCuts
import ConLecheX86.Hand.Prove.F7.Infer.LoopTests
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
import ConLecheX86.F2.Prove.F7.Infer.ClosedVals
import ConLecheX86.F2.Models.LamWantedLink
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLeche.Cached (peelFuel)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.Bind.Leaf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer ConLecheX86.F2.Prove.F7.Infer.Body
open ConLecheX86.F2.Prove.F7.Infer.Body.Bind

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
  simp only [RangeA.xcells]
  rw [e4, BitVec.add_sub_cancel, words32_heap]

theorem map_toNat_ofNat32 {vs : List Handle} (h32 : ∀ a ∈ vs, a < 2 ^ 32) :
    (vs.map (BitVec.ofNat 32)).map BitVec.toNat = vs := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id vs]
  apply List.map_congr_left
  intro a ha
  simp only [Function.comp, BitVec.toNat_ofNat, id]
  exact Nat.mod_eq_of_lt (h32 a ha)

/-- The shared form's model (`Red.instRevRangeF2` over the whole range, `d = 0`) is M3b's `instListRevHF2`, by the
definitions (`instListRevHF2 e vs d = Red.instRevRangeF2 e vs 0 vs.size d` is `rfl`). -/
theorem range_model (e : Handle) (top : BitVec 64) {vs : List Handle} (h32 : ∀ a ∈ vs, a < 2 ^ 32) :
    Red.instRevRangeF2 e (RangeA.args ⟨e, top, vs.map (BitVec.ofNat 32), 0⟩) 0
        (vs.map (BitVec.ofNat 32)).length 0 = instListRevHF2 e vs.toArray 0 := by
  simp only [RangeA.args, map_toNat_ofNat32 h32, List.length_map]
  have : vs.length = vs.toArray.size := (List.size_toArray (as := vs)).symm
  rw [this]
  rfl

theorem dec_of_live {st : Store} {h : Handle} (hwf : st.WF) (hl : LiveE st h) : (st.decodeE h).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  exact ConLecheX86.Link.decodeE_isSome_of_view hwf hv

theorem dec_of_live32 {st : Store} (hwf : st.WF) {vs : List Handle} (hl : ∀ a ∈ vs, LiveE st a)
    (h32 : ∀ a ∈ vs, a < 2 ^ 32) : ∀ v ∈ vs.map (BitVec.ofNat 32), (st.decodeE v.toNat).isSome := by
  intro v hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h32 a ha)]
  exact dec_of_live hwf (hl a ha)

theorem armTag_false : armTag false = 6 := rfl
theorem armTag_true : armTag true = 7 := rfl

section
variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (P : Handle) (pw : BitVec 64)

set_option maxHeartbeats 4000000 in
/-- `infer_body__bleaf`: `inst_rev_range_c` (the values are variables just opened: their stored range is 0), `infer`; λ: `abs_range`, on to `lout` at `J = nm`; ∀: `whnf`, the sort
check (`cl_reject`), on to `pout` at `J = nm`. -/
theorem r_leaf {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    {nir : Nat} (hnir : nir + 512 ≤ cStackSlack)
    (hrc : (ConLecheX86.F2.Prove.F7.instRevRangeCK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nir).Meets 0 (Kraken.Labels.label! "inst_rev_range_c"))
    (hcf : CtxFree (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (hSt : ∀ fe e, KnotSt (K fe n e))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (pi : Bool) (ty b : Handle)
    (hpw : pi = false → pw.toNat = P) (hP : P = 0 ∨ LiveE y.σ.store P)
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm tp : Nat) (fvs ss : List Handle) (w24 w16 : BitVec 64) :
    (cuts L W K P pw n y R ra t pi ty b).Region ((armC L W K pi P n).Outcome 0 y R ra t)
      (.leaf σc xc φc nm tp fvs ss w24 w16) := by
  xenter hk
  obtain ⟨⟨hsz, hbp, hlimr⟩, ⟨hdf, hkept, h14, h15, h12, hent, hf, hd32, hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, hbx,
    h13, hmod, hfl, hsl, hfvs, hfok, hss, htp, hn1, hnF⟩ := hpre
  obtain ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent
  have hBs : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hSs : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have hnB : nm ≤ 16777217 := by rw [peelFuel_val] at hnF; omega
  have hwf := hrep.1.wf
  have htp32 : tp < 2 ^ 32 := htp.lt32 hwf
  have h32 : ∀ a ∈ fvs, a < 2 ^ 32 := fun a ha => (hfvs a ha).lt32 hwf
  have hBw : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := hBs ▸ (hacc.of_geom hG).1.2.1
  have hrspL := s.regs.rsp.toBitVec.isLt
  have htrL := t.regs.rsp.toBitVec.isLt
  have hcO : cOf nm % 16 = 0 := by unfold cOf; omega
  have hc48 : 48 + 8 * nm ≤ cOf nm := by unfold cOf; omega
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 48 := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlo1 : y.lo.toNat + cStackSlack ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hw1 : WrOK (s.regs.rbp.toBitVec - 48#64) 48 := harea.2.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hlo1; omega)
  have hw2 : WrOK s.regs.rbp.toBitVec (4 * nm) := harea.2.2.within (by
    simp only [BitVec.toNat_sub]; unfold cStackSlack at hlo1; omega)
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    refine ⟨?_, ?_, harea.2.2.within ?_⟩
    · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hlo1; omega
    · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hlo1; omega
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hlo0 : y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; omega
  have e16 : s.regs.rsp.toBitVec + 16#64 = s.regs.rbp.toBitVec - 32#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hbpN]
    omega
  have e8 : s.regs.rsp.toBitVec + 8#64 = s.regs.rbp.toBitVec - 40#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hbpN]
    omega
  have e40 : s.regs.rsp.toBitVec + 40#64 = s.regs.rbp.toBitVec - 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hbpN]
    omega
  have hlenm : (fvs.map (BitVec.ofNat 32)).length = nm := by rw [List.length_map, hfl]
  have hxc := range_cells tp s.regs.rbp.toBitVec s.regs.r13.toBitVec (fvs.map (BitVec.ofNat 32)) 0
    (by rw [hlenm, h13]) (by rw [hlenm]; omega)
  simp only [BMem, KnotWords]
  rw [← hBs, e8, e16, e40, hxc]
  xrun hk
  xcallK hrc with ({ y with
      x := xc, σ := σc, φ := φc,
      a := (⟨tp, s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64, fvs.map (BitVec.ofNat 32), 0⟩ : RangeA) } :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RangeA) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, bKCells_eq]
    rw [← hBs]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs =>
    refine ⟨⟨zx32 hbx htp32, rfl, ?_, rfl, ?_, dec_of_live hwf htp, dec_of_live32 hwf hfvs h32⟩, hfok.ok.closed hwf h32, Or.inl rfl⟩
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
  case hneed => show y.lo.toNat + nir + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlo1 hnir; omega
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
    have hm1' : instListRevHF2 tp fvs.toArray 0 σc = .ok (v1, σ1) := by
      rw [← range_model tp (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64) h32]; exact hm1
    have hG1 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x1 := hG.trans hgeo1
    have hX1 : ExtC y.σ.store σ1.store := hX.snoc hext1
    have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.transC hX (.of_ext hext1) hX_pk hext1_pk)
    have hN1 : FvN σ1 y.a.d fvs := hfok.step (hcf.strict hrep) (instRev_store hm1') hext1
    simp only [KAt, KnotWords, bKCells_eq]
    rw [← hBs]
    xrun hk
    xcallK hKM.infer with ({ y with x := x1, σ := σ1, φ := φ1, a := ⟨v1, false, y.a.d + nm⟩ } :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (frame := F2)
    case hmem =>
      simp only [KAt, KnotWords, bKCells_eq]
      rw [← hBs]
      xent
    case h14 => exact hSs
    case h15 => exact hBs
    case hregs =>
      refine ⟨zx32 hr1 hv1, rfl, ?_, hl1⟩
      show (s.regs.r12.toBitVec + s.regs.r13.toBitVec).toNat = y.a.d + nm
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
      have hXc2 : σc.store.Ext σ2.store := hext1.trans hext2
      have hXc2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
      simp only [KAt, KnotWords, bKCells_eq]
      rw [← hBs]
      cases pi
      ·
        rw [armTag_false]
        have hpN : pw.toNat = P := hpw rfl
        have hW : ∀ q : MachineData, q.regs.rsp = s.regs.rsp → q.regs.rbp = s.regs.rbp → q.df = false → Kept t q →
            q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → q.regs.r12 = s.regs.r12 → q.regs.r13 = s.regs.r13 →
            WCore W n y t false ty b σ2 x2 φ2 nm v2 fvs ss q := by
          intro q e1 e2 e3 e4 e5 e6 e7 e8
          exact ⟨⟨by rw [e1]; exact hsz, by rw [e1, e2]; exact hbp, by rw [e1]; exact hlimr⟩,
            ⟨e3, e4, by rw [e5]; exact h14, by rw [e6]; exact h15, by rw [e7]; exact h12,
              ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩, hf, hd32, hview, hacc⟩,
            ⟨hrep2, hG2, hX2, by omega, hX2_pk⟩, by rw [e8]; exact h13, hfl, hsl, fun v hv => (hfvs v hv).ext hXc2,
            hN2, fun v hv => SOK.ext hXc2 (hss v hv), hl2, hn1, hnF, rfl⟩
        have hM2 : armM L K false P n y.a y.fe y.e y.σ =
            under y.σ.store.ctx (lamLeafTailWHF2 (K y.fe n y.e) y.a.d P nm fvs.toArray ss.reverse v2) σ2 := by
          rw [hmod]; exact under_congr (leafW_run hm1' hm2)
        have hBw2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := accB hBw (hgeo1.trans hgeo2)
        obtain ⟨-, hv23, hlen2, -, -⟩ := blive_facts hrep2.1 hl2
        rcases Nat.eq_zero_or_pos P with hP0 | hPp
        ·
          have hpw0 : pw = 0#64 := by apply BitVec.eq_of_toNat_eq; rw [hpN, hP0]; rfl
          have hM3 := hM2.trans (under_congr (tailW_none hP0))
          rw [hpw0]
          xrun hk
          xcut (.lclose σ2 x2 φ2 nm v2 fvs ss w24 w16)
          case pre => exact ⟨hW _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl, hr2, hM3⟩
          case mem =>
            simp only [BMem, KnotWords]
            rw [← hBs, e8, e16, e40, hxc, armTag_false]
            xsep hm
        ·
          have hPne : P ≠ 0 := Nat.pos_iff_ne_zero.1 hPp
          have hPl : LiveE σ2.store P := LiveE.extC (hP.resolve_left hPne) hX2
          obtain ⟨-, hP3, -, -, hP32⟩ := blive_facts hrep2.1 hPl
          have hP32' : (P : Nat) < 2 ^ 32 := hP32
          rw [← hpN] at hP3
          rw [← hr2] at hv23
          obtain ⟨vP, hvP⟩ := Option.isSome_iff_exists.1 hPl
          obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.1 hl2
          xrun hk
          · rename_i hz
            exact absurd hpN (by rw [hz]; exact fun h => hPne h.symm)
          ·
            rename_i _ hr
            rw [hpN] at hr
            have hM3 := hM2.trans (under_congr (tailW_open hPne
              (Or.inl (ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_ne_zero16 hrep2.1 hvP hr))))
            xcut (.lclose σ2 x2 φ2 nm v2 fvs ss w24 w16)
            case pre => exact ⟨hW _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl, hr2, hM3⟩
            case mem =>
              simp only [BMem, KnotWords]
              rw [← hBs, e8, e16, e40, hxc, armTag_false]
              xsep hm
          ·
            rename_i _ _ hr
            rw [hr2] at hr
            have hM3 := hM2.trans (under_congr (tailW_open hPne
              (Or.inr (ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_ne_zero16 hrep2.1 hvb hr))))
            xcut (.lclose σ2 x2 φ2 nm v2 fvs ss w24 w16)
            case pre => exact ⟨hW _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl, hr2, hM3⟩
            case mem =>
              simp only [BMem, KnotWords]
              rw [← hBs, e8, e16, e40, hxc, armTag_false]
              xsep hm
          ·
            rename_i hrP hrb _
            rw [hpN] at hrP
            rw [hr2] at hrb
            have hM3 := hM2.trans (under_congr (tailW_walk hPne
              (ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_zero16 hrep2.1 hvP hrP)
              (ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_zero16 hrep2.1 hvb hrb)))
            rw [List.reverse_reverse] at hM3
            xcut (.want σ2 x2 φ2 nm v2 P 0 fvs ss w24 w16)
            case pre =>
              refine ⟨hW _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl, hr2, hpN, by first | trivial | rfl, ?_, hn1, hPl,
                ⟨hPne, hPl, hpN⟩, by first | exact hM3 | (rw [List.drop_zero]; exact hM3),
                fun E hE => ConLecheX86.Link.bounded_of_lbr hrep2.1.wf hE (ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_zero16 hrep2.1 hvP hrP)⟩
              show s.regs.rbp.toBitVec + BitVec.ofNat 64 nm * 4#64 = s.regs.rbp.toBitVec + BitVec.ofNat 64 (4 * nm)
              congr 1
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
              omega
            case mem =>
              simp only [BMem, KnotWords]
              rw [← hBs, e8, e16, e40, hxc, armTag_false]
              xsep hm
      ·
        rw [armTag_true]
        xrun hk
        xcallK hKM.whnf with ({ y with x := x2, σ := σ2, φ := φ2, a := (⟨v2, y.a.d + nm⟩ : HD) } :
            KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (frame := F4)
        case hmem =>
          simp only [KAt, KnotWords, bKCells_eq]
          rw [← hBs]
          xent
        case h14 => exact hSs
        case h15 => exact hBs
        case hregs =>
          refine ⟨zx32 hr2 hv2, ?_, hl2⟩
          show (s.regs.r12.toBitVec + s.regs.r13.toBitVec).toNat = y.a.d + nm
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
          have hXc3 : σc.store.Ext σ3.store := hXc2.trans hext3
          have hXc3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hXc2 hext3 hXc2_pk hext3_pk)
          have hBw3 : RdOK s.regs.r15.toBitVec (4 * x3.img.us.length) := accB hBw ((hgeo1.trans hgeo2).trans hgeo3)
          simp only [KAt, KnotWords, bKCells_eq]
          rw [← hBs]
          xrun hk
          · xend
            exact ConLecheX86.F2.Prove.F7.rmC.out_end (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.reject h14 h15
              (by first | rfl | exact hdf) hkept (bend_any hm (by xent))
          rename_i htag
          have htag' : BitVec.setWidth 32 (BitVec.setWidth 8
              (x3.img.us.getD ((s3.regs.rax.toBitVec * 4#64).toNat / 4) 0#32)) = 3#32 := by
            rw [ix4_0 hr3 hv3, ← hr3]; exact htag
          obtain ⟨u, hu⟩ := sort_of_tag hrep3.1.arena hl3 hr3 hv3 htag'
          have hul := sort_level hrep3.1.wf2 hu
          have hu32 : u < 2 ^ 32 := LiveL_lt32 hrep3.1.wf2 hul
          have hwu := word1_sort hrep3.1.arena hu
          xcut (.pout σ3 x3 φ3 nm nm u fvs ss w24 w16)
          case pre =>
            refine ⟨⟨⟨hsz, hbp, hlimr⟩, ⟨by first | rfl | exact hdf, hkept, h14, h15, h12,
              ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩, hf, hd32, hview, hacc⟩,
              ⟨hrep3, hG3, hX3, by omega, hX3_pk⟩, ?_, h13, ?_, hsl, hfl, fun v hv => SOK.ext hXc3 (hss v hv),
              hul, Nat.le_refl _, hn1, hnF, hN3⟩, rfl⟩
            ·
              show (BitVec.setWidth 64 (x3.img.us.getD (s3.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = u
              rw [hr3, ← ConLecheX86.Prove.Store.WordsU.u64At_lo, hwu, BitVec.toNat_setWidth,
                BitVec.extractLsb'_toNat, Nat.shiftRight_zero, pack_lo hu32 (by decide)]
              exact Nat.mod_eq_of_lt (Nat.lt_trans hu32 (by decide))
            · rw [hmod, List.take_of_length_le (by omega)]
              exact under_congr (flagF_congr (pis_leaf hm1' hm2 hm3 hu))
          case mem =>
            simp only [BMem, KnotWords]
            rw [← hBs, e8, e16, e40, hxc, armTag_true]
            xsep hm
          case meas => omega

end

end ConLecheX86.F2.Prove.F7.Infer.Body.Bind.Leaf
