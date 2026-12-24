import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.Hand.Prove.F7.Infer.LoopTests
import ConLecheX86.F2.Prove.F7.Infer.BindCuts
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

namespace ConLecheX86.F2.Prove.F7.Infer.Body.Bind
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer ConLecheX86.F2.Prove.F7.Infer.Body

theorem sort_lo {us : List (BitVec 32)} {j u : Nat} (h : u64At us j = pack u 0) (hu : u < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD j 0#32)).toNat = u := by
  rw [← ConLecheX86.Prove.Store.WordsU.u64At_lo, h, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat]
  simp only [pack, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  omega

theorem unit_val {us : List (BitVec 32)} {j a : Nat} (hf : us.getD j 0 = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD j 0#32)).toNat = a := by
  rw [BitVec.toNat_setWidth, show (0#32 : BitVec 32) = 0 from rfl, hf, BitVec.toNat_ofNat]
  omega

theorem tag_cmp4 {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) {r d : BitVec 64} (hr : r.toNat = h) {pi : Bool} (hd : d.toNat = armTag pi) :
    (BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD r.toNat 0#32)) = BitVec.setWidth 32 d) ↔
      tagOf (.e e) = armTag pi := by
  rw [hr]
  have htw : (ws.getD h 0#32).toNat % 256 = tagOf (.e e) := tag_word har hv
  have hlt := armTag_lt pi
  constructor
  · intro heq
    have := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_setWidth, hd] at this
    omega
  · intro heq
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, hd]
    omega

/-- `cmpq $16777216, %rax` not above. -/
theorem far_le {r : BitVec 64} {cnt : Nat} (hax : r.toNat = cnt) (h : (16777216#64).ult r = false) : cnt ≤ 16777216 := by
  refine Nat.le_of_not_lt fun hlt => ?_
  have : (16777216#64).ult r = true := by simpa [BitVec.ult, hax] using hlt
  rw [this] at h; cases h

theorem nest_kind_at {pk : Handle → RM (Option Handle)} {pi : Bool} {t : Handle} {cnt : Nat} {v : NodeE} {σ : RState} (_ : cnt ≤ peelFuel + 1) (h : cnt ≤ peelFuel)
    (hv : σ.store.viewE? t = some v) (hne : ∀ ty b, v ≠ mkB pi ty b) : nestLenH pk pi (peelFuel + 1 - cnt) t cnt σ = .ok (cnt - 1, σ) := by
  rw [show peelFuel + 1 - cnt = (peelFuel - cnt) + 1 by omega]; exact nest_kind hv hne

theorem nest_more_at {pk : Handle → RM (Option Handle)} {pi : Bool} {t ty b : Handle} {cnt : Nat} {σ : RState} (h : cnt ≤ peelFuel)
    (hv : σ.store.viewE? t = some (mkB pi ty b)) (he : nestEndH pk t cnt σ = .ok (false, σ)) :
    nestLenH pk pi (peelFuel + 1 - cnt) t cnt σ = nestLenH pk pi (peelFuel + 1 - (cnt + 1)) b (cnt + 1) σ := by
  rw [show peelFuel + 1 - cnt = (peelFuel - cnt) + 1 by omega, show peelFuel + 1 - (cnt + 1) = peelFuel - cnt by omega]; exact nest_more hv he

section
variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (P : Handle) (pw : BitVec 64)

variable {L W K P} in
/-- The count has come to its end. -/
theorem _root_.ConLecheX86.F2.Prove.F7.Infer.Body.Bind.CPre.done {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {t : MachineData} {pi : Bool} {ty b u fv0 : Handle} {σc : RState}
    {xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {φc cnt tc : Nat} {s : MachineData} (h : CPre L W K P n y t pi ty b u fv0 σc xc φc cnt tc s)
    (hn : nestLenH (probeU y.fe y.e .infer) pi (peelFuel + 1 - cnt) tc cnt σc = .ok (cnt - 1, σc)) : CdPre L W K P n y t pi ty b u fv0 σc xc φc cnt tc s := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8.trans (under_congr (bok hn)), a9⟩

variable {L W K P} in
/-- The same count at another state of the machine and another image. -/
theorem _root_.ConLecheX86.F2.Prove.F7.Infer.Body.Bind.CPre.at {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {t : MachineData} {pi : Bool} {ty b u fv0 : Handle} {σc : RState}
    {xc x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {φc φ' cnt tc : Nat} {s q : MachineData} (h : CPre L W K P n y t pi ty b u fv0 σc xc φc cnt tc s)
    (hst : StOC W y σc x' φ') (e1 : q.regs.rsp = s.regs.rsp) (e2 : q.df = false) (e3 : Kept t q) (e4 : q.regs.r14 = s.regs.r14) (e5 : q.regs.r15 = s.regs.r15)
    (e6 : q.regs.r12 = s.regs.r12) (e7 : q.regs.rbx = s.regs.rbx) (e8 : q.regs.rax.toBitVec.toNat = cnt) (e9 : q.regs.rcx.toBitVec.toNat = tc)
    (e10 : q.regs.rdx.toBitVec.toNat = armTag pi) : CPre L W K P n y t pi ty b u fv0 σc x' φ' cnt tc q := by
  obtain ⟨a1, ⟨b1, b2, b3, b4, b5, b6⟩, a3, a4, a5, a6, a7, a8⟩ := h
  exact ⟨by rw [e1]; exact a1, ⟨e2, e3, e4.trans b3, e5.trans b4, by rw [e6]; exact b5, b6⟩, hst, by rw [e7]; exact a4, e8, e9, e10, a8⟩

theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n) {nfv : Nat} (hnfv : nfv + 512 ≤ cStackSlack)
    (hfv : (ctxOpenC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nfv).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hcf : CtxFree (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (hSt : ∀ fe e, KnotSt (K fe n e))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (pi : Bool) (ty b : Handle) :
    (cuts L W K P pw n y R ra t pi ty b).Region ((armC L W K pi P n).Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hbx, h12, h13, hax, hent, hview, hrep, hacc⟩, hf⟩ := hpre
  obtain ⟨hS, hB, hal, hlim, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent
  have hBs : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hSs : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  refine bwpS_ent (P' := X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec y.x.img.us ∗ (BRest (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x ∗
    KnotWords y.S y.lim y.φ y.e ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗
    memRegion s.regs.rsp.toBitVec 24 ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ pw) ∗
    memRegion (s.regs.rsp.toBitVec + 32#64) 24 ∗ (SFrame ra t ∗ R))) ?_ ?_
  · simp only [EntMem, SFrame, bKCells_eq]
    rw [hsp, hBs]
    xent
  have hBw : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := hBs ▸ hacc.1.2.1
  have hlo88 : y.lo.toNat + 88 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  obtain ⟨hsr, hsw⟩ : StackAt 88 t.regs.rsp.toBitVec := harea.guard hlo88
  have hb88 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 88 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hb88' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 88 := hsp
  rw [← hb88'] at hsr hsw
  obtain ⟨hi0, hi3, hlen, hi, -⟩ := blive_facts hrep.1 (show LiveE y.σ.store y.a.i by rw [LiveE, hview]; rfl)
  have hwf := hrep.1.wf
  obtain ⟨hty, hbl, htyi, hbi⟩ := kids_mkB hrep.1.wf2 hview
  have hw1 := word1_mkB hrep.1.arena hview
  have hty32 : ty < 2 ^ 32 := Nat.lt_trans htyi hi32
  have hb32 : b < 2 ^ 32 := Nat.lt_trans hbi hi32
  have hrdi : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat = ty := by
    rw [hbx]; exact unit_val hw1.1 hty32
  have harea96 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 96) (by unfold cStackSlack at hslack; omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  xrun hk
  xcallK hKM.infer with ({ y with a := ⟨ty, false, y.a.d⟩ } : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, bKCells_eq]
    rw [← hBs]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs => exact ⟨hrdi, rfl, h12, hty⟩
  case hrep => exact hrep
  case hn => exact hφn
  case htop => exact hφt
  case hlo => exact hslack
  case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslack; omega
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea96
  case hal => exact hal0
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    dsimp only at hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [Bool.false_eq_true, ↓reduceIte] at hm1
    obtain ⟨hr1, hl1⟩ := hres1
    replace hr1 : s1.regs.rax.toBitVec.toNat = v1 := hr1
    have hv1 : v1 < 2 ^ 32 := hl1.lt32 hrep1.1.wf
    simp only [KAt, KnotWords, bKCells_eq]
    rw [← hBs]
    xrun hk
    xcallK hKM.whnf with ({ y with x := x1, σ := σ1, φ := φ1, a := ⟨v1, y.a.d⟩ } : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD)
      (frame := F2)
    case hmem =>
      simp only [KAt, KnotWords, bKCells_eq]
      rw [← hBs]
      xent
    case h14 => exact hSs
    case h15 => exact hBs
    case hregs => exact ⟨zx32 hr1 hv1, h12, hl1⟩
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hφ1 hφn
    case htop => exact Nat.le_trans hφ1 hφt
    case hlo => exact hslack
    case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslack; omega
    case hacc => exact hacc.of_geom hgeo1
    case hxacc => trivial
    case harea => exact harea96
    case hal => exact hal0
    case hdf => rfl
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
    case hret =>
      intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      dsimp only at hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      obtain ⟨hr2, hl2⟩ := hres2
      replace hr2 : s2.regs.rax.toBitVec.toNat = v2 := hr2
      have hv2 : v2 < 2 ^ 32 := hl2.lt32 hrep2.1.wf
      obtain ⟨-, hv23, hlen2, hv2l, -⟩ := blive_facts hrep2.1 hl2
      have hG2 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x2 := hgeo1.trans hgeo2
      have hBw2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := accB hBw hG2
      have hl2e : x2.img.us.length = y.x.img.us.length := hG2.1.1
      have hX2 : y.σ.store.Ext σ2.store := hext1.trans hext2
      have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
      have hview2 := hX2.viewE? hview
      have hw1' := word1_mkB hrep2.1.arena hview2
      simp only [KAt, KnotWords, bKCells_eq, sepConj_assoc]
      rw [← hBs]
      refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x2.img.us) (by xent) hBw2 (fun hUs => ?_)
      obtain ⟨rsg, asg⟩ := hUs.tag s2.regs.rax.toBitVec (by omega)
      obtain ⟨rs1, as1⟩ := hUs.unit s.regs.rbx.toBitVec 4 1 rfl (by omega)
      obtain ⟨rs2, as2⟩ := hUs.unit s2.regs.rax.toBitVec 8 2 rfl (by omega)
      xrun hk
      · xend
        exact ConLecheX86.F2.Prove.F7.rmC.out_end (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept
          (bend_any hm (by xent))
      rename_i htag _
      rw [hr2, ← ix4_0 hr2 hv2] at htag
      obtain ⟨u, hu⟩ := sort_of_tag hrep2.1.arena hl2 hr2 hv2 htag
      have hul := sort_level hrep2.1.wf2 hu
      have hu32 : u < 2 ^ 32 := LiveL_lt32 hrep2.1.wf2 hul
      have hwu := word1_sort hrep2.1.arena hu
      have hrsi : (BitVec.setWidth 64 (x2.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat = ty := by
        rw [hbx]; exact unit_val hw1'.1 hty32
      have hs2 := hcf.strict hrep2
      have hty2 : LiveE σ2.store ty := hty.ext hX2
      xcallKF2 hfv with ({ y with x := x2, σ := σ2, φ := φ2, a := (⟨y.a.d, ty, true⟩ : OA) } : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) OA)
        (frame := F3)
      case hxi => trivial
      case hxf => exact AfterOne.first _ _
      case hmem =>
        simp only [KAt, KnotWords, bKCells_eq]
        rw [← hBs]
        xent
      case h14 => exact hSs
      case h15 => exact hBs
      case hregs => exact ⟨h12, hrsi, ⟨fun _ => rfl, fun _ => rfl⟩, hty2⟩
      case hrep => exact hrep2
      case hn => show φ2 ≤ fuelTop; omega
      case htop => show φ2 ≤ fuelTop; omega
      case hlo => exact hslack
      case hneed => show y.lo.toNat + nfv + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslack hnfv; omega
      case hacc => exact hacc.of_geom hG2
      case hxacc => trivial
      case harea => exact harea96
      case hal => exact hal0
      case hdf => rfl
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
      case hret =>
        intro s3 v3 σ3' x3 φ3 hm3 hres3 hrep3' hgeo3 hext3' hφ3 hext3_pk'
        dsimp only at hm3 hres3 hrep3' hgeo3 hext3' hφ3 hext3_pk'
        obtain ⟨hr3, hl3'⟩ := hres3
        have hmod3 := armW_open (P := P) (L := L) (K := K) hf hview hm1 hm2 hu hs2 hrep2.1.wf2 hty2 hm3
        obtain ⟨hdlt, hext3, hnest3, kv, hfvv⟩ := openOK_opF2.opened1 hs2 hrep2.1.wf2 hty2 hm3
        obtain ⟨σ3, hσ3⟩ : ∃ σ3, putCtx σ3' (ctxAt y.a.d v3 σ2.store.ctx) = σ3 := ⟨_, rfl⟩
        have hrep3 : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x3 σ3 := hσ3 ▸ hcf.rep _ hrep3'
        have hl3 : LiveE σ3.store v3 := hσ3 ▸ hl3'
        have hul3 : LiveL σ3.store u := hσ3 ▸ LiveL_ext hext3' hul
        have hext3_pk : ConLecheX86.F2.Prove.F7.KPadsKept σ2.store σ3.store x2.img x3.img := hσ3 ▸ hext3_pk'
        rw [hσ3] at hmod3 hext3 hnest3 hfvv
        rw [hX2.ctx] at hmod3
        replace hr3 : s3.regs.rax.toBitVec.toNat = v3 := hr3
        have hv3 : v3 < 2 ^ 32 := hl3.lt32 hrep3.1.wf
        have hd32 : y.a.d < 2 ^ 32 := by omega
        have hG3 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x3 := hG2.trans hgeo3
        have hX3 : ExtC y.σ.store σ3.store := (ExtC.of_ext hX2).trans hext3
        have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.transC (.of_ext hX2) hext3 hX2_pk hext3_pk)
        have hl3e : x3.img.us.length = y.x.img.us.length := hG3.1.1
        have hBw3 : RdOK s.regs.r15.toBitVec (4 * x3.img.us.length) := accB hBw hG3
        simp only [KAt, KnotWords, bKCells_eq, sepConj_assoc]
        rw [← hBs]
        xrun hk
        have hview3 := hX3.viewE? hview
        have hw13 := word1_mkB hrep3.1.arena hview3
        have hc8 : BitVec.setWidth 64 (x2.img.us.getD (s2.regs.rax.toBitVec.toNat + 2) 0#32) = BitVec.ofNat 64 u := by
          apply ofNat_of_toNat
          rw [hr2]; exact sort_lo hwu hu32
        have hc16 : s3.regs.rax.toBitVec = BitVec.ofNat 64 v3 := ofNat_of_toNat hr3
        xcut (.count u v3 σ3 x3 φ3 s.regs.rax.toBitVec 1 b)
        · refine ⟨⟨hsp, ⟨by first | rfl | exact hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlim, harea, hslack, hφn,
            hφt, hd64, hi32⟩, hf, hd32, hview, hacc⟩, ⟨hrep3, hG3, hX3, by omega, hX3_pk⟩, hbx, rfl, ?_, ?_, ?_, hl3,
            ⟨?_, hnest3⟩, ?_, hu32, Nat.le_refl _, by omega, rfl, LiveE.extC hbl hX3⟩, by rw [hax, tag_mkB]⟩
          · show (BitVec.setWidth 64 (x3.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = b
            rw [hbx]; exact unit_val hw13.2 hb32
          · rw [hax, tag_mkB]
          · exact hmod3
          · intro v hv
            rw [List.mem_singleton] at hv
            rw [hv]; exact ⟨_, _, hfvv⟩
          · cases pi
            · simp only [SOK, Bool.false_eq_true, ↓reduceIte]; exact LiveE.extC hty hX3
            · simp only [SOK, ↓reduceIte]; exact hul3
        · simp only [CMem, KnotWords]
          rw [← hBs, ← hc8, ← hc16]
          xsep hm

theorem r_count {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (pi : Bool) (ty b : Handle)
    (u fv0 : Handle) (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) (w0 : BitVec 64) (cnt tc : Nat) :
    (cuts L W K P pw n y R ra t pi ty b).Region ((armC L W K pi P n).Outcome 0 y R ra t)
      (.count u fv0 σc xc φc w0 cnt tc) := by
  xenter hk
  obtain ⟨⟨hsp, ⟨hdf, hkept, h14, h15, h12, hent, hf, hd32, hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, hbx, hax, hcx, hdx,
    hmod, hfv0, hfvok, hsok, hu32, hc1, hcF, hwalk, htc⟩, hw0⟩ := hpre
  obtain ⟨hS, hB, hal, hlim, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent
  have hBs : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  obtain ⟨-, htc3, hlen, htcl, htc32⟩ := blive_facts hrep.1 htc
  have hBw : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := hBs ▸ (hacc.of_geom hG).1.2.1
  simp only [CMem, KnotWords]
  rw [← hBs]
  have hC : CPre L W K P n y t pi ty b u fv0 σc xc φc cnt tc s :=
    ⟨hsp, ⟨hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlim, harea, hslack, hφn, hφt, hd64, hi32⟩, hf, hd32, hview,
      hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, hbx, hax, hcx, hdx, hmod, hfv0, hfvok, hsok, hu32, hc1, hcF, hwalk, htc⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 htc
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := xc.img.us) (by xent) hBw (fun hUs => ?_)
  obtain ⟨rsg, asg⟩ := hUs.tag s.regs.rcx.toBitVec (by omega)
  obtain ⟨rs2, as2⟩ := hUs.unit s.regs.rcx.toBitVec 8 2 rfl (by omega)
  xrun hk
  ·
    rename_i hja
    have hgt : 64 < cnt := by simpa [BitVec.ult, hax] using hja
    xcut (.far u fv0 σc xc φc w0 cnt tc)
    · exact ⟨hC, hgt, hw0⟩
    · simp only [CMem, KnotWords]
      rw [← hBs]
      xsep hm
    · omega
  ·
    rename_i hja hne
    have hne' : ¬ tagOf (.e v) = armTag pi := by
      intro he
      exact ne_of_beq_false hne ((tag_cmp4 hrep.1.arena hv hcx hdx).2 he)
    xcut (.counted u fv0 σc xc φc w0 cnt tc)
    · exact hC.done (nest_kind_at hcF (by
        have : ¬ 64 < cnt := by
          intro hlt
          have : (64#64).ult s.regs.rax.toBitVec = true := by simpa [BitVec.ult, hax] using hlt
          rw [this] at hja; cases hja
        rw [peelFuel_val]; omega) hv (fun ty' b' he => by cases he; exact hne' (tag_mkB pi ty' b')))
    · simp only [CMem, KnotWords]
      rw [← hBs]
      xsep hm
    · omega
  ·
    rename_i hja heq
    have hle : cnt ≤ 64 := by
      have : ¬ 64 < cnt := by
        intro hlt
        have : (64#64).ult s.regs.rax.toBitVec = true := by simpa [BitVec.ult, hax] using hlt
        rw [this] at hja; cases hja
      omega
    obtain ⟨ty', b', hvb⟩ := mkB_of_tag ((tag_cmp4 hrep.1.arena hv hcx hdx).1 heq)
    rw [hvb] at hv
    obtain ⟨-, hb'l, hty't, hb't⟩ := kids_mkB hrep.1.wf2 hv
    have hw1 := word1_mkB hrep.1.arena hv
    xcut (.count u fv0 σc xc φc w0 (cnt + 1) b')
    · refine ⟨⟨hsp, ⟨hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlim, harea, hslack, hφn, hφt, hd64, hi32⟩, hf, hd32,
        hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, hbx, ?_, ?_, hdx, hmod.trans (under_congr (bind_same (nest_more_at (by rw [peelFuel_val]; omega) hv (end_near hle)))), hfv0, hfvok, hsok, hu32, by omega,
        by rw [peelFuel_val]; omega, ?_, hb'l⟩, hw0⟩
      · show (s.regs.rax.toBitVec + 1#64).toNat = cnt + 1
        simp only [BitVec.toNat_add, hax, BitVec.toNat_ofNat]
        omega
      · show (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)).toNat = b'
        rw [hcx]; exact unit_val hw1.2 (Nat.lt_trans hb't htc32)
      · rw [Nat.add_sub_cancel]
        have := Walk.snoc hwalk hv
        rwa [show cnt - 1 + 1 = cnt by omega] at this
    · simp only [CMem, KnotWords]
      rw [← hBs]
      xsep hm
    · omega

set_option maxHeartbeats 4000000 in
/-- `infer_body__bfar`: the count behind more than 64 binders; a closed rest with a kept type ends it. -/
theorem r_far {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (probeT : EnvV → Bool → Handle → RM (Option Handle)) (hpU : ∀ fe e h σ, probeT fe e h σ = probeU fe e .infer h σ)
    {ngt : Nat} (hngt : ngt + 512 ≤ cStackSlack)
    (htg : (ConLecheX86.F2.Prove.F7.Infer.Entry.typeGetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) probeT ngt).Meets 0 (Kraken.Labels.label! "kr_type_get"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (pi : Bool) (ty b : Handle)
    (u fv0 : Handle) (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) (w0 : BitVec 64) (cnt tc : Nat) :
    (cuts L W K P pw n y R ra t pi ty b).Region ((armC L W K pi P n).Outcome 0 y R ra t)
      (.far u fv0 σc xc φc w0 cnt tc) := by
  xenter hk
  obtain ⟨hC, h64, hw0⟩ := hpre
  obtain ⟨hsp, ⟨hdf, hkept, h14, h15, h12, hent, hf, hd32, hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, hbx, hax, hcx, hdx,
    hmod, hfv0, hfvok, hsok, hu32, hc1, hcF, hwalk, htc⟩ := id hC
  obtain ⟨hS, hB, hal, hlim, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent
  have hBs : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hSs : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  obtain ⟨-, htc3, hlen, htcl, htc32⟩ := blive_facts hrep.1 htc
  have hBw : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := hBs ▸ (hacc.of_geom hG).1.2.1
  have hlo88 : y.lo.toNat + 88 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  obtain ⟨hsr, hsw⟩ : StackAt 88 t.regs.rsp.toBitVec := harea.guard hlo88
  have hb88' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 88 := hsp
  rw [← hb88'] at hsr hsw
  have hb88 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 88 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea96 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 96) (by unfold cStackSlack at hslack; omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 htc
  have hsplit : ∀ q : BitVec 64, memRegion (q + 32#64) 24 = memRegion (q + 32#64) 8 ∗ (memRegion (q + 40#64) 8 ∗ memRegion (q + 48#64) 8) := fun q => by
    rw [show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide), show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
    simp only [BitVec.add_assoc]; rfl
  have hnext : ∀ {ty' b' : Handle}, σc.store.viewE? tc = some (mkB pi ty' b') → cnt ≤ 16777216 → nestEndH (probeU y.fe y.e .infer) tc cnt σc = .ok (false, σc) →
      ∀ (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat) (q : MachineData), StOC W y σc x' φ' → q.regs.rsp = s.regs.rsp → q.df = false → Kept t q →
      q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → q.regs.r12 = s.regs.r12 → q.regs.rbx = s.regs.rbx → q.regs.rax.toBitVec.toNat = cnt + 1 → q.regs.rcx.toBitVec.toNat = b' →
      q.regs.rdx.toBitVec.toNat = armTag pi → CPre L W K P n y t pi ty b u fv0 σc x' φ' (cnt + 1) b' q := by
    intro ty' b' hvb hle he x' φ' q hst e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    have hb'l := (kids_mkB hrep.1.wf2 hvb).2.1
    refine ⟨by rw [e1]; exact hsp, ⟨e2, e3, e4.trans h14, e5.trans h15, by rw [e6]; exact h12, ⟨hS, hB, hal, hlim, harea, hslack, hφn, hφt, hd64, hi32⟩, hf, hd32, hview, hacc⟩, hst,
      by rw [e7]; exact hbx, e8, e9, e10, hmod.trans (under_congr (bind_same (nest_more_at (by rw [peelFuel_val]; omega) hvb he))), hfv0, hfvok, hsok, hu32, by omega,
      by rw [peelFuel_val]; omega, ?_, hb'l⟩
    rw [Nat.add_sub_cancel]
    have := Walk.snoc hwalk hvb
    rwa [show cnt - 1 + 1 = cnt by omega] at this
  simp only [CMem, KnotWords]
  rw [← hBs]
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := xc.img.us) (by xent) hBw (fun hUs => ?_)
  obtain ⟨rsg, asg⟩ := hUs.tag s.regs.rcx.toBitVec (by omega)
  obtain ⟨rsr, asr⟩ := hUs.high s.regs.rcx.toBitVec (by omega)
  obtain ⟨rs2, as2⟩ := hUs.unit s.regs.rcx.toBitVec 8 2 rfl (by omega)
  xrun hk
  ·
    rename_i hja
    have hgt : 16777216 < cnt := by simpa [BitVec.ult, hax] using hja
    xcut (.counted u fv0 σc xc φc w0 cnt tc)
    · exact hC.done (by rw [show peelFuel + 1 - cnt = 0 by rw [peelFuel_val]; omega]; exact nest_out)
    · simp only [CMem, KnotWords]
      rw [← hBs]
      xsep hm
    · omega
  ·
    rename_i hja hne
    have hle : cnt ≤ 16777216 := far_le hax hja
    have hne' : ¬ tagOf (.e v) = armTag pi := fun he => ne_of_beq_false hne ((tag_cmp4 hrep.1.arena hv hcx hdx).2 he)
    xcut (.counted u fv0 σc xc φc w0 cnt tc)
    · exact hC.done (nest_kind_at hcF (by rw [peelFuel_val]; omega) hv (fun ty' b' he => by cases he; exact hne' (tag_mkB pi ty' b')))
    · simp only [CMem, KnotWords]
      rw [← hBs]
      xsep hm
    · omega
  ·
    rename_i hja heq hr
    have hle : cnt ≤ 16777216 := far_le hax hja
    obtain ⟨ty', b', hvb⟩ := mkB_of_tag ((tag_cmp4 hrep.1.arena hv hcx hdx).1 heq)
    rw [hcx] at hr
    have hlb := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_zero16 hrep.1 hv hr
    rw [hvb] at hv
    have hb't := (kids_mkB hrep.1.wf2 hv).2.2.2
    xcallK htg with ({ y with x := xc, σ := σc, φ := φc, a := tc } : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) Handle) (frame := F1)
    case hmem =>
      simp only [KAt, KnotWords, bKCells_eq]
      rw [← hBs]
      xent
    case h14 => exact hSs
    case h15 => exact hBs
    case hregs => exact ⟨zx32 hcx htc32, htc⟩
    case hrep => exact hrep
    case hn => show φc ≤ fuelTop; omega
    case htop => show φc ≤ fuelTop; omega
    case hlo => exact hslack
    case hneed => show y.lo.toNat + ngt + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslack hngt; omega
    case hacc => exact hacc.of_geom hG
    case hxacc => trivial
    case harea => exact harea96
    case hal => exact hal0
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
    case hret =>
      intro s1 o σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
      dsimp only at hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
      have hm1' : probeU y.fe y.e .infer tc σc = .ok (o, σ1) := (hpU _ _ _ _).symm.trans hm1
      obtain rfl : σ1 = σc := ConLecheX86.Link.probeU_read _ _ _ _ hm1'
      have hend := end_kept h64 hlb hm1'
      have hst1 : StOC W y σ1 x1 φ1 := ⟨hrep1, hG.trans hgeo1, hX, by omega, ConLecheX86.F2.Prove.F7.KPadsKept.transC hX (.of_ext hext1) hX_pk hpk1⟩
      have hw1 := word1_mkB hrep1.1.arena hv
      obtain ⟨-, htc3', -, -, -⟩ := blive_facts hrep1.1 htc
      have hBw1 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := accB hBw hgeo1
      simp only [KAt, KnotWords, bKCells_eq, sepConj_assoc]
      rw [← hBs]
      xrun hk
      ·
        rename_i hz
        cases o with
        | none => exact absurd (hres1 : s1.regs.rax.toBitVec.toNat = 0) (fun h0 => by
            have e : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq h0
            rw [e] at hz; exact absurd hz (by decide))
        | some r =>
        xcut (.counted u fv0 σ1 x1 φ1 w0 cnt tc)
        · refine CPre.done ?_ (by
            rw [show peelFuel + 1 - cnt = (peelFuel - cnt) + 1 by rw [peelFuel_val]; omega]; exact nest_end hv hend)
          exact hC.at hst1 rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl hax hcx hw0
        · simp only [CMem, KnotWords]
          rw [← hBs]
          rw [hsplit]
          xsep hm
        · omega
      ·
        rename_i hz
        have ho : o = none := by
          cases o with
          | none => rfl
          | some r =>
            obtain ⟨hrax, hrl⟩ := (hres1 : s1.regs.rax.toBitVec.toNat = r ∧ LiveE σ1.store r)
            replace hrax : s1.regs.rax.toBitVec.toNat = r := hrax
            exfalso
            obtain ⟨hr0, -, -, -, hr32⟩ := blive_facts hrep1.1 hrl
            have := congrArg BitVec.toNat hz
            rw [BitVec.toNat_setWidth, hrax] at this
            simp only [BitVec.toNat_ofNat] at this
            omega
        subst ho
        xrun hk
        xcut (.far u fv0 σ1 x1 φ1 w0 (cnt + 1) b')
        · refine ⟨hnext hv hle hend x1 φ1 _ hst1 rfl rfl hkept rfl rfl rfl rfl ?_ ?_ hw0, by omega, hw0⟩
          · show (s.regs.rax.toBitVec + 1#64).toNat = cnt + 1
            simp only [BitVec.toNat_add, hax, BitVec.toNat_ofNat]
            omega
          · show (BitVec.setWidth 64 (x1.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)).toNat = b'
            rw [hcx]; exact unit_val hw1.2 (Nat.lt_trans hb't htc32)
        · simp only [CMem, KnotWords]
          rw [← hBs]
          rw [hsplit]
          xsep hm
        · omega
  ·
    rename_i hja heq hr
    have hle : cnt ≤ 16777216 := far_le hax hja
    obtain ⟨ty', b', hvb⟩ := mkB_of_tag ((tag_cmp4 hrep.1.arena hv hcx hdx).1 heq)
    rw [hcx] at hr
    have hlb := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_ne_zero16 hrep.1 hv hr
    rw [hvb] at hv
    have hb't := (kids_mkB hrep.1.wf2 hv).2.2.2
    have hw1 := word1_mkB hrep.1.arena hv
    xcut (.far u fv0 σc xc φc w0 (cnt + 1) b')
    · refine ⟨hnext hv hle (end_open h64 hlb) xc φc _ ⟨hrep, hG, hX, hφ, hX_pk⟩ rfl hdf hkept rfl rfl rfl rfl ?_ ?_ hdx, by omega, hw0⟩
      · show (s.regs.rax.toBitVec + 1#64).toNat = cnt + 1
        simp only [BitVec.toNat_add, hax, BitVec.toNat_ofNat]
        omega
      · show (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)).toNat = b'
        rw [hcx]; exact unit_val hw1.2 (Nat.lt_trans hb't htc32)
    · simp only [CMem, KnotWords]
      rw [← hBs]
      xsep hm
    · omega

attribute [local irreducible] cOf in
set_option maxHeartbeats 1600000 in
theorem r_counted {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (pi : Bool) (ty b : Handle)
    (u fv0 : Handle) (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) (w0 : BitVec 64) (nm tc : Nat) :
    (cuts L W K P pw n y R ra t pi ty b).Region ((armC L W K pi P n).Outcome 0 y R ra t)
      (.counted u fv0 σc xc φc w0 nm tc) := by
  xenter hk
  obtain ⟨hsp, ⟨hdf, hkept, h14, h15, h12, hent, hf, hd32, hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, hbx, hax, hcx, hdx,
    hmod, hfv0, hfvok, hsok, hu32, hc1, hcF, hwalk, htc⟩ := hpre
  obtain ⟨hS, hB, hal, hlim, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent
  have hBs : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hSs : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have hlo88 : y.lo.toNat + 88 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  obtain ⟨hsr, hsw⟩ : StackAt 88 t.regs.rsp.toBitVec := harea.guard hlo88
  have hb88' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 88 := hsp
  rw [← hb88'] at hsr hsw
  have hSw : WrOK s.regs.r14.toBitVec 4096 := hSs ▸ (hacc.of_geom hG).1.1
  simp only [CMem, KnotWords, LimitCell]
  rw [← hBs, ← hSs]
  xstep 14
  · xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 (by first | rfl | exact hdf)
      hkept (bend_any hm (by xent))
  · xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 (by first | rfl | exact hdf)
      hkept (bend_any hm (by xent))
  rename_i hr1 hr2
  have hnmB : nm ≤ 16777217 := by rw [peelFuel_val] at hcF; omega
  have hc48 : 48 + 8 * nm ≤ cOf nm := by unfold cOf; omega
  have hcB : cOf nm ≤ 8 * nm + 63 := by unfold cOf; omega
  have hrcx : s.regs.rax.toBitVec * 8#64 + 63#64 &&& 18446744073709551600#64 = BitVec.ofNat 64 (cOf nm) := by
    apply BitVec.eq_of_toNat_eq
    rw [and_m16_toNat]
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hax, cOf]
    omega
  rw [hrcx] at hr2 ⊢
  have hb88 : s.regs.rsp.toBitVec.toNat + 88 = t.regs.rsp.toBitVec.toNat := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hroom1 : y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
    simpa [BitVec.ult] using hr1
  have hroom2 : y.lim.toNat + cOf nm ≤ s.regs.rsp.toBitVec.toNat := by
    have h2 := hr2
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat] at h2
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hcb : y.lo.toNat + cOf nm ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  have hlob : y.lo.toNat + (88 + cOf nm) ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hbr, hbw⟩ : StackAt (88 + cOf nm) t.regs.rsp.toBitVec := harea.guard hlob
  have hbase : t.regs.rsp.toBitVec - BitVec.ofNat 64 (88 + cOf nm) =
      s.regs.rsp.toBitVec - BitVec.ofNat 64 (cOf nm) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [hbase] at hbr hbw
  have hbbN : (s.regs.rsp.toBitVec - BitVec.ofNat 64 (cOf nm)).toNat = s.regs.rsp.toBitVec.toNat - cOf nm := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine bwpS_frame (F := ?fr1) (bframe_of_locals (ra := ra) (t := t) (w0 := w0) (x := BitVec.ofNat 64 u)
    (z := BitVec.ofNat 64 fv0) (w := pw) hsp) ?he1 ?_
  case he1 => xent
  refine bwpS_frame (F := ?fr2) (region_take (lo := y.lo) (r := s.regs.rsp.toBitVec) hcb) ?he2 ?_
  case he2 => xent
  refine bwpS_buf (F := ?fr3) (r := s.regs.rsp.toBitVec - BitVec.ofNat 64 (cOf nm)) hc1 hc48 (by omega) ?he3 ?_
  case he3 => xent
  intro v0 v1 v2 v3 v4 f0 s0 gf gs hgf hgs
  simp only [Buf, sepConj_assoc]
  have hviewc := hX.viewE? hview
  obtain ⟨-, hi3, hlen, hil, -⟩ := blive_facts hrep.1 (show LiveE σc.store y.a.i by rw [LiveE, hviewc]; rfl)
  have hBw : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := hBs ▸ (hacc.of_geom hG).1.2.1
  have hrspLt := s.regs.rsp.toBitVec.isLt
  have hm4 : s.regs.rax.toBitVec * 4#64 = BitVec.ofNat 64 (4 * nm) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, hax, BitVec.toNat_ofNat]
    omega
  generalize hq : s.regs.rsp.toBitVec - BitVec.ofNat 64 (cOf nm) = bb at hbbN hbr hbw ⊢
  xstep 4
  xstep 1
  xstep 1
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := xc.img.us) (by xent) hBw (fun hUs => ?_)
  obtain ⟨rs1, as1⟩ := hUs.unit s.regs.rbx.toBitVec 4 1 rfl (by omega)
  xstep 1
  xstep 1
  xstep 1
  rw [hm4]
  xstep 1
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := xc.img.us) (by xent) hBw (fun hUt => ?_)
  obtain ⟨rt2, at2⟩ := hUt.unit s.regs.rbx.toBitVec 8 2 rfl (by omega)
  xrun hk
  have hfv32 : fv0 < 2 ^ 32 := hfv0.lt32 hrep.1.wf
  obtain ⟨hty, hbl, htyi, hbi⟩ := kids_mkB hrep.1.wf2 hviewc
  have hty32 : ty < 2 ^ 32 := Nat.lt_trans htyi hi32
  have hb32 : b < 2 ^ 32 := Nat.lt_trans hbi hi32
  have hw1 := word1_mkB hrep.1.arena hviewc
  have hrdx := ofNat_of_toNat hdx
  have hrax := ofNat_of_toNat hax
  have hs0 : (if BitVec.setWidth 32 s.regs.rdx.toBitVec = 7#32 then BitVec.setWidth 32 (BitVec.ofNat 64 u)
      else xc.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32) =
      BitVec.ofNat 32 (if pi then u else ty) := by
    rw [hbx, show (0#32 : BitVec 32) = 0 from rfl, hw1.1, hrdx]
    cases pi
    · have hne : (BitVec.setWidth 32 (BitVec.ofNat 64 (armTag false)) = 7#32) = False := eq_false (by decide)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
    · have hpo : (BitVec.setWidth 32 (BitVec.ofNat 64 (armTag true)) = 7#32) = True := eq_true (by decide)
      simp only [hpo, ↓reduceIte]
      exact setWidth_ofNat32 hu32
  have ha52 : bb + 48#64 + BitVec.ofNat 64 (4 * 1) = bb + 52#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha4 : bb + 48#64 + BitVec.ofNat 64 (4 * nm) + BitVec.ofNat 64 (4 * 1) =
      bb + 48#64 + BitVec.ofNat 64 (4 * nm) + 4#64 := rfl
  xcut (.loop σc xc φc nm 1 b [fv0] [if pi then u else ty] gf gs v3 v4)
  · refine ⟨⟨?_, rfl, ?_⟩, ⟨by first | rfl | exact hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlim, harea, hslack,
      hφn, hφt, hd64, hi32⟩, hf, hd32, hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, ?_, rfl, ?_, rfl, rfl, ?_, ?_, ?_, hfvok,
      ?_, PeelEnd.of_walk hwalk htc, Nat.le_refl 1, hc1, hcF⟩
    · show bb.toNat + cOf nm + 88 = t.regs.rsp.toBitVec.toNat
      omega
    · show y.lim.toNat ≤ bb.toNat
      omega
    · show (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = b
      rw [hbx]; exact unit_val hw1.2 hb32
    · show armM L K pi P n y.a y.fe y.e y.σ =
        under y.σ.store.ctx (teleWH pi (K y.fe n y.e) y.a.d P (nm - 1) b 1 [fv0].toArray [if pi then u else ty].reverse) σc
      rw [List.reverse_singleton]
      exact hmod
    · exact hgf
    · exact hgs
    · intro v hv
      rw [List.mem_singleton] at hv
      rw [hv]; exact hfv0
    · intro v hv
      rw [List.mem_singleton] at hv
      rw [hv]; exact hsok
  · rw [hs0, setWidth_ofNat32 hfv32, hrdx, hrax] at hm
    simp only [LMem, KnotWords, LimitCell, List.map_cons, List.map_nil, words32_single, ha52, ha4]
    rw [← hBs, ← hSs]
    xsep hm

/-- **What the binder arm proves**: from `infer_body__binders` with the wanted type's cell `pw`, in the state the dispatch
leaves for the arm's node, every run reaches the arm's outcome. -/
def BindGoal (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (pi : Bool) (ty b : Handle) : Prop :=
  ∀ s, ArmPre W n y t (mkB pi ty b) s → ∀ m, m ⊨ EntMem W pw y R ra t →
    Runs (Kraken.Labels.label! "infer_body__binders") { s with dmem := m } ((armC L W K pi P n).Outcome 0 y R ra t)

end

end ConLecheX86.F2.Prove.F7.Infer.Body.Bind
