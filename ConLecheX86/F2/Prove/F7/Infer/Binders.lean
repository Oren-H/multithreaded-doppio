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

section
variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n) {nfv : Nat} (hnfv : nfv + 512 ≤ cStackSlack)
    (hfv : (mkFVarK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nfv).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (pi : Bool) (ty b : Handle) :
    (cuts W K n y R ra t pi ty b).Region ((bodyC W K n).Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hbx, h12, h13, hax, hent, hview, hrep, hacc⟩, hf⟩ := hpre
  obtain ⟨hS, hB, hal, hlim, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent
  have hBs : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hSs : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  refine bwpS_ent (P' := X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec y.x.img.us ∗ (BRest (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x ∗
    KnotWords y.S y.lim y.φ y.e ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗
    memRegion s.regs.rsp.toBitVec 56 ∗ (SFrame ra t ∗ R))) ?_ ?_
  · simp only [ArmMem, BFrame, SFrame, bKCells_eq]
    rw [hsp, hBs]
    xent
  have hBw : WrOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := hBs ▸ hacc.1.2.1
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
      have hBw2 : WrOK s.regs.r15.toBitVec (4 * x2.img.us.length) := accB hBw hG2
      have hl2e : x2.img.us.length = y.x.img.us.length := hG2.1.1
      have hX2 : y.σ.store.Ext σ2.store := hext1.trans hext2
      have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
      have hview2 := hX2.viewE? hview
      have hw1' := word1_mkB hrep2.1.arena hview2
      simp only [KAt, KnotWords, bKCells_eq, sepConj_assoc]
      rw [← hBs]
      xrun hk
      · xend
        exact ConLecheX86.F2.Prove.F7.rmC.out_end (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept
          (bend_any hm (by xent))
      rename_i htag
      rw [hr2, ← ix4_0 hr2 hv2] at htag
      obtain ⟨u, hu⟩ := sort_of_tag hrep2.1.arena hl2 hr2 hv2 htag
      have hul := sort_level hrep2.1.wf2 hu
      have hu32 : u < 2 ^ 32 := LiveL_lt32 hrep2.1.wf2 hul
      have hwu := word1_sort hrep2.1.arena hu
      have hrsi : (BitVec.setWidth 64 (x2.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat = ty := by
        rw [hbx]; exact unit_val hw1'.1 hty32
      xcallK hfv with ({ y with x := x2, σ := σ2, φ := φ2, a := (⟨y.a.d, ty⟩ : NH) } : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) NH)
        (frame := F3)
      case hmem =>
        simp only [KAt, KnotWords, bKCells_eq]
        rw [← hBs]
        xent
      case h14 => exact hSs
      case h15 => exact hBs
      case hregs => exact ⟨h12, hrsi, hty.ext hX2⟩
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
        intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        dsimp only at hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        obtain ⟨hr3, hl3⟩ := hres3
        replace hr3 : s3.regs.rax.toBitVec.toNat = v3 := hr3
        have hv3 : v3 < 2 ^ 32 := hl3.lt32 hrep3.1.wf
        have hd32 : y.a.d < 2 ^ 32 := mkE_fvar_lt hrep2.1.wf hm3
        have hG3 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x3 := hG2.trans hgeo3
        have hX3 : y.σ.store.Ext σ3.store := hX2.trans hext3
        have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)
        have hl3e : x3.img.us.length = y.x.img.us.length := hG3.1.1
        have hBw3 : WrOK s.regs.r15.toBitVec (4 * x3.img.us.length) := accB hBw hG3
        simp only [KAt, KnotWords, bKCells_eq, sepConj_assoc]
        rw [← hBs]
        xrun hk
        have hview3 := hX3.viewE? hview
        have hw13 := word1_mkB hrep3.1.arena hview3
        have hc8 : BitVec.setWidth 64 (x2.img.us.getD (s2.regs.rax.toBitVec.toNat + 2) 0#32) = BitVec.ofNat 64 u := by
          apply ofNat_of_toNat
          rw [hr2]; exact sort_lo hwu hu32
        have hfvv : σ3.store.viewE? v3 = some (.fvar y.a.d ty) := mkE_fvar_view hrep2.1.wf2 (hty.ext hX2) hm3
        have hc16 : s3.regs.rax.toBitVec = BitVec.ofNat 64 v3 := ofNat_of_toNat hr3
        xcut (.count u v3 σ3 x3 φ3 s.regs.rax.toBitVec 1 b)
        · refine ⟨hsp, ⟨by first | rfl | exact hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlim, harea, hslack, hφn,
            hφt, hd64, hi32⟩, hf, hd32, hview, hacc⟩, ⟨hrep3, hG3, hX3, by omega, hX3_pk⟩, hbx, rfl, ?_, ?_, ?_, hl3,
            ?_, ?_, hu32, Nat.le_refl _, by omega, rfl, hbl.ext hX3⟩
          · show (BitVec.setWidth 64 (x3.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = b
            rw [hbx]; exact unit_val hw13.2 hb32
          · rw [hax, tag_mkB]
          · rw [bodyM_false hf]
            exact open_run hview hm1 hm2 hu hm3
          · intro v hv
            rw [List.mem_singleton] at hv
            rw [hv]; exact ⟨_, _, hfvv⟩
          · cases pi
            · simp only [SOK, Bool.false_eq_true, ↓reduceIte]; exact hty.ext hX3
            · simp only [SOK, ↓reduceIte]; exact LiveL_ext hext3 hul
        · simp only [CMem, KnotWords]
          rw [← hBs, ← hc8, ← hc16]
          xsep hm

theorem r_count {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (pi : Bool) (ty b : Handle)
    (u fv0 : Handle) (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) (w0 : BitVec 64) (cnt tc : Nat) :
    (cuts W K n y R ra t pi ty b).Region ((bodyC W K n).Outcome 0 y R ra t)
      (.count u fv0 σc xc φc w0 cnt tc) := by
  xenter hk
  obtain ⟨hsp, ⟨hdf, hkept, h14, h15, h12, hent, hf, hd32, hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, hbx, hax, hcx, hdx,
    hmod, hfv0, hfvok, hsok, hu32, hc1, hcF, hwalk, htc⟩ := hpre
  obtain ⟨hS, hB, hal, hlim, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent
  have hBs : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  obtain ⟨-, htc3, hlen, htcl, htc32⟩ := blive_facts hrep.1 htc
  have hBw : WrOK s.regs.r15.toBitVec (4 * xc.img.us.length) := hBs ▸ (hacc.of_geom hG).1.2.1
  simp only [CMem, KnotWords]
  rw [← hBs]
  have hC : CPre W K n y t pi ty b u fv0 σc xc φc cnt tc s :=
    ⟨hsp, ⟨hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlim, harea, hslack, hφn, hφt, hd64, hi32⟩, hf, hd32, hview,
      hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, hbx, hax, hcx, hdx, hmod, hfv0, hfvok, hsok, hu32, hc1, hcF, hwalk, htc⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 htc
  xrun hk
  ·
    rename_i hja
    have hgt : 16777216 < cnt := by simpa [BitVec.ult, hax] using hja
    xcut (.counted u fv0 σc xc φc w0 cnt tc)
    · exact ⟨hC, htc, Or.inl (by rw [peelFuel_val]; rw [peelFuel_val] at hcF; omega)⟩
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
    · exact ⟨hC, htc, Or.inr (fun ty' b' he => by rw [hv] at he; cases he; exact hne' (tag_mkB pi ty' b'))⟩
    · simp only [CMem, KnotWords]
      rw [← hBs]
      xsep hm
    · omega
  ·
    rename_i hja heq
    have hle : cnt ≤ 16777216 := by
      have : ¬ 16777216 < cnt := by
        intro hlt
        have : (16777216#64).ult s.regs.rax.toBitVec = true := by simpa [BitVec.ult, hax] using hlt
        rw [this] at hja; cases hja
      omega
    obtain ⟨ty', b', hvb⟩ := mkB_of_tag ((tag_cmp4 hrep.1.arena hv hcx hdx).1 heq)
    rw [hvb] at hv
    obtain ⟨-, hb'l, hty't, hb't⟩ := kids_mkB hrep.1.wf2 hv
    have hw1 := word1_mkB hrep.1.arena hv
    xcut (.count u fv0 σc xc φc w0 (cnt + 1) b')
    · refine ⟨hsp, ⟨hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlim, harea, hslack, hφn, hφt, hd64, hi32⟩, hf, hd32,
        hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, hbx, ?_, ?_, hdx, hmod, hfv0, hfvok, hsok, hu32, by omega,
        by rw [peelFuel_val]; omega, ?_, hb'l⟩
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

attribute [local irreducible] cOf in
theorem r_counted {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (pi : Bool) (ty b : Handle)
    (u fv0 : Handle) (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) (w0 : BitVec 64) (nm tc : Nat) :
    (cuts W K n y R ra t pi ty b).Region ((bodyC W K n).Outcome 0 y R ra t)
      (.counted u fv0 σc xc φc w0 nm tc) := by
  xenter hk
  obtain ⟨⟨hsp, ⟨hdf, hkept, h14, h15, h12, hent, hf, hd32, hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, hbx, hax, hcx, hdx,
    hmod, hfv0, hfvok, hsok, hu32, hc1, hcF, hwalk, htc⟩, hstop⟩ := hpre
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
  xstep 30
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
    (z := BitVec.ofNat 64 fv0) hsp) ?he1 ?_
  case he1 => xent
  refine bwpS_frame (F := ?fr2) (region_take (lo := y.lo) (r := s.regs.rsp.toBitVec) hcb) ?he2 ?_
  case he2 => xent
  refine bwpS_buf (F := ?fr3) (r := s.regs.rsp.toBitVec - BitVec.ofNat 64 (cOf nm)) hc1 hc48 (by omega) ?he3 ?_
  case he3 => xent
  intro v0 v1 v2 v3 v4 f0 s0 gf gs hgf hgs
  simp only [Buf, sepConj_assoc]
  have hviewc := hX.viewE? hview
  obtain ⟨-, hi3, hlen, hil, -⟩ := blive_facts hrep.1 (show LiveE σc.store y.a.i by rw [LiveE, hviewc]; rfl)
  have hBw : WrOK s.regs.r15.toBitVec (4 * xc.img.us.length) := hBs ▸ (hacc.of_geom hG).1.2.1
  have hrspLt := s.regs.rsp.toBitVec.isLt
  have hm4 : s.regs.rax.toBitVec * 4#64 = BitVec.ofNat 64 (4 * nm) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, hax, BitVec.toNat_ofNat]
    omega
  generalize hq : s.regs.rsp.toBitVec - BitVec.ofNat 64 (cOf nm) = bb at hbbN hbr hbw ⊢
  xstep 4
  xstep 1
  xstep 1
  xstep 1
  xstep 1
  rw [hm4]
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
      ?_, PeelEnd.of_walk hwalk hstop, Nat.le_refl 1, hc1, hcF⟩
    · show bb.toNat + cOf nm + 88 = t.regs.rsp.toBitVec.toNat
      omega
    · show y.lim.toNat ≤ bb.toNat
      omega
    · show (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = b
      rw [hbx]; exact unit_val hw1.2 hb32
    · show bodyM K n y.a y.fe y.e y.σ =
        teleH pi (K y.fe n y.e) y.a.d (peelFuel - (1 - 1)) b 1 [fv0].toArray [if pi then u else ty].reverse σc
      rw [Nat.sub_self, Nat.sub_zero, List.reverse_singleton]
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

theorem binders_goal {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n) {nfv : Nat} (hnfv : nfv + 512 ≤ cStackSlack)
    (hfv : (mkFVarK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nfv).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hloop : ∀ (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (pi : Bool)
      (ty b : Handle) (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm p tp : Nat) (fvs ss : List Handle)
      (gf gs : List (BitVec 32)) (w24 w16 : BitVec 64),
      (cuts W K n y R ra t pi ty b).Region ((bodyC W K n).Outcome 0 y R ra t)
        (.loop σc xc φc nm p tp fvs ss gf gs w24 w16))
    (hleaf : ∀ (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (pi : Bool)
      (ty b : Handle) (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm tp : Nat) (fvs ss : List Handle)
      (w24 w16 : BitVec 64),
      (cuts W K n y R ra t pi ty b).Region ((bodyC W K n).Outcome 0 y R ra t)
        (.leaf σc xc φc nm tp fvs ss w24 w16))
    (hlout : ∀ (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (pi : Bool)
      (ty b : Handle) (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm J cur : Nat) (fvs ss : List Handle)
      (w24 w16 : BitVec 64),
      (cuts W K n y R ra t pi ty b).Region ((bodyC W K n).Outcome 0 y R ra t)
        (.lout σc xc φc nm J cur fvs ss w24 w16))
    (hpout : ∀ (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (pi : Bool)
      (ty b : Handle) (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm J cur : Nat) (fvs ss : List Handle)
      (w24 w16 : BitVec 64),
      (cuts W K n y R ra t pi ty b).Region ((bodyC W K n).Outcome 0 y R ra t)
        (.pout σc xc φc nm J cur fvs ss w24 w16))
    (hdone : ∀ (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (pi : Bool)
      (ty b : Handle), RetGoal W K n y R ra t →
      ∀ (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm v : Nat) (fw sw : List (BitVec 32))
        (w24 w16 : BitVec 64),
      (cuts W K n y R ra t pi ty b).Region ((bodyC W K n).Outcome 0 y R ra t)
        (.done σc xc φc nm v fw sw w24 w16))
    (hret : ∀ (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData),
      RetGoal W K n y R ra t) :
    ∀ (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE),
      y.a.f = false → (∃ ty b, v = .forallE ty b ∨ v = .lam ty b) →
        ArmGoal W K "infer_body__binders" n y R ra t v := by
  intro y R ra t v hf hv s hpre m hm
  obtain ⟨pi, ty, b, rfl⟩ := mkB_of_arm hv
  have hall : ∀ i, (cuts W K n y R ra t pi ty b).Region ((bodyC W K n).Outcome 0 y R ra t) i := by
    intro i
    cases i with
    | entry => exact r_entry W K hk n hKM hnfv hfv y R ra t pi ty b
    | count u fv0 σc xc φc w0 cnt tc => exact r_count W K hk n y R ra t pi ty b u fv0 σc xc φc w0 cnt tc
    | counted u fv0 σc xc φc w0 nm tc => exact r_counted W K hk n y R ra t pi ty b u fv0 σc xc φc w0 nm tc
    | loop σc xc φc nm p tp fvs ss gf gs w24 w16 =>
      exact hloop y R ra t pi ty b σc xc φc nm p tp fvs ss gf gs w24 w16
    | leaf σc xc φc nm tp fvs ss w24 w16 => exact hleaf y R ra t pi ty b σc xc φc nm tp fvs ss w24 w16
    | lout σc xc φc nm J cur fvs ss w24 w16 => exact hlout y R ra t pi ty b σc xc φc nm J cur fvs ss w24 w16
    | pout σc xc φc nm J cur fvs ss w24 w16 => exact hpout y R ra t pi ty b σc xc φc nm J cur fvs ss w24 w16
    | done σc xc φc nm v fw sw w24 w16 =>
      exact hdone y R ra t pi ty b (hret y R ra t) σc xc φc nm v fw sw w24 w16
  exact (cuts W K n y R ra t pi ty b).runs_label hall .entry rfl (s := { s with dmem := m }) ⟨hpre, hf⟩ hm

end

end ConLecheX86.F2.Prove.F7.Infer.Body.Bind
