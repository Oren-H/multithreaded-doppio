import ConLecheX86.F2.Prove.F11.G2.SumCtorSeg
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G2.SumCtorS2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G2.SumCtor
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2

open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Leaf
open ConLecheX86.Prove.F11.G2.SumCtor (b0 b1 b2 b4 b5 b6 sms sc St zx wpS_ent' roAcc_rd ro_agree free8 am_get_bind am_bind_ok am_bind_inv am_pure_inv am_unwrap viewApp_eq viewFVarTy_eq etag tagOf_eq tagOf_none getAppFn_ro getAppArgs_ro fvarTypeD_fvar structDomsB_ok seg2_code seg2_node_of_decodeLs seg2_at16)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

section S2

variable [XHost] (T : TierI)

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ anyHeap ∗ (A₁ ∗ (… ∗ R))`, by forward steps only. -/
local syntax "seg2_xdrop " ident : tactic
macro_rules
  | `(tactic| seg2_xdrop $h) =>
    `(tactic| ((repeat (replace $h := ConLecheX86.Prove.F7.any_absorb $h)); exact $h))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem seg2_pf {kk : Nat} (hk : XInfixAt code kk) (nd : Nat)
    (hpl : (paramLevelsG T nd).Meets 0 (Kraken.Labels.label! "ib_param_levels"))
    (hmc : (mkConstK T nd).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (hsl : (spineLenK T nd).Meets 0 (Kraken.Labels.label! "spine_len"))
    (a : IArgs T SumA) (R : SepProp) (ra : Int64) (t : MachineData)
    (hs3 : ∀ (s : MachineData) (g : SG T), P3 T nd a t s g →
      wpS (b0.drop 74) (SegQ T nd kk a R ra t) (SegE T nd a R ra t) s (SepProp.Satisfies (M3 T a R ra t s g)))
    (s : MachineData) (g : SG T) (hp : P2 T nd a t s g) :
    wpS (b0.drop 60) (SegQ T nd kk a R ra t) (SegE T nd a R ra t) s (SepProp.Satisfies (M2 T a R ra t s g)) := by
  obtain ⟨hbase, hmod, hcqL, hcqLive, hxqL, hxq2, hxqF, hb1, hb2, hb3, hbnd⟩ := hp
  obtain ⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hinH, hsh,
    hinE, hel, hname, htype, hnidx, hinC, hcl, hcname, hctype, hnF, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom,
    henvS⟩ :=
    id hbase
  obtain ⟨-, -, ⟨⟨-, -, hlive⟩, hi, hj, -, -⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, -, ⟨hRacc, -⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (96 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs88 : s.regs.rsp.toBitVec.toNat + 88 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 88) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - 88#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 88) (by lia)
  rw [hts] at hsr hsw
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 96) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hS14 : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
  have hB15 : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
  obtain ⟨hhl, -, hNP, -, -, hLps, -⟩ := id hsh
  have hinH' : InRO a.a.R s.regs.rbx.toBitVec g.hdr := by rw [hrbx]; exact hinH
  have hinE' : InRO a.a.R s.regs.rbp.toBitVec g.e := by rw [hrbp]; exact hinE
  have hrh : RdOK s.regs.rbx.toBitVec (8 * g.hdr.length) := roAcc_rd hRacc hinH'
  have hre : RdOK s.regs.rbp.toBitVec (8 * g.e.length) := roAcc_rd hRacc hinE'
  rw [seg2_code]
  simp only [List.cons_append, List.nil_append]
  delta M2 SegMem
  refine wpS_ent' (P' := ((s.regs.rbx.toBitVec ↦₆₄ᵣ* g.hdr) ∗ (s.regs.rbp.toBitVec ↦₆₄ᵣ* g.e)) ∗
    (((s.regs.rsp.toBitVec + 88#64) ↦₆₄ ra.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 80#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.r13.toBitVec) ∗ free8 s 48#64 ∗ free8 s 40#64 ∗
    ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 g.xq.2) ∗ free8 s 24#64 ∗
    ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ g.xqL) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ g.cqL) ∗
    (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 (a.a.isProp.toNat + 2 * a.a.p.large.toNat)) ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
    ROCells a.a.R ∗ a.a.b.cells ∗ Room2 T a g ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)) ?_ ?_
  · have hT : ROCells a.a.R ⊢ ROCells a.a.R ∗ ((s.regs.rbx.toBitVec ↦₆₄ᵣ* g.hdr) ∗
        (s.regs.rbp.toBitVec ↦₆₄ᵣ* g.e)) :=
      SepProp.entails_trans (ro_take hinH') (SepProp.entails_trans (sepConj_mono_left (ro_take hinE')) (by xent))
    refine SepProp.entails_trans (seg2_at16 hT) ?_
    xent
  have hφa : g.φ ≤ fuelTop := Nat.le_trans hφ hφt
  have hmI : sms a.a ∈ a.a.p.members := by
    show a.a.p.members.getD a.a.i default ∈ _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have hnmLive : LiveNm g.σ.store (sms a.a).cvT.name := ((hlive.1 _ hmI).1.2.1).ext hext
  have hlpsLive : ∀ n ∈ a.a.p.lps, LiveNm g.σ.store n := fun n hn => LiveNm.ext hext (hlive.2.2 n hn)
  xrun hk
  xcallK hpl with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim,
      ⟨a.a.R, g.hdr.getD 4 0#64, a.a.p.lps⟩⟩ : KArgs T.V PLvA) (frame := F1)
  case hmem =>
    delta ConLecheX86.F2.Prove.F7.KAt
    dsimp only
    xent
  case h14 => exact hS14
  case h15 => exact hB15
  case hregs => exact ⟨rfl, hLps, hlpsLive⟩
  case hrep => exact hrep
  case hn => exact hφa
  case htop => exact hφa
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hka
  case hxacc => exact hRacc
  case harea => exact harea'
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ibXC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · seg2_xdrop hm'
  case hret =>
    intro s1 v1 σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hM1' : @paramLevelsMkF2 RState T.I a.a.p.lps g.σ = .ok (v1, σ1) := hM1
    have hres1' : s1.regs.rax.toBitVec.toNat = v1 ∧ LiveLs σ1.store v1 := hres1
    have hext1' : g.σ.store.Ext σ1.store := hext1
    have hext1'_pk := hext1_pk
    have hφ1' : φ1 ≤ g.φ := hφ1
    have hwf1 : σ1.store.WF := hrep1.1.wf
    have hv1 : v1 < 2 ^ 32 := by
      obtain ⟨us, hus⟩ := seg2_node_of_decodeLs hres1'.2
      exact (handle_bounds hwf1 hus).2
    delta ConLecheX86.F2.Prove.F7.KAt
    dsimp only
    xrun hk
    xcallK hmc with (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim,
        ⟨(sms a.a).cvT.name, v1⟩⟩ : KArgs T.V NuArgs) (frame := F2)
    case hmem =>
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      xent
    case h14 => exact hS14
    case h15 => exact hB15
    case hregs =>
      refine ⟨?_, ?_, hnmLive.ext hext1', hres1'.2⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.e.getD 0 0#64))).toNat = _
        rw [zx]; exact hname
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = v1
        rw [zx, BitVec.toNat_setWidth, hres1'.1]; exact Nat.mod_eq_of_lt hv1
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hφ1' hφa
    case htop => exact Nat.le_trans hφ1' hφa
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ibXC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · seg2_xdrop hm'
    case hret =>
      intro s2 v2 σ2 x2 φ2 hM2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      have hM2' : @internConstEF2 RState T.I (sms a.a).cvT.name v1 σ1 = .ok (v2, σ2) := hM2
      have hres2' : s2.regs.rax.toBitVec.toNat = v2 ∧ LiveE σ2.store v2 := hres2
      have hext2' : σ1.store.Ext σ2.store := hext2
      have hext2'_pk := hext2_pk
      have hφ2' : φ2 ≤ φ1 := hφ2
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      xrun hk
      have hwf : g.σ.store.WF := hrep.1.wf
      have hxq32 : g.xq.2 < 2 ^ 32 := ConLecheX86.Prove.F7.LiveE.lt32 hwf hxq2
      xcallK hsl with (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim, ⟨g.xq.2⟩⟩ : KArgs T.V E1) (frame := F3)
      case hmem =>
        delta ConLecheX86.F2.Prove.F7.KAt
        dsimp only
        xent
      case h14 => exact hS14
      case h15 => exact hB15
      case hregs =>
        refine ⟨?_, (hxq2.ext hext1').ext hext2'⟩
        show (BitVec.ofNat 64 g.xq.2).toNat = g.xq.2
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (Nat.lt_trans hxq32 (by decide))
      case hrep => exact hrep2
      case hn => exact Nat.le_trans hφ2' (Nat.le_trans hφ1' hφa)
      case htop => exact Nat.le_trans hφ2' (Nat.le_trans hφ1' hφa)
      case hlo => exact hlim
      case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact ConLecheX86.F2.Prove.F7.KAcc.of_geom (ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1) hgeo2
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ibXC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · seg2_xdrop hm'
      case hret =>
        intro s3 v3 σ3 x3 φ3 hM3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        delta ConLecheX86.F2.Prove.F7.KAt
        dsimp only
        have hM3' : (@getAppFn RState T.I coreWalkFuel g.xq.2 >>= fun h =>
            (@getAppArgs RState T.I coreWalkFuel g.xq.2 >>= fun as => pure (as.length, h))) σ2 = .ok (v3, σ3) := hM3
        have hres3' : s3.regs.rax.toBitVec.toNat = v3.1 ∧ s3.regs.rdx.toBitVec.toNat = v3.2 ∧
            LiveE σ3.store v3.2 := hres3
        have hext3' : σ2.store.Ext σ3.store := hext3
        have hext3'_pk := hext3_pk
        have hφ3' : φ3 ≤ φ2 := hφ3
        have hgeo1' : KGeom T.V g.x x1 := hgeo1
        have hgeo2' : KGeom T.V x1 x2 := hgeo2
        have hgeo3' : KGeom T.V x2 x3 := hgeo3
        have hrep3' : KRep T.V a.fe x3 σ3 := hrep3
        have hwf2 : σ2.store.WF := hrep2.1.wf
        obtain ⟨hh, s31, hf, hrest⟩ := am_bind_inv hM3'
        obtain ⟨as, s32, hgA, hp3⟩ := am_bind_inv hrest
        obtain ⟨hv3, hσ3⟩ := am_pure_inv hp3
        have hs31 : s31 = σ2 := @getAppFn_ro RState T.I _ _ _ _ _ hf
        subst s31
        obtain ⟨hs32, hasLive0⟩ := @getAppArgs_ro RState T.I _ _ _ _ _ (by rw [T.store_eq]; exact hwf2) hgA
        have hasLive : ∀ h ∈ as, LiveE σ2.store h := fun h hh' => by
          have := hasLive0 h hh'; rwa [T.store_eq] at this
        subst s32
        subst σ3
        subst v3
        replace hres3' : s3.regs.rax.toBitVec.toNat = as.length ∧ s3.regs.rdx.toBitVec.toNat = hh ∧
            LiveE σ2.store hh := hres3'
        try delta ConLecheX86.F2.Prove.F7.KAt
        try dsimp only
        xrun hk
        case h.hf.h.h.h.hf =>
          rename_i hhead hcount
          have hext12 : g.σ.store.Ext σ2.store := ConLecheX86.Model.Store.Ext.trans hext1' hext2'
          have hext12_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1' hext2' hext1'_pk hext2'_pk)
          have hv2 : v2 < 2 ^ 32 := ConLecheX86.Prove.F7.LiveE.lt32 hwf2 hres2'.2
          have hh32 : hh < 2 ^ 32 := ConLecheX86.Prove.F7.LiveE.lt32 hwf2 hres3'.2.2
          have hax2 : s2.regs.rax.toBitVec = BitVec.ofNat 64 v2 := by
            apply BitVec.eq_of_toNat_eq; rw [hres2'.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hv2 (by decide))]
          have hhd : hh = v2 := by
            have e := congrArg BitVec.toNat hhead
            simp only [BitVec.toNat_setWidth] at e
            rw [hres3'.2.1, hres2'.1, Nat.mod_eq_of_lt hh32, Nat.mod_eq_of_lt hv2] at e
            exact e
          subst hhd
          have hNP32 : a.a.p.nP < 2 ^ 32 := by rw [← hNP]; exact BitVec.isLt _
          have hNI32 : (sms a.a).nIdx < 2 ^ 32 := by rw [← hnidx]; exact BitVec.isLt _
          have hlen : as.length = a.a.p.nP + (sms a.a).nIdx := by
            have e := congrArg BitVec.toNat hcount
            have e1 : (BitVec.setWidth 32 (g.e.getD 1 0#64 >>> 32)).toNat = (sms a.a).nIdx := hnidx
            rw [BitVec.toNat_add, zx, e1, hr13, hres3'.1] at e
            rw [e]; lia
          have hG : ROCells a.a.R ∗ ((s.regs.rbx.toBitVec ↦₆₄ᵣ* g.hdr) ∗ (s.regs.rbp.toBitVec ↦₆₄ᵣ* g.e)) ⊢
              ROCells a.a.R :=
            SepProp.entails_trans (by xent) (SepProp.entails_trans (sepConj_mono_left (ro_give hinH'))
              (ro_give hinE'))
          rw [hax2]
          refine wpS_ent' (SepProp.entails_trans ?e1 (SepProp.entails_trans
            (sepConj_mono_left (Q := ?F) hG) ?e2))
            (hs3 _ ⟨g.hdr, g.e, g.cw, g.cq, g.cqL, g.xq, g.xqL, hh, as, σ2, x3, φ3, g.rt⟩ ?hp3)
          case e1 => xent
          case e2 =>
            delta M3 SegMem Room2 free8
            dsimp only
            xent
          case hp3 =>
            obtain ⟨σa, σb, σc, σd, σe, ds, cbody, tq, hm1, hm2, hm3, hm4, hm5, hm6, hm7⟩ := hmod
            refine ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal,
              hinH, hsh, hinE, hel, hname, htype, hnidx, hinC, hcl, hcname, hctype, hnF, hrep3',
              IGeom.trans T (IGeom.trans T (IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1')) (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo2'))
                (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo3'),
              ConLecheX86.F2.Prove.F7.KAcc.of_geom (ConLecheX86.F2.Prove.F7.KAcc.of_geom (ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1') hgeo2') hgeo3',
              ConLecheX86.Model.Store.Ext.trans hext hext12, Nat.le_trans hφ3' (Nat.le_trans hφ2' (Nat.le_trans hφ1' hφ)), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext12 hext_pk
                (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext12 hext3' hext12_pk hext3'_pk)), hrt,
              hroom, hgeo3'.2.2.1.trans (hgeo2'.2.2.1.trans (hgeo1'.2.2.1.trans henvS))⟩,
              ⟨σa, σb, σc, σd, σe, g.σ, σ1, ds, cbody, tq, v1, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hM1', hM2', hf,
                hgA, hlen, hcqL, hxqL, hbnd⟩,
              ?_, fun f hf' => (hcqLive f hf').ext hext12, hasLive, hxq2.ext hext12, fun f hf' => ?_, hb1, hb2, hb3⟩
            · first | rfl | exact hdf
            · show s3.regs.rax.toBitVec.toNat = _
              rw [hres3'.1]; exact hlen
            · obtain ⟨i, ty, hv, hl⟩ := hxqF f hf'
              exact ⟨i, ty, hext12.viewE? hv, hl.ext hext12⟩
        all_goals
          xend
          exact ibXC.out_end T GiveUp.decline h14 h15 (by first | rfl | exact hdf) hkept
            (by replace hm := ConLecheX86.Prove.F7.any_frame hm; seg2_xdrop hm)

end S2

end ConLecheX86.F2.Prove.F11.G2.SumCtor
