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
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.Prove.F11.G2.SumCtorS3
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
open ConLecheX86.Prove.F11.G2.SumCtor (b0 b1 b2 b4 b5 b6 sms sc St zx wpS_ent' roAcc_rd ro_agree free8 am_get_bind am_bind_ok am_bind_inv am_pure_inv am_unwrap viewApp_eq viewFVarTy_eq etag tagOf_eq tagOf_none getAppFn_ro getAppArgs_ro fvarTypeD_fvar structDomsB_ok seg3_split seg3_take seg3_give seg3_pure_front)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

section S3

variable [XHost] (T : TierI)

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ anyHeap ∗ (A₁ ∗ (A₂ ∗ (… ∗ R)))`, by forward steps only. -/
local syntax "seg3_xdrop " ident : tactic
macro_rules
  | `(tactic| seg3_xdrop $h) =>
    `(tactic| ((repeat (replace $h := ConLecheX86.Prove.F7.any_absorb $h)); exact $h))

set_option maxHeartbeats 4000000 in
theorem seg3_pf {kk : Nat} (hk : XInfixAt code kk) (nd : Nat)
    (hal : (allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsf : (spineFillG T nd).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (a : IArgs T SumA) (R : SepProp) (ra : Int64) (t : MachineData)
    (s : MachineData) (g : SG T) (hp : P3 T nd a t s g) :
    wpS (b0.drop 74) (SegQ T nd kk a R ra t) (SegE T nd a R ra t) s (SepProp.Satisfies (M3 T a R ra t s g)) := by
  obtain ⟨hb, hpm, hrax, hcqL, hxaL, hxq2, hxqF, hr1, hr2, hr3⟩ := hp
  obtain ⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hinH, hsh,
    hinE, hel, hname, htype, hnidx, hinC, hcl, hcname, hctype, hnF, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom,
    henvS⟩ := id hb
  obtain ⟨-, hra, ⟨hRacc, -⟩, harea⟩ := id hacc
  obtain ⟨-, -, -, -, hφt, hlim, hneed, -⟩ := id hargs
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
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hgaa, hlx, hlc, -⟩ := id hpm
  obtain ⟨hhl, -, hNP, -⟩ := id hsh
  have hNP32 : a.a.p.nP < 2 ^ 32 := by rw [← hNP]; exact BitVec.isLt _
  have hNI32 : (sms a.a).nIdx < 2 ^ 32 := by rw [← hnidx]; exact BitVec.isLt _
  have hinE' : InRO a.a.R s.regs.rbp.toBitVec g.e := by rw [hrbp]; exact hinE
  have hrE : RdOK s.regs.rbp.toBitVec (8 * g.e.length) := roAcc_rd hRacc hinE'
  have hel4 : 4 < g.e.length := by rw [hel]; decide
  delta SegQ SegE
  conv => arg 1; unfold b0; simp only [List.drop_succ_cons, List.drop_zero]
  delta M3 SegMem Room2
  refine seg3_take hinE' (by xent) ?_
  xrun hk
  have hn4 : 4 * (a.a.p.nP + (sms a.a).nIdx) < 2 ^ 64 := by lia
  refine F2.Prove.F11.wpS_callIE _ (F := ?F1) (by xtgt) hal (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
      ⟨4 * (a.a.p.nP + (sms a.a).nIdx)⟩⟩ : IArgs T AlA)
    ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc
    ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    simp only [IAt]
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    show (s.regs.rax.toBitVec * 4#64).toNat = _
    rw [BitVec.toNat_mul, hrax]
    simp only [BitVec.toNat_ofNat]
    lia
  case hxargs => trivial
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra.mono hrt hroom.le2
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ibXC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · seg3_xdrop hm'
  case hret =>
    intro s1 v1 σ1 x1 φ1 rt1 hm1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hkeep
    have hσ1 : σ1 = g.σ := by
      first
        | (cases hm1; rfl)
        | (have h' : (Except.ok ((), g.σ) : Except Stop (Unit × RState)) = .ok (v1, σ1) := hm1
           cases h'; rfl)
    subst hσ1
    simp only [IAt, emp_sepConj, sepConj_assoc, sepConj_pure_left_comm]
    refine seg3_pure_front ?_
    rintro ⟨hax1, hrt1e⟩
    have hax1' : s1.regs.rax.toBitVec = g.rt := hax1
    have hrt1e' : rt1.toNat = g.rt.toNat + round8 (4 * (a.a.p.nP + (sms a.a).nIdx)) := hrt1e
    have hk4 : 4 * (a.a.p.nP + (sms a.a).nIdx) ≤ round8 (4 * (a.a.p.nP + (sms a.a).nIdx)) := by
      unfold round8; lia
    rw [seg3_split (r := rt1) hrt1e hk4]
    xrun hk
    have hwf : g.σ.store.WF := hrep.1.wf
    have hxq32 : g.xq.2 < 2 ^ 32 := ConLecheX86.Prove.F7.LiveE.lt32 hwf hxq2
    have hwr : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hra.2.2.2
    have hrl1 : rt1.toNat ≤ a.rl.toNat := hroom1.le2
    have hiacc : WrOK g.rt (4 * g.xargs.length) := by
      have := hwr.sub (g.rt.toNat - a.rt.toNat) (4 * g.xargs.length) (by
        rw [hlx]; unfold round8 at hrt1e'; lia)
      rwa [show a.rt + BitVec.ofNat 64 (g.rt.toNat - a.rt.toNat) = g.rt by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        have := g.rt.isLt; lia] at this
    refine ConLecheX86.F2.Prove.F11.wpS_callKO T.V (F := ?F2) (by xtgt) hsf
      (⟨a.S, a.B, a.fe, x1, g.σ, φ1, false, a.lo, a.lim, ⟨g.xq.2, g.rt, g.xargs⟩⟩ : KArgs T.V SfA)
      ?hmem ?h14 ?h15 ?hregs ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?hiacc ?harea ?hal ?hdf ?hret ?hend
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt, hlx]
      xent
    case h14 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
    case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
    case hregs =>
      refine ⟨?_, ?_, ?_, hxq2, hgaa, ?_⟩
      · show (BitVec.ofNat 64 g.xq.2).toNat = g.xq.2
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (Nat.lt_trans hxq32 (by decide))
      · exact hax1'
      · show (s.regs.r13.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (g.e.getD 1 0#64 >>> 32))).toNat =
          g.xargs.length
        have e1 : (BitVec.setWidth 32 (g.e.getD 1 0#64 >>> 32)).toNat = (sms a.a).nIdx := hnidx
        rw [BitVec.toNat_add, zx, e1, hr13, hlx]
        lia
      · show g.rt.toNat + 4 * g.xargs.length ≤ 2 ^ 64
        have := a.rl.isLt
        rw [hlx]; unfold round8 at hrt1e'; lia
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
    case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hka1
    case hxacc => trivial
    case hiacc => exact hiacc
    case harea => exact harea'
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ibXC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · seg3_xdrop hm'
    case hret =>
      intro s2 v2 σ2 x2 φ2 hm2 _ hrep2 hgeo2 hext2 hφ2 hext2_pk
      have hσ2 : σ2 = g.σ := by
        first
          | (cases hm2; rfl)
          | (have h' : (Except.ok ((), g.σ) : Except Stop (Unit × RState)) = .ok (v2, σ2) := hm2
             cases h'; rfl)
      subst hσ2
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      xrun hk
      xcut (.pins ⟨⟨g.hdr, g.e, g.cw, g.cq, g.cqL, g.xq, g.xqL, g.rt, g.xargs, g.hd, g.σ, rt1⟩, 0, g.σ, x2, φ2⟩)
      · refine ⟨⟨htsp, hrbp, hr12, hr13, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hinH, hsh,
          hinE, hel, hnidx, hinC, hcl, hnF, hpm, hxqF, hcqL, hxaL, hext, Store.Ext.refl _, hrep2,
          IGeom.trans T (IGeom.trans T hgeo hgeo1) (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo2), ConLecheX86.F2.Prove.F7.KAcc.of_geom hka1 hgeo2,
          hext, Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ),
          ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk
            (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk), hr1, hr2, hr3, ?_, hroom1,
          (hgeo2.2.2.1).trans (hkeep.trans henvS)⟩, hrbx, ?_, rfl, ?_,
          Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero _), rfl⟩
        · first | rfl | exact hdf
        · show g.rt.toNat + 4 * (a.a.p.nP + (sms a.a).nIdx) ≤ rt1.toNat
          rw [hrt1e']; unfold round8; lia
        · exact hax1'
        · first | rfl | simp
      · rw [hax1'] at hm
        have hm2 := seg3_give hinE' (by xent) hm
        delta LoopMem
        dsimp only
        xsep hm2
      · show 2 ^ 63 + (a.a.p.nP - 0) < 2 ^ 64
        lia

end S3

end ConLecheX86.F2.Prove.F11.G2.SumCtor
