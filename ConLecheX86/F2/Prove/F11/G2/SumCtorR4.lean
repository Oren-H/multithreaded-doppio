import ConLecheX86.F2.Prove.F11.G2.SumCtorCuts
import ConLecheX86.F2.Prove.F7.KArm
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
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G2.SumCtorR4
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
open ConLecheX86.Prove.F11.G2.SumCtor (b0 b1 b2 b4 b5 b6 sms sc St zx wpS_ent' roAcc_rd ro_agree am_get_bind am_bind_ok am_bind_inv am_pure_inv am_unwrap viewApp_eq viewFVarTy_eq etag tagOf_eq tagOf_none getAppFn_ro getAppArgs_ro fvarTypeD_fvar structDomsB_ok r_idx_take2 r_idx_give2 r_idx_wpS_take2 r_idx_split r_idx_getD_u32 r_idx_give2' r_idx_r8 r_idx_liveL_ext r_idx_pts32_memRegion r_idx_ibList_memRegion r_idx_join r_idx_fold r_idx_foldR r_idx_room r_idx_cut8 r_idx_frame11)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))`, by forward steps only. -/
local syntax "xdropR " ident : tactic
macro_rules
  | `(tactic| xdropR $h) =>
    `(tactic| ((repeat (replace $h := ConLecheX86.Prove.F7.any_absorb $h)); exact $h))

/-- `xcallKX4 hc with y (frame := f)`: `xcallK` for a callee in the form `Leaf.xa (rmC ..) p`; the extra goal `?hxa` is the entry condition. -/
local syntax "xcallKX4 " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallKX4 $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F11.Leaf.wpS_callKX _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxa ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

section Tools

variable [XHost]

end Tools

section Proof

variable [XHost] (T : TierI)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_idx_pf {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hcr : (constsResolveK T nd).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hfs : (fieldSortsG T nd).Meets 0 (Kraken.Labels.label! "ib_field_sorts"))
    (a : IArgs T SumA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T nd a R ra t).Region ((sumC T nd).Outcome 0 a R ra t) (.idx g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hinH, hsh, hinE,
    hel, hnI, hinC, hcl, hnF, hPM, hxqv, hcqv, hxav, hext9, hext9g, hrep, hgeo, hka, hext, hφ, hext_pk, hq1, hq2, hq3, hq4,
    hroom, henvB⟩, hrbx, hj, hpins, σ12, h13, hdone⟩ := hpre
  obtain ⟨-, -, ⟨⟨-, -, hlive⟩, hilt, hjlt, -, -⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (96 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs88 : s.regs.rsp.toBitVec.toNat + 88 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 88) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    have := harea.2.1
    lia
  have hts : t.regs.rsp.toBitVec - 88#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 88) (by lia)
  rw [hts] at hsr hsw
  have hinE' : InRO a.a.R s.regs.rbp.toBitVec g.st.e := by rw [hrbp]; exact hinE
  have hinC' : InRO a.a.R s.regs.r12.toBitVec g.st.cw := by rw [hr12]; exact hinC
  have hrdE : RdOK s.regs.rbp.toBitVec (8 * g.st.e.length) := roAcc_rd hRacc hinE'
  have hrdC : RdOK s.regs.r12.toBitVec (8 * g.st.cw.length) := roAcc_rd hRacc hinC'
  have hel1 : 1 < g.st.e.length := by lia
  have hcl1 : 1 < g.st.cw.length := by lia
  delta LoopMem at hmem ⊢
  refine r_idx_wpS_take2 hinE' hinC' (by xent) ?_
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hxl, hcql, hxql, hbnd⟩ := id hPM
  have hnPl : a.a.p.nP ≤ g.st.xargs.length := by lia
  have hnP32 : a.a.p.nP < 2 ^ 32 := by rw [← hsh.2.2.1]; exact (hi32 g.st.hdr 1).isLt
  have hnI32 : (sms a.a).nIdx < 2 ^ 32 := by rw [← hnI]; exact (hi32 g.st.e 1).isLt
  have hnF32 : (sc a.a).2 < 2 ^ 32 := by rw [← hnF]; exact (lo32 g.st.cw 1).isLt
  have hA4 : g.st.A + BitVec.ofNat 64 (4 * a.a.p.nP) = g.st.A + s.regs.r13.toBitVec * 4#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, hr13, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
  have hdl : (g.st.xargs.drop a.a.p.nP).length = (sms a.a).nIdx := by rw [List.length_drop]; lia
  have hdl' : (u32s (g.st.xargs.drop a.a.p.nP)).length = (sms a.a).nIdx := by rw [List.length_map]; exact hdl
  have hrdX : RdOK (g.st.A + s.regs.r13.toBitVec * 4#64) (4 * (sms a.a).nIdx) := by
    rw [← hA4]
    refine RdOK.within_wr hra.2.2.2 ?_
    have := hroom.le2; have := g.st.A.isLt; have := g.st.rtN.isLt; have := a.rt.isLt; have := a.rl.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hrdF : RdOK g.st.xqL (4 * (sc a.a).2) := by
    refine RdOK.within_wr hra.2.2.2 ?_
    have := hroom.le2; have := g.st.A.isLt; have := g.st.rtN.isLt; have := a.rt.isLt; have := a.rl.isLt
    rw [BitVec.toNat_sub]; lia
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 96) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hφa : g.φ ≤ fuelTop := Nat.le_trans hφ hφt
  rw [r_idx_split g.st.A g.st.xargs a.a.p.nP hnPl, hA4]
  xrun hk
  case ht =>
    have heq : s.regs.rbx.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 (g.st.e.getD 1 0#64 >>> 32)) := by
      assumption
    have hnI' : (BitVec.setWidth 32 (g.st.e.getD 1 0#64 >>> 32)).toNat = (sms a.a).nIdx := hnI
    have hjN : g.j = (sms a.a).nIdx := by
      have h1 := congrArg BitVec.toNat heq
      rw [hrbx, zx, hnI'] at h1
      exact h1
    have hRSe : (hi32 g.st.hdr 2).toNat = a.a.p.resSort := hsh.2.2.2.1
    have hRS32 : a.a.p.resSort < 2 ^ 32 := by rw [← hRSe]; exact BitVec.isLt _
    have hbP := Bool.toNat_le a.a.isProp
    have hbL := Bool.toNat_le a.a.p.large
    xcallKX4 hfs with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim,
        ⟨a.a.mode, g.st.xqL, g.st.xq.1, (sc a.a).2, a.a.p.nP, a.a.p.resSort, a.a.isProp, a.a.p.large,
          g.st.A + s.regs.r13.toBitVec * 4#64, g.st.xargs.drop a.a.p.nP⟩⟩ : KArgs T.V FieldA) (frame := F2)
    case hmem =>
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨rfl, ?_, hr13, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.st.cw.getD 1 0#64 >>> 0))).toNat = (sc a.a).2
        rw [BitVec.ushiftRight_zero, zx]; exact hnF
      · show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 a.a.p.resSort)))).toNat =
          a.a.p.resSort
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        lia
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.st.e.getD 1 0#64 >>> 32)) <<< 32 |||
          BitVec.ofNat 64 (a.a.isProp.toNat + 2 * a.a.p.large.toNat)).toNat =
          a.a.isProp.toNat + 2 * a.a.p.large.toNat + (g.st.xargs.drop a.a.p.nP).length * 2 ^ 32
        rw [r_idx_r8 _ _ (by rw [zx]; exact BitVec.isLt _) (by rw [BitVec.toNat_ofNat]; lia), zx, hnI',
          BitVec.toNat_ofNat, hdl]
        lia
      · show (sc a.a).2 ≤ g.st.xq.1.length
        lia
      · intro h hh
        obtain ⟨i, ty, hv, -⟩ := hxqv h hh
        exact LiveE.ext hext9g (by unfold LiveE; rw [hv]; rfl)
      · exact r_idx_liveL_ext hext hlive.2.1
      · show (g.st.xargs.drop a.a.p.nP).length < 2 ^ 32
        rw [hdl]; exact hnI32
      · intro h hh
        exact ConLecheX86.Prove.F7.LiveE.lt32 hrep.1.wf (LiveE.ext hext9g (hxav h (List.mem_of_mem_drop hh)))
      · show a.a.p.nP + (sc a.a).2 < 2 ^ 62
        lia
    case hxa => rfl
    case hrep => exact hrep
    case hn => exact hφa
    case htop => exact hφa
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hka
    case hxacc =>
      refine ⟨?_, ?_⟩
      · show RdOK g.st.xqL (4 * g.st.xq.1.length)
        rw [hxql]; exact hrdF
      · show RdOK (g.st.A + s.regs.r13.toBitVec * 4#64) (4 * (g.st.xargs.drop a.a.p.nP).length)
        rw [hdl]; exact hrdX
    case harea => exact harea'
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ibXC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · xdropR hm'
    case hret =>
      intro s1 v1 σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      cases v1
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      xrun hk
      xend
      have hdI : @DoneI RState T.I a.fe (g.st.xargs.drop a.a.p.nP) σ12 (g.st.xargs.drop a.a.p.nP).length g.σ := by
        rw [hdl, ← hjN]; exact hdone
      have h14' := @DoneI.last RState T.I _ _ _ _ hdI
      refine ibXC.out_ret T () σ1 x1 φ1 g.st.rtN ?_ (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
        ⟨by letI : IndCtx RState := T.I; exact model_of_pre hPM hpins h13 h14' hM1, trivial, hrep1,
          IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1), hka.of_geom hgeo1, ConLecheX86.Model.Store.Ext.trans hext hext1,
          Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), by lia, hroom⟩ ⟨hbnd, hgeo1.2.2.1.trans henvB⟩ ?_
      · show s.regs.rsp.toBitVec + 96#64 = t.regs.rsp.toBitVec + 8#64
        rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · show m ⊨ _
        simp only [sumSig]
        refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
            (r_idx_room hq1 hq2 hq3 hq4 hcql hxql hxl hA4)))))))) ?_
        have htl := t.regs.rsp.toBitVec.isLt
        rw [htsp, r_idx_frame11 (lo := a.lo) (x := s.regs.rsp.toBitVec) (by lia) (by lia)]
        have hm2 := r_idx_give2' hinE' hinC' (by xent) hm
        xsep hm2
  have hne : (s.regs.rbx.toBitVec == BitVec.setWidth 64 (BitVec.setWidth 32 (g.st.e.getD 1 0#64 >>> 32))) = false := by
    assumption
  have hjlt : g.j < (sms a.a).nIdx := by
    have h0 := beq_eq_false_iff_ne.1 hne
    have hz : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.st.e.getD 1 0#64 >>> 32))).toNat = (sms a.a).nIdx := by
      rw [zx]; exact hnI
    have : s.regs.rbx.toBitVec.toNat ≠ (sms a.a).nIdx := fun h => h0 (BitVec.eq_of_toNat_eq (by rw [h, hz]))
    lia
  have hjd : g.j < (g.st.xargs.drop a.a.p.nP).length := by lia
  xrun hk
  have hlv : LiveE g.σ.store (g.st.xargs.drop a.a.p.nP)[g.j] :=
    LiveE.ext hext9g (hxav _ (List.mem_of_mem_drop (List.getElem_mem hjd)))
  have hlt : (g.st.xargs.drop a.a.p.nP)[g.j] < 2 ^ 32 := ConLecheX86.Prove.F7.LiveE.lt32 hrep.1.wf hlv
  xcallK hcr with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim,
      ⟨(g.st.xargs.drop a.a.p.nP)[g.j]⟩⟩ : KArgs T.V E1) (frame := F1)
  case hmem =>
    delta ConLecheX86.F2.Prove.F7.KAt
    dsimp only
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    refine ⟨?_, hlv⟩
    show (BitVec.setWidth 64 ((u32s (List.drop a.a.p.nP g.st.xargs)).getD s.regs.rbx.toBitVec.toNat 0#32)).toNat = _
    rw [hrbx]
    exact r_idx_getD_u32 _ _ hjd hlt
  case hrep => exact hrep
  case hn => exact hφa
  case htop => exact hφa
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hka
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ibXC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · xdropR hm'
  case hret =>
    intro s1 v1 σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    delta ConLecheX86.F2.Prove.F7.KAt
    dsimp only
    xrun hk
    case h.hf =>
      have hnz : (BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false := by assumption
      have hv1 : v1 = true := by
        have hr : s1.regs.rax.toBitVec.toNat = v1.toNat := hres1
        cases v1
        · exfalso
          have h0 : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hr]; rfl)
          rw [h0] at hnz
          exact absurd hnz (by decide)
        · rfl
      subst hv1
      xcut (.idx ⟨g.st, g.j + 1, σ1, x1, φ1⟩)
      · refine ⟨⟨htsp, hrbp, hr12, hr13, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hinH, hsh, hinE,
          hel, hnI, hinC, hcl, hnF, hPM, hxqv, hcqv, hxav, hext9, ConLecheX86.Model.Store.Ext.trans hext9g hext1, hrep1,
          IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1), hka.of_geom hgeo1, ConLecheX86.Model.Store.Ext.trans hext hext1,
          Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hq1, hq2, hq3, hq4, hroom, hgeo1.2.2.1.trans henvB⟩, ?_, ?_, hpins, σ12, h13,
          @DoneI.step RState T.I _ _ _ _ _ _ hjd hdone hM1⟩
        · first | rfl | exact hdf
        · show (s.regs.rbx.toBitVec + 1#64).toNat = g.j + 1
          rw [BitVec.toNat_add, hrbx]
          have := s.regs.rbx.toBitVec.isLt
          simp only [BitVec.toNat_ofNat]
          lia
        · show g.j + 1 ≤ (sms a.a).nIdx
          lia
      · delta LoopMem
        dsimp only
        rw [r_idx_split g.st.A g.st.xargs a.a.p.nP hnPl, hA4]
        have hm2 := r_idx_give2' hinE' hinC' (by xent) hm
        xsep hm2
      · show (sms a.a).nIdx - (g.j + 1) < (sms a.a).nIdx - g.j
        lia
    xend
    have hm' := any_frame hm
    exact ibXC.out_end T GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept (by xdropR hm')

end Proof

end ConLecheX86.F2.Prove.F11.G2.SumCtor
