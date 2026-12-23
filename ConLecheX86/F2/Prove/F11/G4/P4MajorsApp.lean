import ConLecheX86.F2.Prove.F11.G4.P4Majors
import ConLecheX86.Prove.F11.G4.P1Lists
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.G4.P4Facts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P4MajorsCode
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4.P4SpecE
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EFormWeaken
import ConLecheX86.F2.Prove.F11.Nest.WEForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P4Majors
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.G4.P4
open_if_ns ConLecheX86.Prove.F11.G4.P4
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P4

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.G4.P1 (hsRO_eq u32l sat_pure_sepConj)
open ConLecheX86.F2.Prove.F11.G4.P4.MajorsCode (code code_eq_text)

variable [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

set_option maxHeartbeats 1000000 in
theorem r_app {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (happ : (ConLecheX86.F2.Prove.F7.mkAppK T.V nd).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hmo : (majorOfCE T L nd).Meets 0 (Kraken.Labels.label! "ib_target_major_of"))
    (a : IArgs T MjA) (R : SepProp) (ra : Int64) (t : MachineData) (g : KG T) (j : Nat) (acc : Handle) :
    (cuts T L nd a R ra t).Region ((mjEC T L nd).Outcome 0 a R ra t) (.app g j acc) := by
  xenter hk
  obtain ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hrbx, hr12, hr13, hlt, hml, htl,
    hfl, hrbp, hrdi, hj, hlacc, hcont, ⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, henv, hres⟩ := hpre
  obtain ⟨⟨-, -, ⟨-, -, -, -, -, -, hshape, hMsN, hMsI, hMsC, hnP, hpl32, hpla, hrs, hkeys, hklive, hOb, hMroom⟩, -, hφt,
    hlim, hneed, -⟩, -⟩ := id hargs
  obtain ⟨-, hra, ⟨hmoacc, hKr, hOw⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (nd + 96) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs88 : s.regs.rsp.toBitVec.toNat + 88 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 88) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hkwl : a.a.kw.length = 3 * a.a.keys.length := hkeys.1
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 88) (by omega)
  have hts : t.regs.rsp.toBitVec - BitVec.ofNat 64 88 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  rw [hts] at hsr hsw
  have h3 : 3 * g.i + 2 < a.a.kw.length := by omega
  have hcs : a.a.kw.drop (3 * g.i) = a.a.kw[3 * g.i] :: a.a.kw[3 * g.i + 1] :: a.a.kw[3 * g.i + 2] ::
      a.a.kw.drop (3 * g.i + 3) := by
    rw [List.drop_eq_getElem_cons (show 3 * g.i < a.a.kw.length by omega),
      List.drop_eq_getElem_cons (show 3 * g.i + 1 < a.a.kw.length by omega),
      List.drop_eq_getElem_cons (show 3 * g.i + 1 + 1 < a.a.kw.length by omega)]
  have hkd : a.a.keys[g.i] = kAt T a g.i := by
    simp only [kAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hkm : kAt T a g.i ∈ a.a.keys := hkd ▸ List.getElem_mem hlt
  obtain ⟨hkind, hklvl, hkds⟩ := hkeys.2 g.i hlt
  have hds32 : (kAt T a g.i).ds.length < 2 ^ 32 := by
    rw [← hkd, ← hkds]; exact BitVec.isLt _
  have hdlive : ∀ d ∈ (kAt T a g.i).ds, d < 2 ^ 32 := fun d hd =>
    ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 (((hklive _ hkm).2.2 d hd).ext hext)
  simp only [KeyMem, FrameCells] at hmem ⊢
  rw [keyDsRO_split g.i _ _ hkwl (Nat.le_of_lt hlt), keyDsRO_cons g.i _ _ hkwl hlt, hkd, hsRO_eq] at hmem ⊢
  have hfacts : (∀ x ∈ (kAt T a g.i).ds, x < 2 ^ 32) ∧
      RdOK (a.a.kw[3 * g.i + 1]'(by omega)) (4 * (kAt T a g.i).ds.length) := by
    simp only [sepConj_assoc, sepConj_pure_left_comm] at hmem
    exact (sat_pure_sepConj.1 hmem).1
  rw [pure_sepConj_of_true hfacts, hcs, pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_cons,
    ← hrbx]
  have e16 : s.regs.rbx.toBitVec + 8#64 + 8#64 = s.regs.rbx.toBitVec + 16#64 := by rw [BitVec.add_assoc]; rfl
  have e24 : s.regs.rbx.toBitVec + 8#64 + 8#64 + 8#64 = s.regs.rbx.toBitVec + 24#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [e24, e16]
  have hrd8 : RdOK (s.regs.rbx.toBitVec + 8#64) 8 := by
    rw [hrbx, BitVec.add_assoc]
    have := hKr.sub (24 * g.i + 8) 8 (by omega)
    rwa [show BitVec.ofNat 64 (24 * g.i + 8) = BitVec.ofNat 64 (24 * g.i) + 8#64 by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at this
  have hrd16 : RdOK (s.regs.rbx.toBitVec + 16#64) 8 := by
    rw [hrbx, BitVec.add_assoc]
    have := hKr.sub (24 * g.i + 16) 8 (by omega)
    rwa [show BitVec.ofNat 64 (24 * g.i + 16) = BitVec.ofNat 64 (24 * g.i) + 16#64 by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at this
  have hw2 : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.kw[3 * g.i + 2]'(by omega)))).toNat =
      (kAt T a g.i).ds.length := by
    have hg2 : a.a.kw.getD (3 * g.i + 2) 0#64 = a.a.kw[3 * g.i + 2]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), ← hg2, ← hkd]
    exact hkds
  by_cases hjn : j < (kAt T a g.i).ds.length
  · have hsl : s.regs.rbp.toBitVec.toNat < (u32l (kAt T a g.i).ds).length := by
      simp only [u32l, List.length_map]; omega
    rw [words32RO_splitB _ _ _ hsl]
    have hrdj : RdOK (a.a.kw[3 * g.i + 1]'(by omega) + s.regs.rbp.toBitVec * 4#64) 4 := by
      have := hfacts.2.sub (4 * j) 4 (by omega)
      rwa [show BitVec.ofNat 64 (4 * j) = s.regs.rbp.toBitVec * 4#64 by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hrbp]; omega] at this
    have hb : (kAt T a g.i).ds[j] < 2 ^ 32 := hfacts.1 _ (List.getElem_mem hjn)
    have hv : (u32l (kAt T a g.i).ds).getD s.regs.rbp.toBitVec.toNat 0#32 = BitVec.ofNat 32 (kAt T a g.i).ds[j] := by
      rw [hrbp]; unfold u32l
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hjn]; rfl
    have hdl : LiveE g.σ.store (kAt T a g.i).ds[j] := ((hklive _ hkm).2.2 _ (List.getElem_mem hjn)).ext hext
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 96) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
        at this
    xrun hk
    case ht.h.h.h.h.h.h =>
      exfalso
      rename_i hu
      simp only [BitVec.ult, decide_eq_false_iff_not] at hu
      omega
    xcallK happ with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim,
        ⟨acc, (kAt T a g.i).ds[j]⟩⟩ : KArgs T.V HH) (frame := F1)
    case hmem => delta ConLecheX86.F2.Prove.F7.KAt; dsimp only; xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨hrdi, ?_, hlacc, hdl⟩
      show (BitVec.setWidth 64 ((u32l (kAt T a g.i).ds).getD s.regs.rbp.toBitVec.toNat 0#32)).toNat = _
      rw [hv, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
      exact Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide))
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact hka
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ?_)
      rw [mjEC, ConLecheX86.F2.Prove.F11.Nest.ibWEC_outcome]
      refine ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · repeat (first | exact hm' | replace hm' := ConLecheX86.Prove.F11.G4.P4.anyAbs hm')
    case hret =>
      intro s1 v σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      have hv32 : v < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hres1.2
      have hc : @internEF2 RState T.I (.app acc (kAt T a g.i).ds[j]) g.σ = .ok (v, σ1) := by
        rw [tier_internE T]; exact hM1
      have hcont' := mkAppN_step T hcont hjn hc
      xrun hk
      xcut (.app ⟨g.i, σ1, x1, φ1, g.rt, g.msd, g.tms⟩ (j + 1) v)
      · unfold AppRegs FrameRegs StateOK
        have hr1 : s1.regs.rax.toBitVec.toNat = v := hres1.1
        refine ⟨⟨htsp, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hrbx, hr12, hr13, hlt, hml, htl,
          hfl, ?_, ?_, hjn, hres1.2, hcont', ⟨hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1),
          ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hrt, hroom⟩, ?_,
          fun M hM => (hres M hM).ext hext1⟩
        · first | rfl | exact hdf
        · show (s.regs.rbp.toBitVec + 1#64).toNat = j + 1
          rw [BitVec.toNat_add, hrbp]; simp only [BitVec.toNat_ofNat]; omega
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = v
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hr1, Nat.mod_eq_of_lt hv32]
          exact Nat.mod_eq_of_lt (Nat.lt_trans hv32 (by decide))
        · show L.img x1.env = a.a.E
          rw [show x1.env = g.x.env from hgeo1.2.2.1]; exact henv
      · simp only [KeyMem, FrameCells]
        rw [keyDsRO_split g.i _ _ hkwl (Nat.le_of_lt hlt), keyDsRO_cons g.i _ _ hkwl hlt, hkd, hsRO_eq,
          pure_sepConj_of_true hfacts, hcs, pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_cons,
          ← hrbx, e24, e16, words32RO_splitB _ _ _ hsl]
        xsep hm
      · show (a.a.keys.length - g.i) * 2 ^ 34 - 1 - (j + 1) < (a.a.keys.length - g.i) * 2 ^ 34 - 1 - j
        omega
  · xrun hk
    case h.h.hf.h =>
      exfalso
      rename_i hu
      simp only [BitVec.ult, decide_eq_true_eq] at hu
      omega
    refine F2.Prove.F11.wpS_callIE T (F := ?F2) (by xtgt) hmo
      ({ S := a.S, B := a.B, fe := a.fe, x := g.x, σ := g.σ, φ := g.φ, lo := a.lo, lim := a.lim, rb := a.rb,
         rt := g.rt, rl := a.rl, a := a.a.ma acc } : IArgs T G4T.IbTargetMajorOf.Args)
      ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hacc => exact hka
    case hroom => exact hroom
    case hdf => first | rfl | exact hdf
    case hracc => exact roomAcc_up hra hrt hroom.le2
    case hxacc => exact hmoacc
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case harea =>
      have := harea.below (n := 96) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
        at this
    case hregs =>
      have hacc32 : acc < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlacc
      refine ⟨rfl, rfl, ?_, rfl, ?_, ?_, hshape, hMsN, hMsI, hMsC, hnP, hpl32, ?_, ?_, hlacc, hMroom⟩
      · show (BitVec.ofNat 64 a.a.params.length).toNat = a.a.params.length
        rw [BitVec.toNat_ofNat]; omega
      · show (BitVec.ofNat 64 a.a.params.length).toNat = a.a.params.length
        rw [BitVec.toNat_ofNat]; omega
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = acc
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hrdi, Nat.mod_eq_of_lt hacc32]
        exact Nat.mod_eq_of_lt (Nat.lt_trans hacc32 (by decide))
      · exact paramLvlsAt_ext hext hpla
      · exact decodeL_isSome_ext' hext hrs
    case hmem =>
      simp only [IAt, ConLecheX86.Prove.F11.G4.P4.sigE, G4T.IbTargetMajorOf.sig, G4T.IbTargetMajorOf.cells, MjA.ma]
      xent
    case hxargs => exact henv
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ?_)
      rw [mjEC, ConLecheX86.F2.Prove.F11.Nest.ibWEC_outcome]
      refine ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · repeat (first | exact hm' | replace hm' := ConLecheX86.Prove.F11.G4.P4.anyAbs hm')
    case hret =>
      intro s1 m1 σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 henv1
      simp only [IAt, ConLecheX86.Prove.F11.G4.P4.sigE, ConLecheX86.Prove.F11.G4.P4.outE, G4T.IbTargetMajorOf.sig, G4T.IbTargetMajorOf.cells, MjA.ma]
      simp only [sepConj_assoc, sepConj_pure_left_comm]
      refine wpS_pureF fun hb64 => ?_
      simp only [G4T.IbTargetMajorOf.out, sepExists_sepConj_left, sepExists_sepConj_right]
      refine wpS_sepEx fun tm => ?_
      simp only [sepConj_assoc, sepConj_pure_left_comm]
      refine wpS_pureF fun ⟨hTm, hrax, hpf, hnf, hpfvs, hnfs, _⟩ => ?_
      have hrax' : s1.regs.rax.toBitVec = g.rt := hrax
      obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ := list8 (by rw [hTm.len]; rfl)
      have hOi : (a.a.O + BitVec.ofNat 64 (64 * g.i)).toNat + 64 + 64 * (a.a.keys.length - g.i - 1) ≤ 2 ^ 64 := by
        have := a.a.O.isLt
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : 64 * g.i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [words8, show 64 * (a.a.keys.length - g.i) = 64 + 64 * (a.a.keys.length - g.i - 1) by omega,
        region8 _ _ hOi, ← hr13, ← hrax']
      rw [show (s1.regs.rax.toBitVec ↦₆₄ w0) = ((s1.regs.rax.toBitVec + 0#64) ↦₆₄ w0) by rw [BitVec.add_zero],
        show memRegion s.regs.r13.toBitVec 8 = memRegion (s.regs.r13.toBitVec + 0#64) 8 by rw [BitVec.add_zero]]
      have hW := (roomAcc_up hra hrt hroom.le2).2.2.2
      have hRd : RdOK s1.regs.rax.toBitVec 64 := by
        have hb : g.rt.toNat + 64 ≤ rt1.toNat := hb64
        have hr2 : rt1.toNat ≤ a.rl.toNat := hroom1.le2
        rw [hrax']; exact fun j hj => XHost.wr_rd _ (hW j (by omega))
      have hWr : WrOK s.regs.r13.toBitVec 64 := by
        rw [hr13]; exact hOw.sub (64 * g.i) 64 (by omega)
      have hb64' : g.rt.toNat + 64 ≤ rt1.toNat := hb64
      have hjd : j = (kAt T a g.i).ds.length := by omega
      rw [hjd] at hcont
      have hc2 := AfterMty.step T _ _ _ _ (mkAppN_end T hcont)
        (show @targetMajorOfF2 RState T.I a.a.mode a.fe a.a.p a.a.params a.a.params acc g.σ = .ok (m1, σ1) from hM1)
      xrun hk
      case ht.h.h.h =>
        rename_i hne
        have hmem1 : ∃ tt, m1.member = some tt := by
          have hm2 := hTm.member
          unfold TmMember at hm2
          cases hmm : m1.member with
          | none =>
            rw [hmm] at hm2
            exfalso
            have : BitVec.setWidth 32 w2 = 4294967295#32 := hm2
            rw [this] at hne
            exact absurd hne (by decide)
          | some tt => exact ⟨tt, rfl⟩
        obtain ⟨tt, htt⟩ := hmem1
        have hc3 := KRest.member T _ _ _ _ hc2 htt
        rw [← hml] at hc3
        have hdone' := NextKey.done T _ _ _ _ hc3
        have eK : a.a.K + BitVec.ofNat 64 (24 * (g.i + 1)) = s.regs.rbx.toBitVec + 24#64 := by
          rw [hrbx, BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have eO : a.a.O + BitVec.ofNat 64 (64 * (g.i + 1)) = s.regs.r13.toBitVec + 64#64 := by
          rw [hr13, BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        xcut (.key ⟨g.i + 1, σ1, x1, φ1, rt1, g.msd ++ [m1], g.tms ++ [[w0, w1, w2, w3, w4, w5, w6, w7]]⟩)
        · unfold KeyRegs FrameRegs StateOK
          refine ⟨⟨htsp, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, ?_, ?_, ?_, (show g.i + 1 ≤ a.a.keys.length by omega),
            by simp [hml], by simp [htl], flatten_length_snoc hfl rfl, hdone',
            ⟨hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1, hka1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk),
              Nat.le_trans hrt hrt1, hroom1⟩, ?_, ?_⟩
          · first | rfl | exact hdf
          · show s.regs.rbx.toBitVec + 24#64 = _
            exact eK.symm
          · show (s.regs.r12.toBitVec - 1#64).toNat = _
            simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
            omega
          · show s.regs.r13.toBitVec + 64#64 = _
            exact eO.symm
          · show L.img x1.env = a.a.E
            rw [show x1.env = g.x.env from henv1]; exact henv
          · intro M hM
            rcases List.mem_append.1 hM with hM | hM
            · exact (hres M hM).ext hext1
            · rw [List.mem_singleton] at hM
              rw [hM]
              have hwf : g.σ.store.WF := hrep.1.wf2.toWF
              exact MajFacts.res hwf (tmo_facts T hwf a.a.mode a.fe a.a.p a.a.params a.a.params acc m1 σ1
                (show @targetMajorOfF2 RState T.I a.a.mode a.fe a.a.p a.a.params a.a.params acc g.σ = .ok (m1, σ1)
                  from hM1)) hext1 hres1.1 hres1.2
        · simp only [KeyMem, FrameCells]
          refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
            (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
              (sepConj_mono_left (majSegs_one a.a g.msd g.tms m1 [w0, w1, w2, w3, w4, w5, w6, w7] a.rt g.rt rt1
                (by rw [hml, htl]) ⟨hTm, hpf, hnf, hpfvs, hnfs, hb64'⟩))))))))))) ?_
          rw [show G4T.IbTargetMajorOf.MajRest (a.a.ma 0) = G4T.IbTargetMajorOf.MajRest (a.a.ma acc) from rfl]
          rw [show 3 * g.i + 3 = 3 * (g.i + 1) by omega] at hm
          rw [keyDsRO_split g.i _ _ hkwl (Nat.le_of_lt hlt), keyDsRO_cons g.i _ _ hkwl hlt, hkd, hsRO_eq,
            pure_sepConj_of_true hfacts, kpart_succ _ _ g.i h3, eK, ← hrbx]
          simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
          rw [pointsToWords64_append, hfl, show 8 * (8 * g.i) = 64 * g.i by omega, ← hr13, words8, eO,
            show a.a.keys.length - (g.i + 1) = a.a.keys.length - g.i - 1 by omega, ← hrax', words8]
          simp only [G4T.IbTargetMajorOf.cells, MjA.ma]
          xsep hm
        · show (a.a.keys.length - (g.i + 1)) * 2 ^ 34 < (a.a.keys.length - g.i) * 2 ^ 34 - 1 - j
          omega
      have heq : BitVec.setWidth 32 w2 = 4294967295#32 := by assumption
      have hnone : m1.member = none := by
        have hm2 := hTm.member
        unfold TmMember at hm2
        cases hmm : m1.member with
        | none => rfl
        | some tt =>
          rw [hmm] at hm2
          exact absurd heq hm2.1
      have hwf : g.σ.store.WF := hrep.1.wf2.toWF
      have hout := tmo_outside T hwf a.a.mode a.fe a.a.p a.a.params a.a.params acc m1 σ1
        (show @targetMajorOfF2 RState T.I a.a.mode a.fe a.a.p a.a.params a.a.params acc g.σ = .ok (m1, σ1) from hM1)
        hnone
      have hc3 := KRest.outside T _ _ _ _ hc2 hnone
      have eO : a.a.O + BitVec.ofNat 64 (64 * (g.i + 1)) = s.regs.r13.toBitVec + 64#64 := by
        rw [hr13, BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      xcut (.pin ⟨g, m1, [w0, w1, w2, w3, w4, w5, w6, w7], σ1, x1, φ1, rt1, 0⟩)
      · unfold PinRegs FrameRegs StateOK
        refine ⟨⟨htsp, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hrbx, hr12, hr13, hlt, hml, htl,
          hfl, rfl, Nat.zero_le _, hnone, hTm, hpf, hnf, hpfvs, hnfs, hb64', hwf, hout, hext1, hc3,
          ⟨hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1, hka1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk),
            Nat.le_trans hrt hrt1, hroom1⟩, ?_, hres, hres1.1, hres1.2⟩
        · first | rfl | exact hdf
        · show L.img x1.env = a.a.E
          rw [show x1.env = g.x.env from henv1]; exact henv
      · simp only [PinMem, FrameCells]
        rw [show G4T.IbTargetMajorOf.MajRest (a.a.ma 0) = G4T.IbTargetMajorOf.MajRest (a.a.ma acc) from rfl]
        rw [keyDsRO_split g.i _ _ hkwl (Nat.le_of_lt hlt), keyDsRO_cons g.i _ _ hkwl hlt, hkd, hsRO_eq,
          pure_sepConj_of_true hfacts, hcs, pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_cons,
          ← hrbx, e24, e16]
        rw [← hr13, words8, eO, ← hrax', words8]
        simp only [G4T.IbTargetMajorOf.cells, MjA.ma]
        xsep hm
      · omega

end ConLecheX86.F2.Prove.F11.G4.P4
