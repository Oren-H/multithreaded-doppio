import ConLecheX86.F2.Prove.F11.G4.P4Majors
import ConLecheX86.Prove.F11.G4.P4Facts
import ConLecheX86.Prove.F11.G4.P1Lists
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.F2.Prove.F11.Nest.EForm
import X86WP.Heap.Store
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
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P4MajorsPin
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
open ConLecheX86.F2.Prove.F11.G4.P4.MajorsCode (code)

variable [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

set_option maxHeartbeats 1000000 in
theorem r_pin {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hinf : (ConLecheX86.F2.Prove.F7.inferC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "infer"))
    (hfkc : (ConLecheX86.F2.Prove.F11.Leaf.fkcC T nd).Meets 0 (Kraken.Labels.label! "ib_family_key_checks"))
    (a : IArgs T MjA) (R : SepProp) (ra : Int64) (t : MachineData) (p : PG T) :
    (cuts T L nd a R ra t).Region ((mjEC T L nd).Outcome 0 a R ra t) (.pin p) := by
  xenter hk
  obtain ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hrbx, hr12, hr13, hlt, hml, htl,
    hfl, hrbp, hj, hmn, htmok, htmpf, htmnf, hmpf, hmnf, hgrt, hwf, hout, hgext, hcont,
    ⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, henv, hres, hmroom, hmctors⟩ := hpre
  obtain ⟨⟨-, -, ⟨-, -, -, -, -, -, hshape, hMsN, hMsI, hMsC, hnP, hpl32, hpla, hrs, hkeys, hklive, hOb, hMroom⟩, -, hφt,
    hlim, hneed, -⟩, -⟩ := id hargs
  obtain ⟨-, hra, ⟨hmoacc, hKr, hOw⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (nd + 96) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs88 : s.regs.rsp.toBitVec.toNat + 88 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 88) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 88) (by lia)
  have hts : t.regs.rsp.toBitVec - BitVec.ofNat 64 88 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  rw [hts] at hsr hsw
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, htm⟩ := list8 htmok.len
  simp only [PinMem, FrameCells, G4T.IbTargetMajorOf.MajRest, hmn, sepExists_sepConj_left,
    sepExists_sepConj_right] at hmem ⊢
  refine wpS_sepEx fun avs => wpS_sepEx fun c => ?_
  simp only [sepConj_assoc, sepConj_pure_left_comm]
  refine wpS_pureF fun ⟨hds, htd, htc, hbnd⟩ => ?_
  refine ConLecheX86.Prove.F11.G4.P4.wpS_fact (φ := a.rt.toNat ≤ p.g.rt.toNat ∧ c.toNat + 8 ≤ p.rt.toNat) (fun h hh => ?_) fun ⟨hlo1, hhi1⟩ => ?_
  · have hh20 := hh
    iterate 20 (obtain ⟨_, hh20⟩ := ConLecheX86.Prove.F11.G4.P4.holds_r hh20)
    obtain ⟨_, hh20⟩ := ConLecheX86.Prove.F11.G4.P4.holds_l hh20
    have hh23 := hh
    iterate 23 (obtain ⟨_, hh23⟩ := ConLecheX86.Prove.F11.G4.P4.holds_r hh23)
    obtain ⟨_, hh23⟩ := ConLecheX86.Prove.F11.G4.P4.holds_l hh23
    exact ⟨ConLecheX86.Prove.F11.G4.P4.majSegs_le_h _ _ _ _ _ _ hh20, (ConLecheX86.Prove.F11.G4.P4.ctsOut_le_h hh23).2⟩
  have hrl := hroom.le2
  have hrlt := a.rl.isLt
  have hnds := htmok.nds
  have hnpc : p.m.nPc ≤ avs.length := by
    have := congrArg List.length hds
    simp only [List.length_take, List.length_map] at this
    lia
  have hds' : p.m.ds = (avs.take p.m.nPc).map BitVec.toNat := by rw [hds, List.map_take]
  have hr0 : p.m.ds = List.take p.m.nPc (List.map BitVec.toNat avs) ∧ tmDs p.tm = p.g.rt + 64#64 ∧
      tmCtors p.tm = c + 8#64 ∧ (p.g.rt + 64#64).toNat + 4 * avs.length ≤ c.toNat := ⟨hds, htd, htc, hbnd⟩
  have htmok0 := htmok
  have htmpf0 := htmpf
  have htmnf0 := htmnf
  rw [htm] at htmok htmpf htmnf htd htc
  simp only [tmDs, List.getD_cons_succ, List.getD_cons_zero] at htd
  have hO : WrOK s.regs.r13.toBitVec 64 := by
    rw [hr13]; exact hOw.sub (64 * p.g.i) 64 (by lia)
  have hgr64 : (p.g.rt + 64#64).toNat = p.g.rt.toNat + 64 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; lia
  have hL : WrOK w3 (4 * avs.length) := by
    have := hra.2.2.2.sub (p.g.rt.toNat + 64 - a.rt.toNat) (4 * avs.length) (by lia)
    rwa [show a.rt + BitVec.ofNat 64 (p.g.rt.toNat + 64 - a.rt.toNat) = w3 by
      rw [htd]; apply BitVec.eq_of_toNat_eq; rw [hgr64, BitVec.toNat_add, BitVec.toNat_ofNat]; lia] at this
  rw [htm, words8 (a.a.O + BitVec.ofNat 64 (64 * p.g.i)), ← hr13, ← htd]
  by_cases hjn : p.j < p.m.ds.length
  · have hsl : s.regs.rbp.toBitVec.toNat < avs.length := by lia
    rw [ConLecheX86.Prove.F11.G4.P4.words32_splitB _ _ _ hsl]
    have hrdj : RdOK (w3 + s.regs.rbp.toBitVec * 4#64) 4 := by
      have := (RdOK.of_wr hL).sub (4 * p.j) 4 (by lia)
      rwa [show BitVec.ofNat 64 (4 * p.j) = s.regs.rbp.toBitVec * 4#64 by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hrbp]; lia] at this
    have hdsj : (avs.getD s.regs.rbp.toBitVec.toNat 0#32).toNat = p.m.ds[p.j] := by
      simp only [hds', hrbp, List.getElem_map, List.getElem_take]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia)]; rfl
    have hdl : LiveE p.σ.store p.m.ds[p.j] := OutsideOK.ds_live hout hgext _ (List.getElem_mem hjn)
    have hnp32 : a.a.p.nP < 2 ^ 32 := by lia
    have hnpc : (BitVec.setWidth 64 (BitVec.setWidth 32 w1)).toNat = p.m.nPc := by
      have := htmok.npc
      simp only [TmNPc, lo32, List.getD_cons_succ, List.getD_cons_zero] at this
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), this]
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 96) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at this
    have hnpc32 : p.m.nPc < 2 ^ 32 := by rw [← hnpc]; exact Nat.lt_of_lt_of_le (by rw [BitVec.toNat_setWidth]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)) (by decide)
    xrun hk
    case ht.h.h.h.h.h.h.h.h =>
      exfalso
      rename_i hu
      simp only [BitVec.ult, decide_eq_false_iff_not] at hu
      rw [hnpc, hrbp] at hu
      lia
    xcallK hinf with (⟨a.S, a.B, a.fe, p.x, p.σ, p.φ, false, a.lo, a.lim,
        (⟨p.m.ds[p.j], false, a.a.p.nP⟩ : HFD)⟩ : KArgs T.V HFD) (frame := F1)
    case hmem => delta ConLecheX86.F2.Prove.F7.KAt; dsimp only; xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨?_, ?_, ?_, hdl⟩
      · show (BitVec.setWidth 64 (avs.getD s.regs.rbp.toBitVec.toNat 0#32)).toNat = p.m.ds[p.j]
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hdsj]
      · rfl
      · show (BitVec.ofNat 64 a.a.p.nP).toNat = a.a.p.nP
        rw [BitVec.toNat_ofNat]; lia
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hka
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ?_)
      rw [mjEC, ConLecheX86.F2.Prove.F11.Nest.ibWEC_outcome]
      refine ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · repeat (first | with_reducible exact hm' | replace hm' := ConLecheX86.Prove.F11.G4.P4.anyAbs hm')
    case hret =>
      intro s1 v σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only at hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hM1
      have hi : @inferTypeCore RState T.I a.a.mode a.fe checkFuel a.a.p.nP p.m.ds[p.j] p.σ = .ok (v, σ1) := by
        show T.I.infer a.fe a.a.p.nP p.m.ds[p.j] p.σ = .ok (v, σ1)
        rw [T.infer_eq]; exact hM1
      have hcont' := PinsFrom.step T a.a.mode a.fe a.a.p hcont hjn hi
      xrun hk
      xcut (.pin ⟨p.g, p.m, p.tm, σ1, x1, φ1, p.rt, p.j + 1⟩)
      · unfold PinRegs FrameRegs StateOK
        refine ⟨⟨htsp, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hrbx, hr12, hr13, hlt, hml, htl,
          hfl, ?_, (by show p.j + 1 ≤ p.m.ds.length; lia), hmn, htmok0, htmpf0, htmnf0, hmpf, hmnf, hgrt, hwf, hout, hgext.trans hext1, hcont',
          ⟨hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1), ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1, hext.trans hext1,
            Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hrt, hroom⟩, ?_, hres, hmroom, hmctors⟩
        · first | rfl | exact hdf
        · show (s.regs.rbp.toBitVec + 1#64).toNat = p.j + 1
          rw [BitVec.toNat_add, hrbp]; simp only [BitVec.toNat_ofNat]; lia
        · show L.img x1.env = a.a.E
          rw [show x1.env = p.x.env from hgeo1.2.2.1]; exact henv
      · simp only [PinMem, FrameCells]
        refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
          (ConLecheX86.Prove.F11.G4.P4.rest_close a.a p.m p.tm (p.g.rt + 64#64) p.rt c avs s.regs.rbp.toBitVec hsl hmn hr0)))))))))))))) ?_
        rw [htm, words8 (a.a.O + BitVec.ofNat 64 (64 * p.g.i)), ← hr13, ← htd]
        xsep hm
      · exact ConLecheX86.Prove.F11.G4.P4.meas_pin _ _ _ hlt (by lia)
  · have hjd : p.j = p.m.ds.length := by lia
    have hnp32 : a.a.p.nP < 2 ^ 32 := by lia
    have hnpc : (BitVec.setWidth 64 (BitVec.setWidth 32 w1)).toNat = p.m.nPc := by
      have := htmok.npc
      simp only [TmNPc, lo32, List.getD_cons_succ, List.getD_cons_zero] at this
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), this]
    have hnpc32 : p.m.nPc < 2 ^ 32 := by rw [← hnpc]; exact Nat.lt_of_lt_of_le (by rw [BitVec.toNat_setWidth]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)) (by decide)
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 96) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at this
    have hsplit : IbList w3 avs = IbList w3 (avs.take p.m.nPc) ∗
        IbList (w3 + BitVec.ofNat 64 (4 * (avs.take p.m.nPc).length)) (avs.drop p.m.nPc) := by
      unfold IbList; rw [← X86WP.Heap.WordList.words32_append, List.take_append_drop]
    have hm24 : memRegion (s.regs.rsp.toBitVec + 32#64) 24 = memRegion (s.regs.rsp.toBitVec + 32#64) 4 ∗
        memRegion (s.regs.rsp.toBitVec + 32#64 + BitVec.ofNat 64 4) 20 :=
      memRegion_split _ 4 20 (by lia)
    rw [hsplit, hm24]
    have hlv : (BitVec.setWidth 32 (w0 >>> 32)).toNat = p.m.lvls := by
      have := htmok.lvls
      simp only [TmLvls, hi32, List.getD_cons_zero] at this
      exact this
    have hind : (BitVec.setWidth 32 w0).toNat = p.m.ind := by
      have := htmok.ind
      simp only [TmInd, lo32, List.getD_cons_zero] at this
      exact this
    have hnl := OutsideOK.name_lvls hwf hout hgext
    have htl' : (avs.take p.m.nPc).length = p.m.nPc := by rw [List.length_take]; lia
    xrun hk
    case neg.h.h.hf.h =>
      exfalso
      rename_i hu
      simp only [BitVec.ult, decide_eq_true_eq] at hu
      rw [hnpc, hrbp] at hu
      lia
    refine wpS_callKW T (F := ?F2) (by xtgt) hfkc
      ({ S := a.S, B := a.B, fe := a.fe, x := p.x, σ := p.σ, φ := p.φ, lo := a.lo, lim := a.lim, rb := a.rb,
         rt := p.rt, rl := a.rl,
         a := ⟨a.a.mode, a.a.p.nP, p.m.lvls, false, w3, avs.take p.m.nPc, false, s.regs.rsp.toBitVec + 32#64,
           [BitVec.setWidth 32 w0]⟩ } : IArgs T Leaf.FkA)
      ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hacc => exact hka
    case hroom => exact hroom
    case hw => trivial
    case hdf => first | rfl | exact hdf
    case hracc => exact roomAcc_up hra hrt hroom.le2
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case harea => exact harea'
    case hxacc =>
      refine ⟨fun j hj => (RdOK.of_wr hL) j (by rw [htl'] at hj; lia), ?_⟩
      exact hsr.sub 32 4 (by lia)
    case hregs =>
      refine ⟨?_, ?_, rfl, ?_, rfl, rfl, ?_, hnl.2, ?_⟩
      · show (BitVec.ofNat 64 a.a.p.nP).toNat = a.a.p.nP
        rw [BitVec.toNat_ofNat]; lia
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (w0 >>> 32))).toNat = p.m.lvls
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hlv]
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 w1)).toNat = (avs.take p.m.nPc).length
        rw [hnpc, htl']
      · intro v hv
        have : v.toNat ∈ p.m.ds := by rw [hds']; exact List.mem_map.2 ⟨v, hv, rfl⟩
        exact OutsideOK.ds_live hout hgext _ this
      · intro c' hc'
        simp only [List.mem_singleton] at hc'
        subst hc'
        rw [hind]; exact hnl.1
    case hmem =>
      simp only [IAt, Leaf.fkcSig, Leaf.ListCells, Bool.false_eq_true, ↓reduceIte,
        X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp]
      xent
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ?_)
      rw [mjEC, ConLecheX86.F2.Prove.F11.Nest.ibWEC_outcome]
      refine ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · repeat (first | with_reducible exact hm' | replace hm' := ConLecheX86.Prove.F11.G4.P4.anyAbs hm')
    case hret =>
      intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 henv1
      dsimp only at hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 henv1
      have hf : @familyKeyChecksF2 RState T.I a.a.mode a.fe a.a.p.nP p.m.lvls p.m.ds [p.m.ind] p.σ =
          .ok ((), σ1) := by
        have e1 : (avs.take p.m.nPc).map BitVec.toNat = p.m.ds := hds'.symm
        have e2 : [BitVec.setWidth 32 w0].map BitVec.toNat = [p.m.ind] := by
          simp only [List.map_cons, List.map_nil, hind]
        rw [e1, e2] at hM1
        cases v; exact hM1
      rw [hjd] at hcont
      have hc2 := PinsFrom.fkc T a.a.mode a.fe a.a.p hcont hf
      rw [← hml] at hc2
      have hmd := NextKey.done T a.a.mode a.fe a.a.p a.a.params hc2
      xrun hk
      xcut (.key ⟨p.g.i + 1, σ1, x1, φ1, rt1, p.g.msd ++ [p.m], p.g.tms ++ [p.tm]⟩)
      · unfold KeyRegs FrameRegs StateOK
        refine ⟨⟨htsp, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, ?_, ?_, ?_, hlt, ?_, ?_,
          flatten_length_snoc hfl htmok0.len, ?_, ⟨hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1, hka1, hext.trans hext1,
          Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), Nat.le_trans hrt hrt1, hroom1⟩, ?_, ?_⟩
        · first | rfl | exact hdf
        · show s.regs.rbx.toBitVec + 24#64 = a.a.K + BitVec.ofNat 64 (24 * (p.g.i + 1))
          rw [hrbx]; exact ConLecheX86.Prove.F11.G4.P4.addr_succ _ _ _
        · show (s.regs.r12.toBitVec - 1#64).toNat = a.a.keys.length - (p.g.i + 1)
          rw [ConLecheX86.Prove.F11.G4.P4.sub1 _ _ hr12 (by lia)]; lia
        · show s.regs.r13.toBitVec + 64#64 = a.a.O + BitVec.ofNat 64 (64 * (p.g.i + 1))
          rw [hr13]; exact ConLecheX86.Prove.F11.G4.P4.addr_succ _ _ _
        · simp only [List.length_append, List.length_singleton, hml]
        · simp only [List.length_append, List.length_singleton, htl]
        · exact hmd
        · show L.img x1.env = a.a.E
          rw [henv1]; exact henv
        · intro M hM
          rcases List.mem_append.1 hM with hM | hM
          · exact ((hres M hM).ext hgext).ext hext1
          · rw [List.mem_singleton] at hM
            subst hM
            exact MajFacts.res hwf ⟨hout.1, hout.2.1⟩ (hgext.trans hext1) hmroom hmctors
      · simp only [KeyMem, FrameCells]
        rw [← ConLecheX86.Prove.F11.G4.P4.kparts_succ a.a.K a.a.kw p.g.i (by have := hkeys.1; lia), List.flatten_append, List.flatten_cons, List.flatten_nil,
          List.append_nil, pointsToWords64_append, hfl, show 8 * (8 * p.g.i) = 64 * p.g.i by lia, ← Nat.sub_sub]
        refine SepProp.Satisfies.mono (sepConj_mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
            (ConLecheX86.Prove.F11.G4.P4.frame24 _ (BitVec.setWidth 32 w0) (by decide))))))))
          (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
            (ConLecheX86.Prove.F11.G4.P4.seg_close a.a p.g.msd p.g.tms p.m p.tm a.rt p.g.rt p.rt rt1 c avs p.m.nPc (by lia) hmn
              ⟨htmok0, htmpf0, htmnf0, hmpf, hmnf, hgrt, hrt1⟩ hr0))))))))))) ?_
        rw [htm, words8 (a.a.O + BitVec.ofNat 64 (64 * p.g.i)), ← hr13, ← htd]
        simp only [IAt, Leaf.fkcSig, Leaf.ListCells, Bool.false_eq_true, ↓reduceIte,
          X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp] at hm
        simp only [IbList] at hm ⊢
        rw [show s.regs.rsp.toBitVec + 32#64 + BitVec.ofNat 64 4 = s.regs.rsp.toBitVec + 36#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        xsep hm
      · exact ConLecheX86.Prove.F11.G4.P4.meas_next _ _ _ hlt (by lia)

end ConLecheX86.F2.Prove.F11.G4.P4
