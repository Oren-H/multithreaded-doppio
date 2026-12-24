import ConLecheX86.F2.Prove.F11.NestState.CtorNfKC
import ConLecheX86.F2.Prove.F11.NestState.CtorNfTy
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53
import ConLecheX86.F2.Prove.F11.G4T.K53Erase
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.NctxCode
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.F11.NestN.NctxRoom
import ConLecheX86.F2.Prove.F11.NestState.CtorNfC
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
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
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.NestSt.CtorNf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestSt ConLecheX86.Prove.F11.NestSt.CtorNf

open_if_ns ConLecheX86.Prove.F11.Replace
open_if_ns ConLecheX86.F2.Prove.F11.Replace
open ConLecheX86.Prove.F11.Nest (NctxFix ProgRO FrameCells NFrame NsCells NsAcc NfsChain KChain)
open ConLecheX86.Prove.F11.NestState.Code
open ConLecheX86.F2.Prove.F11.G4T.K53Erase (mapM_take_succ mapM_take_zero ibList_snoc round8_le le_round8 round8_mod
  words64_region hsRO_intro wpS_sepExists wpS_pureL region40)

variable (T : TierI) [XHost]

theorem r_tyK {k : Nat} (hk : XInfixAt nfCode k) {nd ndr : Nat} (hnd : 96 + ndr ≤ nd)
    (hr : (rfvK T ndr).Meets 0 (Kraken.Labels.label! "ib_replace_fvars"))
    (x : IArgs T NfA) (R : SepProp) (ra : Int64) (t : MachineData) (vs : List Handle) (σi : RState)
    (xi : KImg T.V) (φi : Nat) (fw : List (BitVec 64)) (dsw : List (BitVec 32)) :
    (cuts T nd x R ra t).Region ((ctorNfKC T nd).Outcome 0 x R ra t) (.ty vs σi xi φi fw dsw) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, hok, hfix, hn⟩ := hpre
  have ht88 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 88#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [LoopMem, CellMem, FrameOpen, NsCells]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine wpS_sepExists fun kh => wpS_sepExists fun ah => wpS_sepExists fun nh => wpS_sepExists fun nn => ?_
  simp only [sepConj_assoc]
  simp only [sepConj_pure_left_comm]
  refine wpS_pureL fun hnn => ?_
  have hneed := hfix.need
  obtain ⟨hsr, hsw⟩ := hfix.area.guard (slack := 88) (by lia)
  have e88 : t.regs.rsp.toBitVec - BitVec.ofNat 64 88 = s.regs.rsp.toBitVec := by rw [hsp]
  rw [e88] at hsr hsw
  rw [ht88]
  xnormt
  xrunH hk
  obtain ⟨_, hregA, hregB, hregC, hregD, hregE, hregF, hregG, hregH, hregI, hregJ⟩ := hfix.regs
  have hregK := hfix.nsroom.size_lt
  have hlive : LiveE σi.store x.a.closed := hregF.ext hok.ext
  have hfok : FvMapOK σi.store (fmap x.a) := fvMapOK_ext hok.ext hregJ
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hfix.area.below (n := 96) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  have hsp88 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 88 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  xcallK hr with (⟨x.S, x.B, x.fe, xi, σi, φi, false, x.lo, x.lim,
      ⟨s.regs.rsp.toBitVec, fmap x.a, x.a.closed⟩⟩ : KArgs T.V RFA) (frame := F1)
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    xent
  case h14 => show s.regs.r14.toBitVec = x.S; rw [h14]; exact hfix.S
  case h15 => show s.regs.r15.toBitVec = x.B; rw [h15]; exact hfix.B
  case hregs =>
    refine ⟨rfl, ?_, hlive, hfok⟩
    show (BitVec.ofNat 64 x.a.closed).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  case hrep => exact hok.rep
  case hn => exact Nat.le_trans hok.φle hfix.top
  case htop => exact Nat.le_trans hok.φle hfix.top
  case hlo => exact hfix.slack
  case hneed => show x.lo.toNat + ndr + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hfix.acc.of_geom hok.geo
  case hxacc => trivial
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; have := hfix.al; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl ?_)
    refine (out_eqK T nd x R ra t _).mpr ?_
    refine ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T (st := s') hg' ?_ ?_ hkept ?_
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · iterate 32 apply any_absorb
      exact hm'
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    obtain ⟨hrax, hlv1⟩ := hres1
    have hfw : (x.a.F ↦₆₄* fw) = (x.a.F ↦₆₄ x.a.C) ∗ ((x.a.F + 8#64) ↦₆₄* fw.tail) := by
      have hl := hfix.frame.len
      have hw0 := hfix.frame.w0
      match fw, hl, hw0 with
      | w0 :: fwt, _, hw0 =>
        rw [pointsToWords64_cons]
        rw [show w0 = x.a.C from hw0]
        rfl
    have hFrd : RdOK s.regs.rbx.toBitVec 128 := by rw [hbx]; exact hfix.frame.rd
    have hNs : WrOK (x.a.C + 88#64) 32 := hfix.nsacc
    have hroom' := hfix.room'
    have hle8 := le_round8 (40 + 4 * x.a.fr.ds.length)
    have hRw : WrOK s.regs.rbp.toBitVec 40 := by
      rw [hbp]
      refine hfix.racc.2.2.2.within ?_
      simp only [BitVec.sub_self, BitVec.toNat_ofNat]
      lia
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    rw [hfw, ← hbx, ← hbp]
    xrunH hk
    xend
    have hgeo1' : KGeom T.V xi x1 := hgeo1
    have hext1' : σi.store.Ext σ1.store := hext1
    have hext1'_pk := hext1_pk
    have hφ1' : φ1 ≤ φi := hφ1
    have hrax' : s1.regs.rax.toBitVec.toNat = v1 := hrax
    have hv32 : v1 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hlv1
    have hrun : x.a.fr.ds.mapM (fun b => @replaceFVarsF2 RState T.I (fmap x.a) b) x.σ = .ok (vs, σi) := by
      have := hok.run; rwa [List.take_of_length_le (by lia)] at this
    have hmod := model_ok T x.a hrun hm1
    have hroom := hfix.room
    have hrb0 := hfix.rb0
    have hrl := x.rl.isLt
    have hrt' : (x.rt + BitVec.ofNat 64 (round8 (40 + 4 * x.a.fr.ds.length))).toNat =
        x.rt.toNat + round8 (40 + 4 * x.a.fr.ds.length) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have : round8 (40 + 4 * x.a.fr.ds.length) < 2 ^ 64 := by lia
      rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by lia)]
    have hal' : (x.rt + BitVec.ofNat 64 (round8 (40 + 4 * x.a.fr.ds.length))).toNat % 8 = 0 := by
      rw [hrt']; have := hroom.al_top; have := round8_mod (40 + 4 * x.a.fr.ds.length); lia
    have henv : x1.env = x.x.env := (hok.geo.trans hgeo1').2.2.1
    refine (out_eqK T nd x R ra t _).mpr ?_
    refine ConLecheX86.F2.Prove.F11.ibKWC.out_ret T _ σ1 x1 φ1 (x.rt + BitVec.ofNat 64 (round8 (40 + 4 * x.a.fr.ds.length))) ?_
      (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨hmod, trivial, hrep1, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T (hok.geo.trans hgeo1'), hfix.acc.of_geom (hok.geo.trans hgeo1'),
        hok.ext.trans hext1', Nat.le_trans hφ1' hok.φle, (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hok.ext) hext1' hok.ext_pk hext1'_pk), by lia,
        ⟨by have := hroom.le1; lia, by lia, hal', hroom.al_lim⟩⟩ henv ?_
    · show s.regs.rsp.toBitVec + 96#64 = t.regs.rsp.toBitVec + 8#64
      rw [ht88]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    ·
      have hrt0 : x.rt ≠ 0#64 := by
        intro h
        have h1 := hroom.le1
        rw [h, BitVec.toNat_ofNat, Nat.zero_mod] at h1
        lia
      have hrd40 : RdOK x.rt 40 := RdOK.within_wr hfix.racc.2.2.2 (by
        simp only [BitVec.sub_self, BitVec.toNat_ofNat]; lia)
      have hwr : RdOK (x.rt + 40#64) (4 * (List.map (BitVec.ofNat 32) vs).length) :=
        RdOK.within_wr hfix.racc.2.2.2 (by
          rw [bv_add_sub_cancel_left, List.length_map, hn]; simp only [BitVec.toNat_ofNat]; lia)
      have hws : (List.map (BitVec.ofNat 32) vs).map BitVec.toNat = vs := by
        have key : ∀ l : List Handle, (∀ h ∈ l, h < 2 ^ 32) → (l.map (BitVec.ofNat 32)).map BitVec.toNat = l := by
          intro l hl
          induction l with
          | nil => rfl
          | cons a l ih =>
            simp only [List.map_cons, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (hl a (by simp)), ih (fun h hh => hl h (by simp [hh]))]
        exact key vs (fun h hh => ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.rep.1.wf2 (hok.live h hh))
      have hNN : (nn + 1#64).toNat = x.a.ns.ctorNfs.size + 1 := by
        rw [BitVec.toNat_add, hnn, BitVec.toNat_ofNat]; lia
      have hNfs : NfsOK { ctor := x.a.cv.name, lvls := x.a.fr.us, ds := vs, ty := v1 }
          [nh, BitVec.setWidth 32 (fw.getD 3 0#64) ++ BitVec.ofNat 32 x.a.cv.name, x.rt + 40#64, fw.getD 5 0#64,
            BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)] := by
        have hw3 := hfix.frame.w3
        have hw5 := hfix.frame.w5
        refine ⟨rfl, ?_, ?_, ?_, ?_⟩
        · show (BitVec.setWidth 32 (BitVec.setWidth 32 (fw.getD 3 0#64) ++ BitVec.ofNat 32 x.a.cv.name)).toNat =
            x.a.cv.name
          exact lo_join _ _ hregC
        · show (BitVec.setWidth 32 ((BitVec.setWidth 32 (fw.getD 3 0#64) ++ BitVec.ofNat 32 x.a.cv.name) >>> 32)).toNat =
            x.a.fr.us
          exact hi_join _ _ _ hregG hw3
        · show (BitVec.setWidth 32 (fw.getD 5 0#64)).toNat = vs.length
          rw [BitVec.toNat_setWidth]; lia
        · show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec))).toNat = v1
          exact lo_zext _ _ hv32 hrax'
      rw [hbp, hbx, ← hfw] at hm
      rw [hn, Nat.sub_self, memRegion_zero, emp_sepConj] at hm
      try simp only [sepConj_left_comm _ ((x.rt + 12#64) ↦₃₂ BitVec.setWidth 32 (fw.getD 3 0#64))] at hm
      try simp only [sepConj_left_comm _ ((x.rt + 8#64) ↦₃₂ BitVec.ofNat 32 x.a.cv.name)] at hm
      rw [join_u32 (x.rt + 8#64) (x.rt + 12#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))] at hm
      replace hm := sat_freeze1 (Lends.pointsTo64 _ _) hm
      try simp only [sepConj_left_comm _ (x.rt ↦₆₄ nh)] at hm
      replace hm := sat_freeze1 (Lends.pointsTo64 _ _) hm
      try simp only [sepConj_left_comm _ ((x.rt + 16#64) ↦₆₄ (x.rt + 40#64))] at hm
      replace hm := sat_freeze1 (Lends.pointsTo64 _ _) hm
      try simp only [sepConj_left_comm _ ((x.rt + 24#64) ↦₆₄ fw.getD 5 0#64)] at hm
      replace hm := sat_freeze1 (Lends.pointsTo64 _ _) hm
      try simp only [sepConj_left_comm _
        ((x.rt + 32#64) ↦₆₄ BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec))] at hm
      replace hm := sat_freeze1 (Lends.pointsTo64 _ _) hm
      try simp only [sepConj_left_comm _ (IbList (x.rt + 40#64) (List.map (BitVec.ofNat 32) vs))] at hm
      replace hm := sat_freeze1 (lends_words32 _ _) hm
      try simp only [sepConj_left_comm _ (Rfv.FvOwn s.regs.rsp.toBitVec (fmap x.a))] at hm
      replace hm := Satisfies.mono (sepConj_mono_left (fvOwn_hole_region _ _ _ _)) hm
      have hP : ConLecheX86.Prove.F11.Nest.NsRoomOK { x.a.ns with ctorNfs := x.a.ns.ctorNfs.push ⟨x.a.cv.name, x.a.fr.us, vs, v1⟩ }
          (x.rt + BitVec.ofNat 64 (round8 (40 + 4 * x.a.fr.ds.length))) :=
        hfix.nsroom.push (Nat.le_refl _) (by rw [hrt']; have := le_round8 (40 + 4 * x.a.fr.ds.length); lia)
      replace hm := (Satisfies.mono (show _ ⊢ (anyHeap ∗ anyHeap) ∗ _ by xent) hm).drop_left
      simp only [nfSig, ConLecheX86.Prove.F11.Nest.nsOutR, eq_true hP, sepConj_pure_true]
      have hT := t.regs.rsp.toBitVec.isLt
      rw [ht88, frame88 (by lia) (by lia)]
      refine Satisfies.mono (post_shapeR (PAD := memRegion (x.rt + BitVec.ofNat 64 (40 + 4 * x.a.fr.ds.length))
          (round8 (40 + 4 * x.a.fr.ds.length) - (40 + 4 * x.a.fr.ds.length)))
        (fc_intro T hfix.frame) (ns_push_intro (kh := kh) (ah := ah) hNN hrt0 hNfs hrd40 hws hwr)
        (ns_push_room (n := x.a.fr.ds.length) (by rw [List.length_map, hn]) (by lia) (by rw [hrt']; lia))) ?_
      xsep hm
end ConLecheX86.F2.Prove.F11.NestSt.CtorNf
