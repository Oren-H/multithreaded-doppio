import ConLecheX86.F2.Prove.F11.Iota.PartsAtCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsAtCode
import ConLecheX86.F2.Prove.F11.Iota.PartsAtForms
import ConLecheX86.F2.Prove.F11.Iota.PartsAtModel
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevels
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsCode
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.PA
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PA

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Leaf (LiveLs u32s)
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)
open ConLecheX86.F2.Prove.F11.Iota.IotaPartsAtB (code)

variable [XHost] (T : TierI) (L : EnvLink T.V)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem r_bv {k : Nat} (hk : XInfixAt code k) (nd n3 : Nat) (h3 : 112 + n3 ≤ nd)
    (hbv : (mkBVarK T n3).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (a : IArgs T PA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (lvls : Handle) (bvs : List Handle) :
    (cuts T L nd a R ra t).Region ((iotaPartsAtLL T L nd).Outcome 0 a R ra t) (.bv g lvls bvs) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo, henv,
    hka, hext, hφ, hext_pk, hq1, hq2, hroom, hwl, hcnP, hmI, hrP, hnF⟩, hnest, hrbp, hlen, hrt, hw4, hw5, hw6, hcont, hlv,
    hlive⟩ := hpre
  obtain ⟨⟨-, -, -, -, hφt, hlim, hneed, -⟩, -⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs104 : s.regs.rsp.toBitVec.toNat + 104 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 104) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hn32 : min (aCnP T a) (aRP T a) < 2 ^ 32 := by lia
  have hrbp' : s.regs.rbp.toBitVec = BitVec.ofNat 64 bvs.length := by
    apply BitVec.eq_of_toNat_eq; rw [hrbp, BitVec.toNat_ofNat]; lia
  have hts : t.regs.rsp.toBitVec - 104#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 104) (by lia)
  rw [hts] at hsr hsw
  have hrl : a.rt.toNat + 72 ≤ a.rl.toNat := by have := hroom.le2; lia
  have hr48 := rec_rd hra hrbx hrl 48 (by lia)
  have hr40 := rec_rd hra hrbx hrl 40 (by lia)
  delta FrameA FrameB RoomU LPart
  rw [words9 hrbx.symm hwl, RecC, hw5, hw6]
  have hr8 : round8 (4 * min (aCnP T a) (aRP T a)) ≥ 4 * min (aCnP T a) (aRP T a) := by unfold round8; lia
  have hgrt := g.rt.isLt
  xrun hk
  ·
    rename_i hc
    have hge : ¬ bvs.length < min (aCnP T a) (aRP T a) := by
      rw [hrbp'] at hc
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hc
      lia
    have hmin : bvs.length = min (aCnP T a) (aRP T a) := by lia
    have hrun := hcont bvs g.σ (@bvRest_done RState T.I _ _ _ _ g.σ hge)
    xcut (.pd g lvls bvs)
    · exact ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo, henv,
        hka, hext, hφ, hext_pk, hq1, hq2, hroom, hwl, hcnP, hmI, hrP, hnF⟩, hw4, by rw [hw6, hmin], hw5, hrun, hlv, hlive⟩
    · delta FrameA FrameB RoomU ParL LChunk
      rw [words9 hrbx.symm hwl, RecC, hw5, hw6]
      simp only [sepConj_assoc, sepConj_pure_left_comm]
      refine sat_pure_intro (by rw [hrt, hmin]) ?_
      rw [show round8 (4 * bvs.length) - 4 * bvs.length = round8 (4 * min (aCnP T a) (aRP T a)) - 4 * bvs.length
        by rw [hmin]]
      xsep hm
    · show 3 < 4 + (min (aCnP T a) (aRP T a) - bvs.length)
      lia
  ·
    rename_i hc
    have hlt : bvs.length < min (aCnP T a) (aRP T a) := by
      rw [hrbp'] at hc
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hc
      lia
    have hrdi : (BitVec.ofNat 64 (aRP T a) - s.regs.rbp.toBitVec - 1#64).toNat = aRP T a - 1 - bvs.length := by
      rw [hrbp']
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      lia
    have e4 : (g.q + s.regs.rbp.toBitVec * 4#64).toNat = g.q.toNat + 4 * bvs.length := by
      rw [BitVec.toNat_add, BitVec.toNat_mul, hrbp, show (4#64 : BitVec 64).toNat = 4 from rfl]
      lia
    have haddr : g.q + BitVec.ofNat 64 (4 * bvs.length) = g.q + s.regs.rbp.toBitVec * 4#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [e4, BitVec.toNat_add, BitVec.toNat_ofNat]
      lia
    have hsz : round8 (4 * min (aCnP T a) (aRP T a)) - 4 * bvs.length =
        4 + (round8 (4 * min (aCnP T a) (aRP T a)) - 4 * bvs.length - 4) := by lia
    have hwr : WrOK (g.q + s.regs.rbp.toBitVec * 4#64) 4 :=
      room_wr hra (by rw [e4]; lia) (by rw [e4]; have := hroom.le2; lia)
    xcallK hbv with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ⟨aRP T a - 1 - bvs.length⟩⟩ : KArgs T.V N1)
      (frame := F1)
    case hmem =>
      rw [haddr, hsz, memRegion_split _ 4 _ (by lia)]
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs => exact hrdi
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + n3 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hka
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · simp only [← sepConj_assoc] at hm'; exact any_frame hm'
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      have hgeo1' : KGeom T.V g.x x1 := hgeo1
      have hext1' : g.σ.store.Ext σ1.store := hext1
      have hext1'_pk := hext1_pk
      have hφ1' : φ1 ≤ g.φ := hφ1
      obtain ⟨hrax, hlv1⟩ := hres1
      have hM : @internBVarEF2 RState T.I (aRP T a - 1 - bvs.length) g.σ = .ok (v1, σ1) := hm1
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      xrun hk
      xcut (.bv ⟨σ1, x1, φ1, g.rt, g.w, g.q⟩ lvls (bvs ++ [v1]))
      · refine ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩,
          hal, hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1'), hgeo1'.2.2.1.trans henv, hka.of_geom hgeo1',
          hext.trans hext1', Nat.le_trans hφ1' hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1' hext_pk hext1'_pk), hq1, hq2, hroom, hwl, hcnP, hmI, hrP, hnF⟩, hnest, ?_, ?_, hrt, hw4,
          hw5, hw6, ?_, Leaf.LiveLs.ext hext1' hlv, ?_⟩
        · show (s.regs.rbp.toBitVec + 1#64).toNat = (bvs ++ [v1]).length
          rw [List.length_append, List.length_singleton, BitVec.toNat_add, hrbp,
            show (1#64 : BitVec 64).toNat = 1 from rfl]
          lia
        · simp only [List.length_append, List.length_singleton]; lia
        · intro v σ' h
          apply hcont v σ'
          rw [@bvRest_step RState T.I _ _ _ _ _ _ _ hlt hM]
          simpa only [List.length_append, List.length_singleton] using h
        · intro h hh
          rcases List.mem_append.mp hh with h' | h'
          · exact LiveE.ext hext1' (hlive _ h')
          · rw [List.mem_singleton.mp h']; exact hlv1
      · have hval : BitVec.ofNat 32 v1 = BitVec.setWidth 32 s1.regs.rax.toBitVec := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, ← hrax]; rfl
        have haddr2 : g.q + BitVec.ofNat 64 (4 * (bvs.length + 1)) = g.q + s.regs.rbp.toBitVec * 4#64 + 4#64 := by
          have e5 : (g.q + s.regs.rbp.toBitVec * 4#64 + 4#64).toNat = g.q.toNat + 4 * bvs.length + 4 := by
            rw [BitVec.toNat_add, e4, show (4#64 : BitVec 64).toNat = 4 from rfl]
            lia
          apply BitVec.eq_of_toNat_eq
          rw [e5, BitVec.toNat_add, BitVec.toNat_ofNat]
          lia
        have hsz2 : round8 (4 * min (aCnP T a) (aRP T a)) - 4 * (bvs.length + 1) =
            round8 (4 * min (aCnP T a) (aRP T a)) - 4 * bvs.length - 4 := by lia
        delta FrameA FrameB RoomU LPart
        dsimp only
        rw [words9 hrbx.symm hwl, RecC, hw5, hw6]
        rw [show u32s (bvs ++ [v1]) = u32s bvs ++ [BitVec.ofNat 32 v1] by simp [u32s], IbList,
          WordList.words32_append, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, List.length_map, List.length_append,
          List.length_singleton, haddr, haddr2, hsz2, hval, sepConj_emp]
        simp only [IbList] at hm
        xsep hm
      · show 4 + (min (aCnP T a) (aRP T a) - (bvs ++ [v1]).length) < 4 + (min (aCnP T a) (aRP T a) - bvs.length)
        simp only [List.length_append, List.length_singleton]
        lia

end ConLecheX86.F2.Prove.F11.Iota.PA
