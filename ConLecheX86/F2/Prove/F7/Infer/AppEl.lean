import ConLecheX86.F2.Prove.F7.Infer.AppCuts
import ConLecheX86.F2.Prove.F7.Infer.AppEw
import ConLecheX86.F2.Prove.F7.Infer.AppBuf
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.Frame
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

section

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (probeT : EnvV → Bool → Handle → RM (Option Handle))

set_option maxHeartbeats 4000000 in
theorem r_el {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hdarg : (dargC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "infer_darg"))
    {nr : Nat} (hnr : nr + 512 ≤ cStackSlack)
    (hrr : (instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nr).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE) (g : G W) :
    (cuts L W K probeT n y R ra t v).Region ((bodyC L W K n).Outcome 0 y R ra t) (.el g) := by
  xenter hk
  have hR := hpre.1
  obtain ⟨⟨hbp, hsp, hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hnd16, hnd, hlim, hik, hlty, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hf, hM⟩ := hpre
  simp only [LoopMem, KCells_eq, free24] at hmem ⊢
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hok := hrep.1
  obtain ⟨-, hty3, -, hty, hty32⟩ := live_facts hok hlty
  have hty1 : s.regs.rbx.toBitVec.toNat + 2 < g.x.img.us.length := by omega
  have hwB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := h15' ▸ hacc.1.2.1
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + (g.nd - 4 * g.args.length) := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hw1 : WrOK s.regs.rsp.toBitVec 48 := harea.2.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega)
  have hw2 : WrOK s.regs.rbp.toBitVec (4 * g.args.length) := harea.2.2.within (by
    simp only [BitVec.toNat_sub]; unfold cStackSlack at hslack; omega)
  rw [← h15', ← h14']
  have hk64 : g.args.length < 2 ^ 64 := by omega
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.1 hlty
  xstep 3
  case ht =>
    rename_i hge
    have hik' : s.regs.r13.toBitVec.toNat = g.args.length := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, decide_eq_false_iff_not, Nat.not_lt] at hge
      omega
    xcut (.es g)
    case pre => exact ⟨hR, hik', by rw [hM, hik', List.drop_length, spE_nil]⟩
    case mem =>
      simp only [LoopMem, KCells_eq, free24]
      rw [← h15', ← h14']
      xsep hm
    case meas =>
      show 0 < 4294967296 * (4 * (g.args.length - s.regs.r13.toBitVec.toNat)) + (if isPi g.σ.store s.regs.rbx.toBitVec.toNat then 1 else 3)
      split <;> omega
  rename_i hlt
  have hi' : s.regs.r13.toBitVec.toNat < g.args.length := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, decide_eq_true_eq] at hlt
    exact hlt
  xstep 2
  case ht =>
    rename_i h7
    have hne := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.tag_ne7b hok hv0 h7
    xcut (.ew g)
    case pre => exact ⟨⟨hR, hf, hM⟩, hi', v0, hv0, hne⟩
    case mem =>
      simp only [LoopMem, KCells_eq, free24]
      rw [← h15', ← h14']
      xsep hm
    case meas =>
      show 4294967296 * (4 * (g.args.length - s.regs.r13.toBitVec.toNat)) + 2 <
        4294967296 * (4 * (g.args.length - s.regs.r13.toBitVec.toNat)) + (if isPi g.σ.store s.regs.rbx.toBitVec.toNat then 1 else 3)
      rw [isPi_not hv0 hne, ite_eq_right (by decide)]
      omega
  rename_i h7
  obtain ⟨dom, body, rfl⟩ := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.tag_eq7b hok hv0 h7
  obtain ⟨hld, hlb⟩ := pi_live hok.wf hv0
  have hd32 := (live_facts hok hld).2.2.2.2
  have hb32 := (live_facts hok hlb).2.2.2.2
  have h32 : ∀ a ∈ g.args, a < 2 ^ 32 := hlargs.lt32
  have ha32 : g.args.getD s.regs.r13.toBitVec.toNat 0 < 2 ^ 32 := h32 _ (getD_mem hi')
  have hla : LiveE g.σ.store (g.args.getD s.regs.r13.toBitVec.toNat 0) := hlargs.getD hi'
  have h32p : ∀ a ∈ accOf g.args 0 s.regs.r13.toBitVec.toNat, a < 2 ^ 32 := fun a ha => h32 a (accOf_mem ha)
  have hlo0 : y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  have hlo8 : y.lo.toNat + nr + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack hnr; omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := area_in harea
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; unfold cStackSlack at hslack; omega)
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; omega)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  rw [arrRRh s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args dom (Nat.zero_le _) hi' rfl, ← xcells_rr dom _ _ 0]
  xrun hk
  xcallK hKM.inferNio with (kargs W y g.x g.σ g.φ (⟨g.args.getD s.regs.r13.toBitVec.toNat 0, false, y.a.d⟩ : HFD))
    (frame := F1)
  case hmem =>
    simp only [KAt, KCells_eq]
    rw [← h14', ← h15']
    xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs =>
    exact ⟨zx_unit rfl ha32, rfl, h12, hla⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφn
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hslack
  case hneed => exact hlo0
  case hacc => exact hacc
  case hxacc =>
    trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 ta σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [KAt, KCells_eq]
    rw [← h14', ← h15']
    obtain ⟨hax1, hlv1⟩ := hres1
    have hX1 : g.σ.store.Ext σ1.store := hext1
    have hX1_pk := hext1_pk
    have hΦ1 : φ1 ≤ y.φ := Nat.le_trans hφ1 hφ
    have hm1' : (K y.fe n y.e).infer y.a.d (g.args.getD s.regs.r13.toBitVec.toNat 0) g.σ = .ok (ta, σ1) := hm1
    have hv1 : σ1.store.viewE? s.regs.rbx.toBitVec.toNat = some (.forallE dom body) := hX1.viewE? hv0
    have hpw1 := pi_word hrep1.1.arena hv1
    obtain ⟨-, hw1', -, -, -⟩ := live_facts hrep1.1 (hlty.ext hX1)
    have hwB1 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := h15' ▸ (hacc.of_geom hgeo1).1.2.1
    have hty1' : s.regs.rbx.toBitVec.toNat + 2 < x1.img.us.length := by omega
    xrun hk
    rw [hpw1.1]
    xcallK hrr with (kargs W y x1 σ1 φ1
        (⟨dom, s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64,
          (accOf g.args 0 s.regs.r13.toBitVec.toNat).map (BitVec.ofNat 32), 0⟩ : RangeA))
      (frame := F2)
    case hmem =>
      simp only [KAt, KCells_eq]
      rw [← h14', ← h15']
      xent
    case h14 => exact h14'
    case h15 => exact h15'
    case hregs =>
      refine ⟨zx_unit rfl hd32, rfl, ?_, rfl, ?_, dec_of_live hrep1.1.wf (hld.ext hX1),
        dec_of_live32 hrep1.1.wf (hlargs.ext hX1).acc h32p⟩
      · show s.regs.r13.toBitVec.toNat = _
        rw [List.length_map, accOf_length (Nat.zero_le _) (Nat.le_of_lt hi'), Nat.sub_zero]
      · show 4 * ((accOf g.args 0 _).map (BitVec.ofNat 32)).length ≤
          (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64).toNat
        rw [List.length_map, accOf_length (Nat.zero_le _) (Nat.le_of_lt hi')]
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        omega
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hΦ1 hφt
    case htop => exact Nat.le_trans hΦ1 hφt
    case hlo => exact hslack
    case hneed => exact hlo8
    case hacc => exact hacc.of_geom hgeo1
    case hxacc =>
      show RdOK _ (4 * ((accOf g.args 0 _).map (BitVec.ofNat 32)).length)
      refine RdOK.within_wr hw2 ?_
      rw [List.length_map, accOf_length (Nat.zero_le _) (Nat.le_of_lt hi')]
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
      omega
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      simp only [KAt, KCells_eq]
      rw [← h14', ← h15']
      obtain ⟨hax2, hlv2⟩ := hres2
      have hX12 : σ1.store.Ext σ2.store := hext2
      have hX2 : g.σ.store.Ext σ2.store := hX1.trans hX12
      have hX2_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hX12 hX1_pk hext2_pk
      have hG2 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) g.x x2 := hgeo1.trans hgeo2
      have hΦ2 : φ2 ≤ y.φ := Nat.le_trans hφ2 hΦ1
      have hm2' : instListRevHF2 dom (pend W g s.regs.r13.toBitVec.toNat) 0 σ1 = .ok (v2, σ2) := by
        rw [← range_model dom (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64) h32p]; exact hm2
      xrun hk
      xcallK hdarg with (kargs W y x2 σ2 φ2 (⟨g.args.getD s.regs.r13.toBitVec.toNat 0, ta, v2, y.a.d⟩ : DA))
        (frame := F3)
      case hmem =>
        simp only [KAt, KCells_eq]
        rw [← h14', ← h15']
        xent
      case h14 => exact h14'
      case h15 => exact h15'
      case hregs =>
        exact ⟨hax1, hax2, h12, zx_unit rfl ha32, hla.ext hX2, hlv1.ext hX12, hlv2⟩
      case hrep => exact hrep2
      case hn => exact Nat.le_trans hΦ2 hφn
      case htop => exact Nat.le_trans hΦ2 hφt
      case hlo => exact hslack
      case hneed => exact hlo0
      case hacc => exact hacc.of_geom hG2
      case hxacc =>
        trivial
      case harea => exact harea8
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
      case hret =>
        intro s3 b σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        simp only [KAt, KCells_eq]
        rw [← h14', ← h15']
        have hX23 : σ2.store.Ext σ3.store := hext3
        have hX3 : g.σ.store.Ext σ3.store := hX2.trans hX23
        have hX3_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hX23 hX2_pk hext3_pk
        have hG3 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) g.x x3 := hG2.trans hgeo3
        have hΦ3 : φ3 ≤ y.φ := Nat.le_trans hφ3 hΦ2
        have hv3 : σ3.store.viewE? s.regs.rbx.toBitVec.toNat = some (.forallE dom body) := hX3.viewE? hv0
        have hpw3 := pi_word hrep3.1.arena hv3
        obtain ⟨-, hw3, -, -, -⟩ := live_facts hrep3.1 (hlty.ext hX3)
        have hwB3 : RdOK s.regs.r15.toBitVec (4 * x3.img.us.length) := h15' ▸ (hacc.of_geom hG3).1.2.1
        have hty3 : s.regs.rbx.toBitVec.toNat + 2 < x3.img.us.length := by omega
        xrun hk
        case ht =>
          xend
          exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept (end_any hm (by xent))
        rename_i hb0
        have hbt : b = true := resB_true hres3 hb0
        subst hbt
        have hm3' : defeqArgH (K y.fe n y.e) y.fe y.a.d (g.args.getD s.regs.r13.toBitVec.toNat 0) ta v2 σ2 = .ok (true, σ3) := hm3
        have hr13 : (s.regs.r13.toBitVec + 1#64).toNat = s.regs.r13.toBitVec.toNat + 1 := add1_toNat (by omega)
        have hbody : (BitVec.setWidth 64 (x3.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = body := zx_unit hpw3.2 hb32
        xcut (.el ⟨g.args, g.nd, σ3, x3, φ3⟩)
        case pre =>
          refine ⟨⟨hbp, hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
            hnd16, hnd, hlim, ?_, ?_, hlargs.ext hX3, hrep3,
            hgeo.trans hG3, hext.trans hX3, hΦ3, ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hX3 hext_pk hX3_pk, hacc.of_geom hG3⟩, hf, ?_⟩
          · show (s.regs.r13.toBitVec + 1#64).toNat ≤ g.args.length
            rw [hr13]; omega
          · show LiveE σ3.store (BitVec.setWidth 64 (x3.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat
            rw [hbody]; exact hlb.ext hX3
          · show _ = spE W K n y (BitVec.setWidth 64 (x3.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat
              (pend W ⟨g.args, g.nd, σ3, x3, φ3⟩ (s.regs.r13.toBitVec + 1#64).toNat)
              (g.args.drop (s.regs.r13.toBitVec + 1#64).toNat) σ3
            rw [hbody, hr13, hM, drop_consD hi', spE_pi hv0 hm1' hm2' hm3']
            simp only [pend]
            rw [accOf_pushD (Nat.zero_le _) hi']
        case mem =>
          simp only [LoopMem, KCells_eq, free24]
          rw [← h15', ← h14', arrRRh s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args dom (Nat.zero_le _) hi' rfl,
            ← xcells_rr dom _ _ 0]
          xsep hm
        case meas =>
          have hle : (if isPi σ3.store (BitVec.setWidth 64 (x3.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat then 1 else 3) ≤ 3 := by split <;> omega
          show 4294967296 * (4 * (g.args.length - (s.regs.r13.toBitVec + 1#64).toNat)) +
              (if isPi σ3.store (BitVec.setWidth 64 (x3.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat then 1 else 3) <
            4294967296 * (4 * (g.args.length - s.regs.r13.toBitVec.toNat)) + (if isPi g.σ.store s.regs.rbx.toBitVec.toNat then 1 else 3)
          rw [hr13, isPi_of hv0, ite_eq_left rfl]
          omega

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
