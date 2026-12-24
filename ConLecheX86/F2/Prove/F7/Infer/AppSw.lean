import ConLecheX86.Hand.Prove.F7.Infer.LoopTests
import ConLecheX86.F2.Prove.F7.Infer.AppPlain
import ConLecheX86.F2.Prove.F7.Infer.AppCuts
import ConLecheX86.F2.Prove.F7.Infer.AppFree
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
theorem r_sw {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    {nr : Nat} (hnr : nr + 512 ≤ cStackSlack)
    (hrr : (instRevRangeCK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nr).Meets 0 (Kraken.Labels.label! "inst_rev_range_c"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE) (g : G W) :
    (cuts L W K probeT n y R ra t v).Region ((bodyC L W K n).Outcome 0 y R ra t) (.sw g) := by
  xenter hk
  obtain ⟨⟨hbp, hsp, hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hnd16, hnd, hlim, hik, hlty, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hf, hM, hi', v0, hv0, hne⟩ := hpre
  simp only [LoopMem, KCells_eq, free24] at hmem ⊢
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hok := hrep.1
  obtain ⟨-, -, -, -, hty32⟩ := live_facts hok hlty
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + (g.nd - 4 * g.args.length) := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hw1 : WrOK s.regs.rsp.toBitVec 48 := harea.2.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega)
  have hw2 : WrOK s.regs.rbp.toBitVec (4 * g.args.length) := harea.2.2.within (by
    simp only [BitVec.toNat_sub]; unfold cStackSlack at hslack; omega)
  rw [← h15', ← h14']
  have h32 : ∀ a ∈ g.args, a < 2 ^ 32 := hlargs.lt32
  have ha32 : g.args.getD s.regs.r13.toBitVec.toNat 0 < 2 ^ 32 := h32 _ (getD_mem hi')
  rw [arrRRh s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args s.regs.rbx.toBitVec.toNat (Nat.zero_le _) hi' rfl,
    ← xcells_rr s.regs.rbx.toBitVec.toNat _ _ 0]
  have h32p : ∀ a ∈ accOf g.args 0 s.regs.r13.toBitVec.toNat, a < 2 ^ 32 := fun a ha => h32 a (accOf_mem ha)
  have hlo0 : y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  have hlo8 : y.lo.toNat + nr + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack hnr; omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := area_in harea
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; unfold cStackSlack at hslack; omega)
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; omega)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  xrun hk
  xcallK hrr with (kargs W y g.x g.σ g.φ
      (⟨s.regs.rbx.toBitVec.toNat, s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64,
        (accOf g.args 0 s.regs.r13.toBitVec.toNat).map (BitVec.ofNat 32), 0⟩ : RangeA))
      (frame := F1)
  case hmem =>
    simp only [KAt, KCells_eq]
    rw [← h14', ← h15']
    xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs =>
    refine ⟨⟨zx32 rfl hty32, rfl, ?_, rfl, ?_, dec_of_live hok.wf hlty,
      dec_of_live32 hok.wf hlargs.acc h32p⟩, hf.toPlainArgs.cs h32p, Or.inl rfl⟩
    · show s.regs.r13.toBitVec.toNat = _
      rw [List.length_map, accOf_length (Nat.zero_le _) (Nat.le_of_lt hi'), Nat.sub_zero]
    · show 4 * ((accOf g.args 0 _).map (BitVec.ofNat 32)).length ≤
        (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64).toNat
      rw [List.length_map, accOf_length (Nat.zero_le _) (Nat.le_of_lt hi')]
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      omega
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφt
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hslack
  case hneed => exact hlo8
  case hacc => exact hacc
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
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [KAt, KCells_eq]
    rw [← h14', ← h15']
    obtain ⟨hax1, hlv1⟩ := hres1
    have hX1 : g.σ.store.Ext σ1.store := hext1
    have hX1_pk := hext1_pk
    have hΦ1 : φ1 ≤ y.φ := Nat.le_trans hφ1 hφ
    have hm1' : instListRevHF2 s.regs.rbx.toBitVec.toNat (pend W g s.regs.r13.toBitVec.toNat) 0 g.σ
        = .ok (v1, σ1) := by
      rw [← range_model s.regs.rbx.toBitVec.toNat (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64) h32p]
      exact hm1
    have hv132 : v1 < 2 ^ 32 := hlv1.lt32 hrep1.1.wf
    xrun hk
    xcut (.swt ⟨g.args, g.nd, σ1, x1, φ1⟩ v1)
    case pre =>
      refine ⟨⟨hbp, hsp, rfl, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
        hnd16, hnd, hlim, hik, hlty.ext hX1, hlargs.ext hX1, hrep1, hgeo.trans hgeo1, hext.trans hX1, hΦ1,
        ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hX1 hext_pk hX1_pk, hacc.of_geom hgeo1⟩, hf.toPlainArgs.ext hlargs hX1 x1 φ1, hi', hax1, hlv1, ?_⟩
      intro w dom body σ₂ h2 hw
      refine ⟨fun h0 ta σ₃ σ₄ h3 h4 => ?_, fun h0 => ?_⟩
      · rw [hM, drop_consD hi']
        exact spW_npi hv0 hne hm1' h2 hw h0 h3 h4
      · rw [hM, drop_consD hi']
        exact spW_npi_open hv0 hne hm1' h2 hw h0
    case mem =>
      simp only [LoopMem, KCells_eq, free24]
      rw [← h15', ← h14', arrRRh s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args s.regs.rbx.toBitVec.toNat (Nat.zero_le _)
        hi' rfl, ← xcells_rr s.regs.rbx.toBitVec.toNat _ _ 0]
      xsep hm
    case meas =>
      show 4294967296 * (4 * (g.args.length - s.regs.r13.toBitVec.toNat) + 1) < 4294967296 * (4 * (g.args.length - s.regs.r13.toBitVec.toNat) + 2)
      omega

set_option maxHeartbeats 4000000 in
/-- From the built type: its weak head normal form, an arrow; the argument's type and its check; the loop's head. -/
theorem r_swt {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hdarg : (dargC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "infer_darg"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE) (g : G W) (ty' : Handle) :
    (cuts L W K probeT n y R ra t v).Region ((bodyC L W K n).Outcome 0 y R ra t) (.swt g ty') := by
  xenter hk
  obtain ⟨⟨hbp, hsp, hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hnd16, hnd, hlim, hik, hlty, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hf, hi', hax1, hlv1, hM⟩ := hpre
  simp only [LoopMem, KCells_eq, free24] at hmem ⊢
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hok := hrep.1
  obtain ⟨-, -, -, -, hty32⟩ := live_facts hok hlty
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + (g.nd - 4 * g.args.length) := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hw1 : WrOK s.regs.rsp.toBitVec 48 := harea.2.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega)
  have hw2 : WrOK s.regs.rbp.toBitVec (4 * g.args.length) := harea.2.2.within (by
    simp only [BitVec.toNat_sub]; unfold cStackSlack at hslack; omega)
  rw [← h15', ← h14']
  have h32 : ∀ a ∈ g.args, a < 2 ^ 32 := hlargs.lt32
  have ha32 : g.args.getD s.regs.r13.toBitVec.toNat 0 < 2 ^ 32 := h32 _ (getD_mem hi')
  rw [arrRRh s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args s.regs.rbx.toBitVec.toNat (Nat.zero_le _) hi' rfl,
    ← xcells_rr s.regs.rbx.toBitVec.toNat _ _ 0]
  have h32p : ∀ a ∈ accOf g.args 0 s.regs.r13.toBitVec.toNat, a < 2 ^ 32 := fun a ha => h32 a (accOf_mem ha)
  have hlo0 : y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := area_in harea
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; unfold cStackSlack at hslack; omega)
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; omega)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hv132 : ty' < 2 ^ 32 := hlv1.lt32 hrep.1.wf
  xrun hk
  xcallK hKM.whnf with (kargs W y g.x g.σ g.φ (⟨ty', y.a.d⟩ : HD)) (frame := F2)
  case hmem =>
    simp only [KAt, KCells_eq]
    rw [← h14', ← h15']
    xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs => exact ⟨zx32 hax1 hv132, h12, hlv1⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφn
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hslack
  case hneed => exact hlo0
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s2 wv σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    simp only [KAt, KCells_eq]
    rw [← h14', ← h15']
    obtain ⟨hax2, hlv2⟩ := hres2
    have hX2 : g.σ.store.Ext σ2.store := hext2
    have hX2_pk := hext2_pk
    have hG02 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) g.x x2 := hgeo2
    have hΦ2 : φ2 ≤ y.φ := Nat.le_trans hφ2 hφ
    have hm2' : (K y.fe n y.e).whnf y.a.d ty' g.σ = .ok (wv, σ2) := hm2
    obtain ⟨-, hwv3, -, -, hwv32⟩ := live_facts hrep2.1 hlv2
    have hwB2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := h15' ▸ (hacc.of_geom hG02).1.2.1
    have hax2' : s2.regs.rax.toBitVec.toNat = wv := hax2
    have hrax32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := by rw [hax2']; exact hwv32
    have hraxl : s2.regs.rax.toBitVec.toNat < x2.img.us.length := by rw [hax2']; omega
    have hlaσ2 : LiveE σ2.store (g.args.getD s.regs.r13.toBitVec.toNat 0) :=
      (hlargs.getD hi').ext hX2
    obtain ⟨vw, hvw⟩ := Option.isSome_iff_exists.1 hlv2
    have hrbx : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = wv := zx32 hax2' hwv32
    have hdl : (g.args.drop s.regs.r13.toBitVec.toNat).length = g.args.length - s.regs.r13.toBitVec.toNat := List.length_drop ..
    have hbp2 := stretch_bp (r := s.regs.r13.toBitVec) hbp hnd (by omega) hik rfl
    have hnd2 : 4 * (g.args.drop s.regs.r13.toBitVec.toNat).length + 48 ≤ g.nd := by rw [hdl]; omega
    have hik2 : 1 ≤ (g.args.drop s.regs.r13.toBitVec.toNat).length := by rw [hdl]; omega
    have hw8 : WrOK (s.regs.rsp.toBitVec + 8#64) 8 := hw1.within (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hw4 : WrOK (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64) 4 := hw2.within (by
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega)
    have ff := stretch (sp := s.regs.rsp.toBitVec) (bp := s.regs.rbp.toBitVec) (r := s.regs.r13.toBitVec) (nd := g.nd) (g.args.map (BitVec.ofNat 32)) (List.length_map ..)
      (by omega) hnd (by omega) hik rfl
    rw [arrRRh s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args s.regs.rbx.toBitVec.toNat (Nat.zero_le _) hi' rfl,
      ← xcells_rr s.regs.rbx.toBitVec.toNat _ _ 0, ← List.map_drop (i := s.regs.r13.toBitVec.toNat), stretch_cons _ hi'] at ff
    xstep 3
    case ht =>
      xend
      exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept (end_any hm (by xent))
    rename_i h7
    rw [hax2'] at h7
    obtain ⟨dom, body, rfl⟩ := tag_eq7 hrep2.1.arena hvw h7
    xstep 4
    rw [stretch_len (by omega) hik rfl]
    refine wpS_ent (entails_trans (by xent) (sepConj_mono_left ff)) ?_
    xrun hk
    · rename_i h0
      rw [hrbx] at h0
      have hl0 : σ2.store.lbr wv ≠ 0 := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_ne_zero16 hrep2.1 hvw h0
      xcut (.el ⟨g.args.drop s.regs.r13.toBitVec.toNat, g.nd, σ2, x2, φ2⟩)
      case pre =>
        refine ⟨⟨hbp2, hsp, rfl, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
          hnd16, hnd2, hlim, Nat.zero_le _, ?_, (hlargs.ext hX2).drop _, hrep2,
          hgeo.trans hG02, hext.trans hX2, hΦ2, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hX2 hext_pk hX2_pk), hacc.of_geom hG02⟩, hf.full, ?_⟩
        · show LiveE σ2.store (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat
          rw [hrbx]; exact hlv2
        · show _ = spE W K n y (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat
            (pend W ⟨g.args.drop s.regs.r13.toBitVec.toNat, g.nd, σ2, x2, φ2⟩ 0) ((g.args.drop s.regs.r13.toBitVec.toNat).drop 0) σ2
          simp only [pend]
          rw [accOf_self, hrbx, List.drop_zero, drop_consD hi', (hM hm2' hvw).2 hl0]
      case mem =>
        simp only [LoopMem, KCells_eq, free24]
        rw [← h15', ← h14', stretch_cons _ hi', hdl]
        xsep hm
      case meas =>
        show 4294967296 * (4 * ((g.args.drop s.regs.r13.toBitVec.toNat).length - 0)) + (if isPi σ2.store _ then 1 else 3) <
          4294967296 * (4 * (g.args.length - s.regs.r13.toBitVec.toNat) + 1)
        rw [hdl]
        split <;> omega
    rename_i h0
    rw [hrbx] at h0
    have hl0 : σ2.store.lbr wv = 0 := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_zero16 hrep2.1 hvw h0
    obtain ⟨hld, hlb⟩ := pi_live hrep2.1.wf hvw
    have hd32 := (live_facts hrep2.1 hld).2.2.2.2
    have hb32 := (live_facts hrep2.1 hlb).2.2.2.2
    have hrbx32 : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat < 2 ^ 32 := by
      rw [hrbx]; exact hwv32
    xcallK hKM.inferNio with (kargs W y x2 σ2 φ2 (⟨g.args.getD s.regs.r13.toBitVec.toNat 0, false, y.a.d⟩ : HFD))
      (frame := F3)
    case hmem =>
      simp only [KAt, KCells_eq]
      rw [← h14', ← h15']
      xent
    case h14 => exact h14'
    case h15 => exact h15'
    case hregs => exact ⟨zx_unit rfl ha32, rfl, h12, hlaσ2⟩
    case hrep => exact hrep2
    case hn => exact Nat.le_trans hΦ2 hφn
    case htop => exact Nat.le_trans hΦ2 hφt
    case hlo => exact hslack
    case hneed => exact hlo0
    case hacc => exact hacc.of_geom hG02
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s3 ta σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
      simp only [KAt, KCells_eq]
      rw [← h14', ← h15']
      obtain ⟨hax3, hlv3⟩ := hres3
      have hX3 : σ2.store.Ext σ3.store := hext3
      have hX3_pk := hext3_pk
      have hG03 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) g.x x3 := hG02.trans hgeo3
      have hΦ3 : φ3 ≤ y.φ := Nat.le_trans hφ3 hΦ2
      have hm3' : (K y.fe n y.e).infer y.a.d (g.args.getD s.regs.r13.toBitVec.toNat 0) σ2 = .ok (ta, σ3) := hm3
      have hta32 : ta < 2 ^ 32 := hlv3.lt32 hrep3.1.wf
      have hv3 : σ3.store.viewE? wv = some (.forallE dom body) := hX3.viewE? hvw
      have hpw3 := pi_word hrep3.1.arena hv3
      obtain ⟨-, hwv3', -, -, -⟩ := live_facts hrep3.1 (hlv2.ext hX3)
      have hwB3 : RdOK s.regs.r15.toBitVec (4 * x3.img.us.length) := h15' ▸ (hacc.of_geom hG03).1.2.1
      have hrbxl : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat + 2 < x3.img.us.length := by
        rw [hrbx]; omega
      xrun hk
      rw [hrbx, hpw3.1]
      xcallK hdarg with (kargs W y x3 σ3 φ3 (⟨g.args.getD s.regs.r13.toBitVec.toNat 0, ta, dom, y.a.d⟩ : DA))
        (frame := F4)
      case hmem =>
        simp only [KAt, KCells_eq]
        rw [← h14', ← h15']
        xent
      case h14 => exact h14'
      case h15 => exact h15'
      case hregs => exact ⟨zx32 hax3 hta32, zx_unit rfl hd32, h12, zx_unit rfl ha32, hlaσ2.ext hX3, hlv3, hld.ext hX3⟩
      case hrep => exact hrep3
      case hn => exact Nat.le_trans hΦ3 hφn
      case htop => exact Nat.le_trans hΦ3 hφt
      case hlo => exact hslack
      case hneed => exact hlo0
      case hacc => exact hacc.of_geom hG03
      case hxacc => trivial
      case harea => exact harea8
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
      case hret =>
        intro s4 b σ4 x4 φ4 hm4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
        simp only [KAt, KCells_eq]
        rw [← h14', ← h15']
        have hX4 : σ3.store.Ext σ4.store := hext4
        have hX4_pk := hext4_pk
        have hG04 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) g.x x4 := hG03.trans hgeo4
        have hΦ4 : φ4 ≤ y.φ := Nat.le_trans hφ4 hΦ3
        have hX04 : g.σ.store.Ext σ4.store := (hX2.trans hX3).trans hX4
        have hX04_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hX2.trans hX3) hX4 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hX3 hX2_pk hX3_pk) hX4_pk)
        have hv4 : σ4.store.viewE? wv = some (.forallE dom body) := hX4.viewE? hv3
        have hpw4 := pi_word hrep4.1.arena hv4
        obtain ⟨-, hwv4, -, -, -⟩ := live_facts hrep4.1 ((hlv2.ext hX3).ext hX4)
        have hwB4 : RdOK s.regs.r15.toBitVec (4 * x4.img.us.length) := h15' ▸ (hacc.of_geom hG04).1.2.1
        have hrbxl4 : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat + 2 < x4.img.us.length := by
          rw [hrbx]; omega
        xrun hk
        case ht =>
          xend
          exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept (end_any hm (by xent))
        rename_i hb0
        have hbt : b = true := resB_true hres4 hb0
        subst hbt
        have hm4' : defeqArgH (K y.fe n y.e) y.fe y.a.d (g.args.getD s.regs.r13.toBitVec.toNat 0) ta dom σ3
            = .ok (true, σ4) := hm4
        have hbody : (BitVec.setWidth 64 (x4.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat + 2) 0#32)).toNat = body := by
          rw [hrbx]; exact zx_unit hpw4.2 hb32
        xcut (.sl ⟨g.args.drop s.regs.r13.toBitVec.toNat, g.nd, σ4, x4, φ4⟩)
        case pre =>
          refine ⟨⟨hbp2, hsp, rfl, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
            hnd16, hnd2, hlim, hik2, ?_, (hlargs.ext hX04).drop _, hrep4,
            hgeo.trans hG04, hext.trans hX04, hΦ4, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hX04 hext_pk hX04_pk), hacc.of_geom hG04⟩, ?_, ?_⟩
          · show LiveE σ4.store (BitVec.setWidth 64 (x4.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat + 2) 0#32)).toNat
            rw [hbody]; exact (hlb.ext hX3).ext hX4
          · show PlainLoop W y ⟨g.args.drop s.regs.r13.toBitVec.toNat, g.nd, σ4, x4, φ4⟩
              (BitVec.setWidth 64 (x4.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat + 2) 0#32)).toNat (0 + 1)
            rw [hbody]
            exact (PlainLoop.closed ((hf.ext hlargs hX04 x4 φ4).drop _) hrep4.1.wf ((lbr_live (hX3.trans hX4) hlv2).trans hl0) _).next hrep4.1.wf hv4
          · show _ = spW L W K n y (BitVec.setWidth 64 (x4.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat + 2) 0#32)).toNat
              (pend W ⟨g.args.drop s.regs.r13.toBitVec.toNat, g.nd, σ4, x4, φ4⟩ 1) ((g.args.drop s.regs.r13.toBitVec.toNat).drop 1) σ4
            simp only [pend]
            rw [accOf_drop1 hi', hbody, List.drop_drop, (hM hm2' hvw).1 hl0 hm3' hm4']
        case mem =>
          simp only [LoopMem, KCells_eq, free24]
          rw [← h15', ← h14', stretch_cons _ hi', hdl]
          xsep hm
        case meas =>
          show 4294967296 * (4 * ((g.args.drop s.regs.r13.toBitVec.toNat).length - 1) + 4) <
            4294967296 * (4 * (g.args.length - s.regs.r13.toBitVec.toNat) + 1)
          rw [hdl]; omega

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
