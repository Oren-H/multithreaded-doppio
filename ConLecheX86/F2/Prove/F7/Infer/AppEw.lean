import ConLecheX86.F2.Prove.F7.Infer.AppCuts
import ConLecheX86.F2.Prove.F7.Infer.AppFree
import ConLecheX86.Hand.Prove.F7.Infer.LoopTests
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

omit [XHost] in
/-- An arrow is one. -/
theorem isPi_of {st : Store} {h a b : Handle} (hv : st.viewE? h = some (.forallE a b)) : isPi st h = true := by
  unfold isPi; rw [hv]

omit [XHost] in
/-- A node of another tag is no arrow. -/
theorem isPi_not {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) (hn : tagOf (.e v) ≠ 7) : isPi st h = false := by
  unfold isPi; rw [hv]
  cases v
  case forallE => exact absurd rfl hn
  all_goals rfl

set_option maxHeartbeats 4000000 in
theorem r_ew {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    {nr : Nat} (hnr : nr + 512 ≤ cStackSlack)
    (hrr : (instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nr).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE) (g : G W) :
    (cuts L W K probeT n y R ra t v).Region ((bodyC L W K n).Outcome 0 y R ra t) (.ew g) := by
  xenter hk
  obtain ⟨⟨⟨hbp, hsp, hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hnd16, hnd, hlim, hik, hlty, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hf, hM⟩, hi', v0, hv0, hne⟩ := hpre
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
  rw [arrRR s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args s.regs.rbx.toBitVec.toNat (Nat.zero_le _) (Nat.le_of_lt hi') rfl,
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
    refine ⟨zx32 rfl hty32, rfl, ?_, rfl, ?_, dec_of_live hok.wf hlty,
      dec_of_live32 hok.wf hlargs.acc h32p⟩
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
    xcallK hKM.whnf with (kargs W y x1 σ1 φ1 (⟨v1, y.a.d⟩ : HD)) (frame := F2)
    case hmem =>
      simp only [KAt, KCells_eq]
      rw [← h14', ← h15']
      xent
    case h14 => exact h14'
    case h15 => exact h15'
    case hregs => exact ⟨zx32 hax1 hv132, h12, hlv1⟩
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hΦ1 hφn
    case htop => exact Nat.le_trans hΦ1 hφt
    case hlo => exact hslack
    case hneed => exact hlo0
    case hacc => exact hacc.of_geom hgeo1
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
      have hX2 : σ1.store.Ext σ2.store := hext2
      have hX2_pk := hext2_pk
      have hG02 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) g.x x2 := hgeo1.trans hgeo2
      have hΦ2 : φ2 ≤ y.φ := Nat.le_trans hφ2 hΦ1
      have hm2' : (K y.fe n y.e).whnf y.a.d v1 σ1 = .ok (wv, σ2) := hm2
      obtain ⟨-, hwv3, -, -, hwv32⟩ := live_facts hrep2.1 hlv2
      have hwB2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := h15' ▸ (hacc.of_geom hG02).1.2.1
      have hax2' : s2.regs.rax.toBitVec.toNat = wv := hax2
      have hrax32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := by rw [hax2']; exact hwv32
      have hraxl : s2.regs.rax.toBitVec.toNat < x2.img.us.length := by rw [hax2']; omega
      have hraxl1 : s2.regs.rax.toBitVec.toNat + 2 < x2.img.us.length := by rw [hax2']; omega
      have hX02 : g.σ.store.Ext σ2.store := hX1.trans hX2
      have hX02_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hX2 hX1_pk hX2_pk)
      obtain ⟨vw, hvw⟩ := Option.isSome_iff_exists.1 hlv2
      xrun hk
      case ht =>
        xend
        exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept (end_any hm (by xent))
      rename_i h7 _
      rw [hax2'] at h7
      obtain ⟨dom, body, rfl⟩ := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.tag_eq7b hrep2.1 hvw h7
      have hrbx : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = wv := zx32 hax2' hwv32
      have hdl : (g.args.drop s.regs.r13.toBitVec.toNat).length = g.args.length - s.regs.r13.toBitVec.toNat := List.length_drop ..
      have hbp2 := stretch_bp (r := s.regs.r13.toBitVec) hbp hnd (by omega) hik rfl
      have hnd2 : 4 * (g.args.drop s.regs.r13.toBitVec.toNat).length + 48 ≤ g.nd := by rw [hdl]; omega
      xcut (.el ⟨g.args.drop s.regs.r13.toBitVec.toNat, g.nd, σ2, x2, φ2⟩)
      case pre =>
        refine ⟨⟨hbp2, hsp, rfl, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
          hnd16, hnd2, hlim, Nat.zero_le _, ?_, (hlargs.ext hX02).drop _, hrep2,
          hgeo.trans hG02, hext.trans hX02, hΦ2, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hX02 hext_pk hX02_pk), hacc.of_geom hG02⟩, hf, ?_⟩
        · show LiveE σ2.store (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat
          rw [hrbx]; exact hlv2
        · show _ = spE W K n y (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat
            (pend W ⟨g.args.drop s.regs.r13.toBitVec.toNat, g.nd, σ2, x2, φ2⟩ 0)
            ((g.args.drop s.regs.r13.toBitVec.toNat).drop 0) σ2
          simp only [pend]
          rw [accOf_self, hrbx, List.drop_zero, hM, drop_consD hi', spE_npi hv0 hne hm1' hm2' hvw]
      case mem =>
        simp only [LoopMem, KCells_eq, free24]
        have ff := stretch (sp := s.regs.rsp.toBitVec) (bp := s.regs.rbp.toBitVec) (r := s.regs.r13.toBitVec) (nd := g.nd) (g.args.map (BitVec.ofNat 32)) (List.length_map ..)
          (by omega) hnd (by omega) hik rfl
        rw [arrRR s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args s.regs.rbx.toBitVec.toNat (Nat.zero_le _) (Nat.le_of_lt hi') rfl,
          ← xcells_rr s.regs.rbx.toBitVec.toNat _ _ 0] at ff
        rw [stretch_len (by omega) hik rfl] at hm
        rw [← h15', ← h14', List.map_drop, hdl]
        exact SepProp.Satisfies.mono (entails_trans (by xent) (entails_trans (sepConj_mono_left ff) (by xent))) hm
      case meas =>
        show 4294967296 * (4 * ((g.args.drop s.regs.r13.toBitVec.toNat).length - 0)) + (if isPi σ2.store (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat then 1 else 3) <
          4294967296 * (4 * (g.args.length - s.regs.r13.toBitVec.toNat)) + 2
        rw [hrbx, isPi_of hvw, ite_eq_left rfl, hdl]
        omega

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
