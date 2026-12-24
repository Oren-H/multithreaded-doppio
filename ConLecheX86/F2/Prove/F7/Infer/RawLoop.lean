import ConLecheX86.F2.Prove.F7.Infer.RawBase
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.Infer.AppNm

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

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (F : RawFns)

set_option maxHeartbeats 1600000 in
/-- `infer_body__rloop`. -/
theorem rw_loop {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (Bd : RM Handle) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (hd : Handle) (g : G W) :
    (rcuts L W K F Bd n y R ra t hd).Region ((bodyC L W K n).Outcome 0 y R ra t) (.loop g) := by
  xenter hk
  obtain ⟨hR, hM⟩ := hpre
  obtain ⟨⟨hbp, hsp, hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hnd16, hnd, hlim, hik, hlty, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hf, he, hH, hb, ha0, hrg⟩ := id hR
  simp only [RawMem, KCells_eq] at hmem ⊢
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hok := hrep.1
  obtain ⟨-, hty3, -, -, hty32⟩ := live_facts hok hlty
  have hwB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := h15' ▸ hacc.1.2.1
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + (g.nd - 4 * g.args.length) := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hw1 : WrOK s.regs.rsp.toBitVec 48 := harea.2.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega)
  have hw2 : WrOK s.regs.rbp.toBitVec (4 * g.args.length) := harea.2.2.within (by
    simp only [BitVec.toNat_sub]; unfold cStackSlack at hslack; omega)
  have hlen : (g.args.map (BitVec.ofNat 32)).length = g.args.length := List.length_map ..
  rw [← h15', ← h14']
  have hk64 : g.args.length < 2 ^ 64 := by omega
  have h32 : ∀ a ∈ g.args, a < 2 ^ 32 := hlargs.lt32
  have hR' : ∀ q : MachineData, q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = false → Kept t q → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 →
      q.regs.r12 = s.regs.r12 → q.regs.r13 = s.regs.r13 → q.regs.rbx = s.regs.rbx → RawRegs W n y t g hd q := fun q e1 e2 e3 e4 e5 e6 e7 e8 e9 =>
    hR.step W hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) hφ (ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _) e1 e2 e3 e4 e5 e6 e7 e8 e9
  have hcmp : s.regs.r13.toBitVec.ult (BitVec.ofNat 64 g.args.length) = decide (s.regs.r13.toBitVec.toNat < g.args.length) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  by_cases hi' : s.regs.r13.toBitVec.toNat < g.args.length
  case neg =>
    have hik' : s.regs.r13.toBitVec.toNat = g.args.length := by omega
    xrun hk
    case ht =>
      xcut (.fin g)
      case pre =>
        refine ⟨hR' _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hik', ?_⟩
        show Bd y.σ = F.lr y.fe hd s.regs.rbx.toBitVec.toNat (pend W g s.regs.r13.toBitVec.toNat) g.σ
        have h := hM
        unfold AtWalk at h
        rw [h, hik', List.drop_length]
        exact spineR_nil _ _ _ _ _ _ _ _ _ _ _ _
      case mem =>
        simp only [RawMem, KCells_eq]
        rw [← h15', ← h14']
        xsep hm
      case meas => omega
    all_goals
      exfalso
      have h1 : s.regs.r13.toBitVec.ult (BitVec.ofNat 64 g.args.length) = true := by assumption
      rw [hcmp, decide_eq_true_eq] at h1
      exact hi' h1
  have hi : s.regs.r13.toBitVec.toNat < (g.args.map (BitVec.ofNat 32)).length := by rw [hlen]; exact hi'
  have ha32 : g.args.getD s.regs.r13.toBitVec.toNat 0 < 2 ^ 32 := h32 _ (getD_mem hi')
  have hla : LiveE g.σ.store (g.args.getD s.regs.r13.toBitVec.toNat 0) := hlargs.getD hi'
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.1 hla
  obtain ⟨-, ha3, -, -, -⟩ := live_facts hok hla
  obtain ⟨vt, hvt⟩ := Option.isSome_iff_exists.1 hlty
  have hdi : (BitVec.setWidth 64 ((g.args.map (BitVec.ofNat 32)).getD s.regs.r13.toBitVec.toNat 0#32)).toNat = g.args.getD s.regs.r13.toBitVec.toNat 0 := by
    rw [argw32 hi']; exact zx_unit rfl ha32
  have hdl : (BitVec.setWidth 64 ((g.args.map (BitVec.ofNat 32)).getD s.regs.r13.toBitVec.toNat 0#32)).toNat < g.x.img.us.length := by
    rw [hdi]; omega
  xrun hk
  ·
    exfalso
    have h1 : s.regs.r13.toBitVec.ult (BitVec.ofNat 64 g.args.length) = false := by assumption
    rw [hcmp, decide_eq_false_iff_not] at h1
    exact h1 hi'
  ·
    rename_i h7
    have hne := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.tag_ne7b hok hvt h7
    xcut (.whnf g)
    case pre =>
      exact ⟨hR' _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hi', hM, vt, hvt, hne⟩
    case mem =>
      simp only [RawMem, KCells_eq]
      rw [← h15', ← h14']
      xsep hm
    case meas => omega
  ·
    rename_i h7 h6
    obtain ⟨dom, body, rfl⟩ := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.tag_eq7b hok hvt h7
    rw [hdi] at h6
    obtain ⟨ty, b, rfl⟩ := tag6 hok.arena hva h6
    xcut (.lam g)
    case pre =>
      exact ⟨hR' _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hi', hM, hdi, h12, ⟨dom, body, hvt⟩, ty, b, hva⟩
    case mem =>
      simp only [RawMem, KCells_eq]
      rw [← h15', ← h14']
      xsep hm
    case meas => omega
  ·
    rename_i h7 h6
    obtain ⟨dom, body, rfl⟩ := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.tag_eq7b hok hvt h7
    rw [hdi] at h6
    have hne := ntag6 hok.arena hva h6
    xcut (.nio g)
    case pre =>
      exact ⟨hR' _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hi', hM, hdi, h12, dom, body, hvt, caseH_not_lam hva hne⟩
    case mem =>
      simp only [RawMem, KCells_eq]
      rw [← h15', ← h14']
      xsep hm
    case meas => omega

set_option maxHeartbeats 1600000 in
/-- `infer_body__rnio`. -/
theorem rw_nio {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (hio : (ConLecheX86.F2.Prove.F7.inferNioC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "infer_nio"))
    (Bd : RM Handle) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (hd : Handle) (g : G W) :
    (rcuts L W K F Bd n y R ra t hd).Region ((bodyC L W K n).Outcome 0 y R ra t) (.nio g) := by
  xenter hk
  obtain ⟨hR, hi', hM, hdi, hdx, dom, body, hv, hc⟩ := hpre
  obtain ⟨⟨hbp, hsp, hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hnd16, hnd, hlim, hik, hlty, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hf, he, hH, hb, ha0, hrg⟩ := id hR
  simp only [RawMem, KCells_eq] at hmem ⊢
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hla : LiveE g.σ.store (g.args.getD s.regs.r13.toBitVec.toNat 0) := hlargs.getD hi'
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  have hlo0 : y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := area_in harea
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; unfold cStackSlack at hslack; omega)
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; omega)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  rw [← h15', ← h14']
  xrun hk
  xcallK hio with (kargs W y g.x g.σ g.φ (⟨g.args.getD s.regs.r13.toBitVec.toNat 0, false, y.a.d⟩ : HFD)) (frame := F1)
  case hmem =>
    simp only [KAt, KCells_eq]
    rw [← h14', ← h15']
    xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs => exact ⟨hdi, rfl, hdx, hla⟩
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
    intro s2 ta σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    simp only [KAt, KCells_eq]
    rw [← h14', ← h15']
    obtain ⟨hax2, hlv2⟩ := hres2
    have hm2' : (K y.fe n y.e).infer y.a.d (g.args.getD s.regs.r13.toBitVec.toNat 0) g.σ = .ok (ta, σ2) := hm2
    have hX2 : g.σ.store.Ext σ2.store := hext2
    xrun hk
    xcut (.got ⟨g.args, g.nd, σ2, x2, φ2⟩ ta)
    case pre =>
      exact ⟨⟨hR.step W hrep2 hgeo2 hX2 (Nat.le_trans hφ2 hφ) hext2_pk rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hi', hlv2, dom, body, g.σ, hv,
        hX2.viewE? hv, hM, hc, hm2'⟩, hax2⟩
    case mem =>
      simp only [RawMem, KCells_eq]
      rw [← h15', ← h14']
      xsep hm
    case meas => omega

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
