import ConLecheX86.F2.Prove.F7.Infer.RawBase
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.KArm

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.F2.Prove.F7.InstLr (LrA lrH instLrK lrSig)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

section

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (F : RawFns)

set_option maxHeartbeats 1500000 in
/-- `infer_body__rsm`, `infer_body__rask`. -/
theorem rw_sm {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat) (hF : RawFnsOK F)
    (hlr : (instLrQ (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0 (Kraken.Labels.label! "inst_lr"))
    (hdarg : (dargC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "infer_darg"))
    (Bd : RM Handle) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (hd : Handle) (g : G W) (ta : Handle) :
    (rcuts L W K F Bd n y R ra t hd).Region ((bodyC L W K n).Outcome 0 y R ra t) (.sm g ta) := by
  xenter hk
  obtain ⟨hR, hi', hlvt, dom, body, hv, hstep⟩ := hpre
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
  rw [← h15', ← h14']
  have hk64 : g.args.length < 2 ^ 64 := by omega
  have h32 : ∀ a ∈ g.args, a < 2 ^ 32 := hlargs.lt32
  have hty : s.regs.rbx.toBitVec.toNat < g.x.img.us.length := by omega
  have hty1 : s.regs.rbx.toBitVec.toNat + 2 < g.x.img.us.length := by omega
  have hpw := pi_word hok.arena hv
  obtain ⟨hld, hlb⟩ := pi_live hok.wf hv
  have hd32 := (live_facts hok hld).2.2.2.2
  have hb32 := (live_facts hok hlb).2.2.2.2
  have hta32 : ta < 2 ^ 32 := hlvt.lt32 hok.wf
  have ha32 : g.args.getD s.regs.r13.toBitVec.toNat 0 < 2 ^ 32 := h32 _ (getD_mem hi')
  have hla : LiveE g.σ.store (g.args.getD s.regs.r13.toBitVec.toNat 0) := hlargs.getD hi'
  have h32p : ∀ a ∈ accOf g.args 0 s.regs.r13.toBitVec.toNat, a < 2 ^ 32 := fun a ha => h32 a (accOf_mem ha)
  have hhd32 : hd < 2 ^ 32 := by
    obtain ⟨nm, us, usL, c, hvh, -⟩ := hH
    exact (live_facts hok (show LiveE g.σ.store hd by unfold LiveE; rw [hvh]; rfl)).2.2.2.2
  have hlo0 : y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  have hlo8 : y.lo.toNat + lrSig.need + 8 ≤ s.regs.rsp.toBitVec.toNat := by simp only [lrSig]; unfold cStackSlack at hslack; omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := area_in harea
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; unfold cStackSlack at hslack; omega)
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; omega)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hsat : s.regs.r13.toBitVec.toNat < satLbr := by have : satLbr = 65535 := rfl; have := hb.2; omega
  obtain ⟨hside, hfits⟩ := lr_side W hR hld (pi_range hok.wf hv hrg hsat).1
  xrun hk
  rw [hpw.1]
  rw [arrRRh s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args dom (Nat.zero_le _) hi' rfl, ← xcells_lr hd dom _ _]
  refine ConLecheX86.F2.Prove.Head.wpS_callQ _ (F := ?F1) (by xtgt) hlr (kargs W y g.x g.σ g.φ
      (⟨hd, dom, s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64, (accOf g.args 0 s.regs.r13.toBitVec.toNat).map (BitVec.ofNat 32)⟩ : LrA))
    ?hmem ?h14 ?h15 ?hregs ?hpf ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    simp only [KAt, KCells_eq, lrSig]
    rw [← h14', ← h15']
    xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs =>
    refine ⟨zx_unit rfl hd32, rfl, ?_, ?_, hside.1, hside.2.1, hside.2.2⟩
    · show s.regs.r13.toBitVec.toNat = _
      rw [List.length_map, accOf_length (Nat.zero_le _) (Nat.le_of_lt hi'), Nat.sub_zero]
    · show (BitVec.ofNat 64 hd).toNat = hd
      exact ofNat64_toNat hhd32
  case hpf => exact hfits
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
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk _
    simp only [KAt, KCells_eq, lrSig]
    rw [← h14', ← h15']
    obtain ⟨hax1, hlv1⟩ := hres1
    have hX1 : g.σ.store.Ext σ1.store := hext1
    have hX1_pk := hext1_pk
    have hΦ1 : φ1 ≤ y.φ := Nat.le_trans hφ1 hφ
    have hm1' : F.lr y.fe hd dom (pend W g s.regs.r13.toBitVec.toNat) g.σ = .ok (v1, σ1) := by
      have h : lrH y.fe hd dom (LrA.args ⟨hd, dom, s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64,
        (accOf g.args 0 s.regs.r13.toBitVec.toNat).map (BitVec.ofNat 32)⟩) g.σ = .ok (v1, σ1) := hm1
      rw [lr_args hd dom _ h32p] at h
      rw [hF.lr]; exact h
    have hla1 : LiveE σ1.store (g.args.getD s.regs.r13.toBitVec.toNat 0) := hla.ext hX1
    xrun hk
    xcallK hdarg with (kargs W y x1 σ1 φ1 (⟨g.args.getD s.regs.r13.toBitVec.toNat 0, ta, v1, y.a.d⟩ : DA))
      (frame := F3)
    case hmem =>
      simp only [KAt, KCells_eq]
      rw [← h14', ← h15']
      xent
    case h14 => exact h14'
    case h15 => exact h15'
    case hregs =>
      refine ⟨?_, hax1, h12, ?_, hla1, hlvt.ext hX1, hlv1⟩
      · show (BitVec.ofNat 64 ta).toNat = ta
        exact ofNat64_toNat hta32
      · exact zx_unit rfl ha32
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
      intro s3 b σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
      simp only [KAt, KCells_eq]
      rw [← h14', ← h15']
      have hX3 : σ1.store.Ext σ3.store := hext3
      have hX03 : g.σ.store.Ext σ3.store := hX1.trans hX3
      have hX03_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hX3 hX1_pk hext3_pk
      have hG03 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) g.x x3 := hgeo1.trans hgeo3
      have hΦ3 : φ3 ≤ y.φ := Nat.le_trans hφ3 hΦ1
      xrun hk
      case ht =>
        xend
        exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept (end_any hm (by xent))
      rename_i hb0
      have hbt : b = true := resB_true hres3 hb0
      subst hbt
      have hm3' : defeqArgH (K y.fe n y.e) y.fe y.a.d (g.args.getD s.regs.r13.toBitVec.toNat 0) ta v1 σ1
          = .ok (true, σ3) := hm3
      xcut (.next ⟨g.args, g.nd, σ3, x3, φ3⟩)
      case pre =>
        exact ⟨hR.step W hrep3 hG03 hX03 hΦ3 hX03_pk rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hi', dom, body, hX03.viewE? hv,
          hstep v1 σ1 σ3 hm1' hm3'⟩
      case mem =>
        simp only [RawMem, KCells_eq]
        rw [← h15', ← h14', arrRRh s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args dom (Nat.zero_le _) hi' rfl, ← xcells_lr hd dom _ _]
        xsep hm
      case meas => omega

set_option maxHeartbeats 800000 in
/-- `infer_body__rnext`. -/
theorem rw_next {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (Bd : RM Handle) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (hd : Handle) (g : G W) :
    (rcuts L W K F Bd n y R ra t hd).Region ((bodyC L W K n).Outcome 0 y R ra t) (.next g) := by
  xenter hk
  obtain ⟨hR, hi', dom, body, hv, hM⟩ := hpre
  obtain ⟨⟨hbp, hsp, hdf, hkept, h14, h15, h12, hE,
    hnd16, hnd, hlim, hik, hlty, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hf, he, hH, hb, ha0, hrg⟩ := id hR
  obtain ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩ := id hE
  simp only [RawMem, KCells_eq] at hmem ⊢
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hok := hrep.1
  obtain ⟨-, hty3, -, -, hty32⟩ := live_facts hok hlty
  have hwB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := h15' ▸ hacc.1.2.1
  have htr := t.regs.rsp.toBitVec.isLt
  have hpw := pi_word hok.arena hv
  obtain ⟨-, hlb⟩ := pi_live hok.wf hv
  have hb32 := (live_facts hok hlb).2.2.2.2
  have hty1 : s.regs.rbx.toBitVec.toNat + 2 < g.x.img.us.length := by omega
  have hsat : s.regs.r13.toBitVec.toNat < satLbr := by have : satLbr = 65535 := rfl; have := hb.2; omega
  have hrb := (pi_range hok.wf hv hrg hsat).2
  rw [← h15', ← h14']
  have hrbx : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = body := zx_unit hpw.2 hb32
  have hr13 : (s.regs.r13.toBitVec + 1#64).toNat = s.regs.r13.toBitVec.toNat + 1 := add1_toNat (by omega)
  xrun hk
  xcut (.loop g)
  case pre =>
    refine ⟨⟨⟨hbp, hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hE, hnd16, hnd, hlim, ?_, ?_, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩,
      hf, he, hH, hb, ha0, ?_⟩, ?_⟩
    · show (s.regs.r13.toBitVec + 1#64).toNat ≤ g.args.length; rw [hr13]; omega
    · show LiveE g.σ.store (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat; rw [hrbx]; exact hlb
    · show g.σ.store.lbr (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat ≤ (s.regs.r13.toBitVec + 1#64).toNat
      rw [hrbx, hr13]; omega
    · show AtWalk L W K F Bd n y g hd (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat (s.regs.r13.toBitVec + 1#64).toNat g.σ
      rw [hrbx, hr13]; exact hM
  case mem =>
    simp only [RawMem, KCells_eq]
    rw [← h15', ← h14']
    xsep hm
  case meas =>
    show 8 * (g.args.length - (s.regs.r13.toBitVec + 1#64).toNat) + 7 < 8 * (g.args.length - s.regs.r13.toBitVec.toNat) + 1
    rw [hr13]; omega

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
