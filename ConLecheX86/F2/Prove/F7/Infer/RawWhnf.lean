import ConLecheX86.F2.Prove.F7.Infer.RawEnd
import ConLecheX86.F2.Prove.F7.Infer.AppPlain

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
open ConLecheX86.F2.Prove.F7.InstLr (LrA lrSig lrH instLrK)

section

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (F : RawFns)

set_option maxHeartbeats 4000000 in
theorem r_rwhnf {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat) (hlr : instLrM W) (hF : F.lr = lrH)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (hd : Handle) (g : G W)
    {Bd : RM Handle} :
    (rcuts L W K F Bd n y R ra t hd).Region ((bodyC L W K n).Outcome 0 y R ra t) (.whnf g) := by
  xenter hk
  obtain ⟨⟨⟨hbp, hsp, hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hnd16, hnd, hlim, hik, hlty, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hf, he, hH, hbd, ha0, hrg⟩, hi', hM, v0, hv0, hne⟩ := hpre
  simp only [RawMem, KCells_eq, freeW] at hmem ⊢
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hok := hrep.1
  obtain ⟨-, -, -, -, hty32⟩ := live_facts hok hlty
  have hhd32 : hd < 2 ^ 32 := by
    obtain ⟨nm, us, usL, c, h1, -⟩ := hH
    exact (live_facts hok (Option.isSome_iff_exists.2 ⟨_, h1⟩ : LiveE g.σ.store hd)).2.2.2.2
  have hhd64 : (BitVec.ofNat 64 hd).toNat = hd := ofNat64_toNat hhd32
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
  rw [arrRR s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args s.regs.rbx.toBitVec.toNat (Nat.zero_le _) hik rfl,
    ← lr_cells g.args s.regs.r13.toBitVec.toNat hd s.regs.rbx.toBitVec.toNat (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64)]
  have hlo8 : y.lo.toNat + lrSig.need + 8 ≤ s.regs.rsp.toBitVec.toNat := by simp only [lrSig]; unfold cStackSlack at hslack; omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := area_in harea
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; unfold cStackSlack at hslack; omega)
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; omega)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have htop : (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64).toNat = s.regs.rbp.toBitVec.toNat + 4 * s.regs.r13.toBitVec.toNat := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  xrun hk
  refine ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.wpS_callKF (ConLecheX86.F2.Prove.F7.KView.withEnv W) (sig := lrSig) (xf := fun fe σ x => x.fits fe σ)
    (m := fun x fe _ => lrH fe x.L x.t x.args) (n := fuelTop) (F := ?F1) (by xtgt) hlr
    (kargs W y g.x g.σ g.φ (lrA g.args s.regs.r13.toBitVec.toNat hd s.regs.rbx.toBitVec.toNat (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64)))
    ?hmem h14' h15' ?hregs ?hfits hrep (Nat.le_trans hφ hφt) (Nat.le_trans hφ hφt) hslack hlo8 hacc ?hxacc harea8 hal0 hdf ?hret ?hend
  case hmem =>
    simp only [KAt, KCells_eq, lrSig]
    rw [← h14', ← h15']
    xent
  case hregs =>
    refine lr_regs hik hlargs ha0 (zx32 rfl hty32) rfl ?_ hhd64 ?_ hlty
    · rfl
    · rw [htop]; omega
  case hfits => exact lr_fits hik hH hrg
  case hxacc =>
    show RdOK _ (4 * (lrA g.args _ hd _ _).cs.length)
    refine RdOK.within_wr hw2 ?_
    rw [lrA_len hik]
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [KAt, KCells_eq, lrSig]
    rw [← h14', ← h15']
    obtain ⟨hax1, hlv1⟩ := hres1
    have hm1' : F.lr y.fe hd s.regs.rbx.toBitVec.toNat (pend W g s.regs.r13.toBitVec.toNat) g.σ = .ok (v1, σ1) := by
      have h := hm1
      dsimp only at h
      rw [lrA_args h32] at h
      rw [hF]; exact h
    xrun hk
    xcut (.swt ⟨g.args, g.nd, σ1, x1, φ1⟩ v1 g.σ)
    case pre =>
      exact ⟨⟨hbp, hsp, rfl, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
        hnd16, hnd, hlim, hik, hlty.ext hext1, hlargs.ext hext1, hrep1, hgeo.trans hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ,
        ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk, hacc.of_geom hgeo1⟩,
        ⟨hf, he, fun a ha => (lbr_live hext1 (hlargs.2 a ha)).trans (Nat.le_zero.1 (by have h := ha0 a ha; simp only [lbrCut, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2))⟩, hi', hax1, hlv1, _, v0, hv0, hne, hM, hm1'⟩
    case mem =>
      simp only [LoopMem, KCells_eq, free24]
      rw [← h15', ← h14', arrRR s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args s.regs.rbx.toBitVec.toNat (Nat.zero_le _) hik rfl,
        ← lr_cells g.args s.regs.r13.toBitVec.toNat hd s.regs.rbx.toBitVec.toNat (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64)]
      xsep hm

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
