import ConLecheX86.F2.Prove.F7.WcLoopAux
import ConLecheX86.Prove.F7.WcLoopAux

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLeche

open ConLecheX86.Hand.Model.ProjLazy
open ConLecheX86.Link.Head (whnfCoreLoopWF2 whnfCoreStepWF2 wmProjHF2 wmPm WmFns)

namespace ConLecheX86.F2.Prove.F7.WhnfCore

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore
open ConLecheX86.F2.Prove.F7

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

/-- The loop head: `S_FUEL`, the tag: the finish (easy), `cl_decline` (bvar), the arms. -/
theorem r_loop {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K L N) (n : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K n) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur : Handle)
    (hd : y.a.d < 2 ^ 64) :
    Reg W K L n y R ra t (.loop σ x φ mf P cur) := by
  show (LoopAux.cutsS W K L n y R ra t).Region _ _
  xenter hk
  obtain ⟨f, hC, hbx, hcur, hφm⟩ := hpre
  have hC0 := hC
  obtain ⟨h14t, h15t, hal8, harea, hslack, hlimt, hφtop, hsp, hbp, h12, h14, h15, hdf, hkept, hal, hlim, hsppk,
    hP120, hn, hyn, hφy, -, hmod, hrep, hgeo, hext, hacc, hlive, hcheap⟩ := hC
  refine wpS_exists (fun l => ?_)
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, h14t]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, h15t]
  have h64 : y.S + 64#64 = s.regs.r14.toBitVec + 64#64 := by rw [hS]
  have hφ64 : φ < 2 ^ 64 := by unfold fuelTop at hφtop; omega
  obtain ⟨hc0, -, -, hcl, hc32⟩ := Whnf.live_facts hrep.1 hcur
  obtain ⟨ev, hv⟩ := Option.isSome_iff_exists.1 hcur
  have hSw : WrOK s.regs.r14.toBitVec 4096 := hS ▸ hacc.1.1
  have hBw : WrOK s.regs.r15.toBitVec (4 * x.img.us.length) := hB ▸ hacc.1.2.1
  have hbxl : s.regs.rbx.toBitVec.toNat < x.img.us.length := by omega
  show wpS _ _ _ _ (SepProp.Satisfies (Fr ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x ∗
    KnotWords y.S y.lim φ y.e ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R))
  rw [Whnf.KCells_eq_at _ _ hB.symm]
  simp only [KnotWords, FuelCell]
  rw [h64]
  have har := hrep.1.arena
  xrun hk
  ·
    xend
    exact rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept (Whnf.end_any hm (by xent))
  all_goals have hφ1 : 1 ≤ φ := Whnf.fuel_pos (by assumption) hφ64
  all_goals obtain ⟨mf', rfl⟩ : ∃ mf', mf = mf' + 1 := ⟨mf - 1, by omega⟩
  all_goals rw [Whnf.fuel_sub1 hφ1 hφ64, ← h64]
  ·
    rename_i ht
    rw [hbx] at ht
    obtain ⟨a, b, rfl⟩ := LoopAux.app_of_tag (LoopAux.tag_eq har hv (by decide) ht)
    xcut (.app σ x (φ - 1) mf' P cur)
    · exact ⟨f, LoopAux.com_next W K hC0 hsp rfl h12 rfl rfl hdf hkept hal hlim hsppk hP120 (Nat.sub_le _ _) rfl
        hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl) hlive hcheap, hbx, by omega, a, b, hv⟩
    · show ∃ _ : Loc, _
      refine ⟨l, ?_⟩
      rw [Whnf.KCells_eq_at _ _ hB.symm]
      simp only [KnotWords, FuelCell]
      xsep hm
    · show (φ - 1) * 2 ^ 66 + (2 ^ 65 + 1) < φ * 2 ^ 66 + 0
      omega
  ·
    rename_i ht
    rw [hbx] at ht
    obtain ⟨sn, i, pe, rfl⟩ := LoopAux.proj_of_tag (LoopAux.tag_eq har hv (by decide) ht)
    xcut (.proj σ x (φ - 1) mf' P cur)
    · exact ⟨f, LoopAux.com_next W K hC0 hsp rfl h12 rfl rfl hdf hkept hal hlim hsppk hP120 (Nat.sub_le _ _) rfl
        hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl) hlive hcheap, hbx, by omega, sn, i, pe, hv⟩
    · show ∃ _ : Loc, _
      refine ⟨l, ?_⟩
      rw [Whnf.KCells_eq_at _ _ hB.symm]
      simp only [KnotWords, FuelCell]
      xsep hm
    · show (φ - 1) * 2 ^ 66 + (2 ^ 65 + 2) < φ * 2 ^ 66 + 0
      omega
  ·
    rename_i ht
    rw [hbx] at ht
    obtain ⟨ty, v, b, rfl⟩ := LoopAux.let_of_tag (LoopAux.tag_eq har hv (by decide) ht)
    xcut (.lett σ x (φ - 1) mf' P cur)
    · exact ⟨f, LoopAux.com_next W K hC0 hsp rfl h12 rfl rfl hdf hkept hal hlim hsppk hP120 (Nat.sub_le _ _) rfl
        hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl) hlive hcheap, hbx, by omega, ty, v, b, hv⟩
    · show ∃ _ : Loc, _
      refine ⟨l, ?_⟩
      rw [Whnf.KCells_eq_at _ _ hB.symm]
      simp only [KnotWords, FuelCell]
      xsep hm
    · show (φ - 1) * 2 ^ 66 + (2 ^ 65 + 3) < φ * 2 ^ 66 + 0
      omega
  ·
    xend
    exact rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.decline h14 h15 hdf hkept (Whnf.end_any hm (by xent))
  ·
    rename_i h5 h11 h8 h1
    rw [hbx] at h5 h11 h8 h1
    have he := LoopAux.easy_of_tag (LoopAux.tag_ne har hv h5) (LoopAux.tag_ne har hv h11)
      (LoopAux.tag_ne har hv h8) (LoopAux.tag_ne har hv h1)
    xcut (.finish σ x (φ - 1) P cur)
    · exact ⟨f, LoopAux.com_next W K hC0 hsp rfl h12 rfl rfl hdf hkept hal hlim hsppk hP120 (Nat.sub_le _ _)
        (loop_easy hv he) hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl) hlive hcheap, Whnf.zext32 hbx hc32, hcur⟩
    · show ∃ _ : Loc, _
      refine ⟨l, ?_⟩
      rw [Whnf.KCells_eq_at _ _ hB.symm]
      simp only [KnotWords, FuelCell]
      xsep hm
    · show (φ - 1) * 2 ^ 66 + 2 ^ 64 < φ * 2 ^ 66 + 0
      omega

end ConLecheX86.F2.Prove.F7.WhnfCore
