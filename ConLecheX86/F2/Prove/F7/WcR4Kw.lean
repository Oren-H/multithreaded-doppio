import ConLecheX86.F2.Prove.F7.WcR4Base
import ConLecheX86.F2.Prove.F7.WcR4Aux
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.WcR5Aux
import ConLecheX86.F2.Store.GenHit2
import ConLecheX86.Hand.Prove.F7.WcFill
import ConLecheX86.Hand.Prove.F7.WcNsHit
import ConLecheX86.F2.Prove.Kept.TypeGet
import ConLecheX86.Hand.Prove.F7.WcKw

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

open ConLecheX86.Hand.Model.ProjLazy
open ConLecheX86.Link.Head (whnfCoreLoopWF2 whnfCoreStepWF2 wmProjHF2 wmPm WmFns)

namespace ConLecheX86.F2.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore

open_if_ns ConLecheX86.F2.Prove.F7

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

set_option maxHeartbeats 16000000 in
/-- **The call at `whnf_core__ns_kw_call`** (an eager tower, or a plain miss inside a phase): `kr_wcore_get` on
`cur` as before the inline arms; a miss goes on at `whnf_core__ns_go` (`ns_go`), a hit to the finish. -/
theorem ns_kwc_of (hGo : NsGo W K L) {k0 : Nat} (hk : XInfixAt code k0) {N : Needs} (H : Hyp W K L N) (f : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K (f + 1)) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur h k : Nat)
    (n0 : Nat) (hn0 : φ * 2 ^ 66 + 2 ^ 65 ≤ n0) (hd : y.a.d < 2 ^ 64)
    (s0 : MachineData) (l : Loc)
    (hcom : Com W K (f + 1) f y t σ x φ P (pk t P) (ML W K L f y (mf + 1) P cur) s0)
    (hbx : s0.regs.rbx.toBitVec.toNat = cur) (hdi : s0.regs.rdi.toBitVec.toNat = cur) (hφm : φ ≤ mf)
    (hf : y.a.f = false) (a0 b0 : Handle) (happ : σ.store.viewE? cur = some (.app a0 b0))
    (hkk : Red.numArgsS σ.store cur 0 = some k) (hk1 : 1 ≤ k)
    (h16 : l.w16.toNat = k) (h32 : l.w32.toNat = h)
    (hh : Red.appFnS σ.store cur = some h) (hv : NodeE) (hhv : σ.store.viewE? h = some hv)
    (hstuck : Red.isStuckHeadN hv = false) :
    ExitS (fun a s' => Runs a s'
      ((cuts W K L (f + 1) y R ra t).Tgt ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__ns_kw_call") s0
      (SepProp.Satisfies (Fr L.r ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
        memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R)) := by
  refine exit_runs (fun m0 hm0 => ?_)
  have hC := hcom
  obtain ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp, hsppk,
    hP120, -, hyφ, hφy, -, hmod, hrep, hgeo, hext, hacc, hlive, hcP⟩ := hcom
  xgoto hk hm0
  have hS : y.S = s0.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s0.regs.r15.toBitVec := by rw [h15, hB15]
  have hwf := hrep.1.wf
  have hcur : ConLecheX86.F2.Prove.F7.KeyE σ.store cur := ConLecheX86.F2.Prove.F7.KeyE.of_view happ (fun _ _ => nofun)
  have hlh : LiveE σ.store h := by unfold LiveE; rw [hhv]; rfl
  have hloop := ns_loop (L := L) (fe := y.fe) (e := y.e) (k := K y.fe f y.e) (d := y.a.d) (c := y.a.f) (m := mf)
    (P := P) happ hh hhv hstuck
  have hpk16 : (pk t P).toNat % 16 = 0 := hsp16
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
  rw [← hfr, ← hbp] at hsr hsw
  have hpkN := pk_toNat t P hP120
  have hSw : WrOK s0.regs.r14.toBitVec 4096 := hS ▸ hacc.1.1
  have hsl : cStackSlack = 331776 := rfl
  simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  rw [← hbp]
  simp only [hS, hB]
  try xrun hk
  wcallK2 H.get with (⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim, cur⟩ : KArgs (KView.withEnv W) Handle)
    (frame := F1)
  case hmem =>
    simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    simp only [hS, hB, hsp]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs => exact ⟨⟨hdi, hcur.live⟩, hcur.nv⟩
  case hrep => exact hrep
  case hn => show φ ≤ fuelTop; lia
  case htop => show φ ≤ fuelTop; lia
  case hlo => exact hlo
  case hneed =>
    show y.lo.toNat + N.ng + 8 ≤ s0.regs.rsp.toBitVec.toNat; rw [hsp]; have := H.hng; lia
  case hacc => exact hacc
  case hxacc => trivial
  case harea =>
    show StackArea y.lo (s0.regs.rsp.toBitVec - 8#64)
    rw [hsp]
    refine stack_sub harea ?_ ?_ <;> rw [toNat_sub_of_le (by lia)] <;> lia
  case hal => show s0.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; exact hpk16
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hm1' : probeU y.fe y.e .whnfCore cur σ = .ok (v1, σ1) := hm1
    have hσ : σ1 = σ := probeU_state hm1'
    have hφ1' : φ1 ≤ φ := hφ1
    have hp : (if !y.a.f then probeU y.fe y.e .whnfCore cur else Pure.pure none : RM (Option Handle)) σ =
        .ok (v1, σ1) := by rw [hf]; exact hm1'
    simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    simp only [hS, hB]
    xrun hk stops ["whnf_core__ns_go"]
    ·
      rename_i hz
      cases v1 with
      | some r1 =>
        obtain ⟨hr1, hl1⟩ := hres1
        obtain ⟨hr0, -, hr132⟩ := live_small hrep1.1 hl1
        exact absurd (Whnf.low32_eq0 hr1 hr132 hz) hr0
      | none =>
      refine R4.exitS_conseq ?ent2 (hGo hk H f hbelow y R ra t σ1 x1 φ1 mf P cur h k _ ?hn02 hd _ l
        ?hcom2 ?hbx2 (Nat.le_trans hφ1' hφm) (hcur.ext hext1) (hlh.ext hext1) ?hkk2 hk1 h16 h32 ?hh2 hv ?hhv2 hstuck)
      case hn02 => exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hφ1') _) hn0
      case hcom2 =>
        exact R4.com_next W K hC hsp rfl rfl rfl rfl (by first | rfl | exact hdf) hkept hsp16 hlimsp hsppk hφ1'
          (hloop.trans (ns_miss hp)) hrep1 hgeo1 hext1 hext1_pk
      case hbx2 => exact hbx
      case hkk2 => rw [hσ]; exact hkk
      case hh2 => rw [hσ]; exact hh
      case hhv2 => rw [hσ]; exact hhv
      intro m1 hm1
      refine SepProp.Satisfies.mono ?_ hm1
      simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [← hbp]
      simp only [hS, hB, hsp]
      xent
    ·
      rename_i hz
      cases v1 with
      | none => exact absurd (Whnf.low32_ne0 hres1 hz) id
      | some r1 =>
      obtain ⟨hr1, hl1⟩ := hres1
      have hr132 : r1 < 2 ^ 32 := hl1.lt32 hrep1.1.wf
      xcut (.finish σ1 x1 φ1 P r1)
      · exact ⟨f, R4.com_next W K hC hsp rfl rfl rfl rfl (by first | rfl | exact hdf) hkept hsp16 hlimsp hsppk hφ1'
          (hloop.trans (ns_hit hp)) hrep1 hgeo1 hext1 hext1_pk, zx32 hr1 hr132, hl1⟩
      · refine ⟨l, ?_⟩
        simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
          StoreCells2]
        rw [← hbp]
        simp only [hS, hB]
        simp only [hsp] at hm
        xsep hm
      · show φ1 * 2 ^ 66 + 2 ^ 64 < n0
        lia

set_option maxHeartbeats 4000000 in
/-- **The hit head `whnf_core__ns_kw_hit`** of the inline arms: `rax` holds the memo's answer `r` of the plain
probe (`probeU` at `cur`, the state unchanged); `r13 = r` and the finish. -/
theorem ns_kwh {k0 : Nat} (hk : XInfixAt code k0) (f : Nat) (y : KArgs (KView.withEnv W) HFD) (R : SepProp)
    (ra : Int64) (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle)
    (cur h : Nat) (n0 : Nat) (hn0 : φ * 2 ^ 66 + 2 ^ 65 ≤ n0) (s0 : MachineData) (l : Loc)
    (hcom : Com W K (f + 1) f y t σ x φ P (pk t P) (ML W K L f y (mf + 1) P cur) s0)
    (hf : y.a.f = false) (a0 b0 : Handle) (happ : σ.store.viewE? cur = some (.app a0 b0))
    (hh : Red.appFnS σ.store cur = some h) (hv : NodeE) (hhv : σ.store.viewE? h = some hv)
    (hstuck : Red.isStuckHeadN hv = false) (r : Handle) (hr : s0.regs.rax.toBitVec.toNat = r)
    (hpr : probeU y.fe y.e .whnfCore cur σ = .ok (some r, σ)) (hl : LiveE σ.store r) :
    ExitS (fun a s' => Runs a s'
      ((cuts W K L (f + 1) y R ra t).Tgt ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__ns_kw_hit") s0
      (SepProp.Satisfies (Fr L.r ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
        memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R)) := by
  refine exit_runs (fun m0 hm0 => ?_)
  have hC := hcom
  obtain ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp, hsppk,
    hP120, -, hyφ, hφy, -, hmod, hrep, hgeo, hext, hacc, hlive, hcP⟩ := hcom
  xgoto hk hm0
  have hS : y.S = s0.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s0.regs.r15.toBitVec := by rw [h15, hB15]
  have hloop := ns_loop (L := L) (fe := y.fe) (e := y.e) (k := K y.fe f y.e) (d := y.a.d) (c := y.a.f) (m := mf)
    (P := P) happ hh hhv hstuck
  have hp : (if !y.a.f then probeU y.fe y.e .whnfCore cur else Pure.pure none : RM (Option Handle)) σ =
      .ok (some r, σ) := by rw [hf]; exact hpr
  have hr32 : r < 2 ^ 32 := hl.lt32 hrep.1.wf
  simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  rw [← hbp]
  simp only [hS, hB]
  xrun hk
  xcut (.finish σ x φ P r)
  · exact ⟨f, R4.com_next W K hC hsp rfl rfl rfl rfl (by first | rfl | exact hdf) hkept hsp16 hlimsp hsppk
      (Nat.le_refl _) (hloop.trans (ns_hit hp)) hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl),
      zx32 hr hr32, hl⟩
  · refine ⟨l, ?_⟩
    simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
      StoreCells2]
    rw [← hbp]
    simp only [hS, hB]
    xsep hm
  · show φ * 2 ^ 66 + 2 ^ 64 < n0
    lia

/-- The region's memory at the inline arms, as `kr_wcore_get`'s cells of the knot view's ghost and a frame
(`WcT2`'s equation, with the frame's words and the stack area as the rest). -/
theorem kw_mem {S B : BitVec 64} {x : KImg (KView.withEnv W)} {lim : BitVec 64} {φ : Nat} {F M R Fr2 : SepProp}
    {a : ConLecheX86.F2.Prove.Kept.WcoreGet.Args}
    (heq : (KCells (KView.withEnv W) S B x ∗ KnotWords S lim φ false ∗ (F ∗ M ∗ R)) =
      (ConLecheX86.F2.Prove.Kept.WcoreGet.Cells S B a ∗ Fr2)) :
    (F ∗ (KCells (KView.withEnv W) S B x ∗ KnotWords S lim φ false ∗ M) ∗ R) =
      (ConLecheX86.F2.Prove.Kept.WcoreGet.Cells S B a ∗ Fr2) := by
  rw [← heq]; ac_rfl

set_option maxHeartbeats 4000000 in
theorem ns_kwm_of (hGo : NsGo W K L) {k0 : Nat} (hk : XInfixAt code k0) {N : Needs} (H : Hyp W K L N) (f : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K (f + 1)) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur h k : Nat)
    (n0 : Nat) (hn0 : φ * 2 ^ 66 + 2 ^ 65 ≤ n0) (hd : y.a.d < 2 ^ 64)
    (s0 : MachineData) (l : Loc)
    (hcom : Com W K (f + 1) f y t σ x φ P (pk t P) (ML W K L f y (mf + 1) P cur) s0)
    (hbx : s0.regs.rbx.toBitVec.toNat = cur) (hdi : s0.regs.rdi.toBitVec.toNat = cur) (hφm : φ ≤ mf)
    (hf : y.a.f = false) (he : y.e = false) (a0 b0 : Handle) (happ : σ.store.viewE? cur = some (.app a0 b0))
    (hkk : Red.numArgsS σ.store cur 0 = some k) (hk1 : 1 ≤ k)
    (h16 : l.w16.toNat = k) (h32 : l.w32.toNat = h)
    (hh : Red.appFnS σ.store cur = some h) (hv : NodeE) (hhv : σ.store.viewE? h = some hv)
    (hstuck : Red.isStuckHeadN hv = false)
    (a : ConLecheX86.F2.Prove.Kept.WcoreGet.Args) (Fr2 : SepProp)
    (heq : (KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ false ∗
      (Fr L.r ra t y.a.d y.a.f l P ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat) ∗ R)) =
      (ConLecheX86.F2.Prove.Kept.WcoreGet.Cells y.S y.B a ∗ Fr2))
    (hn : a.n < 2 ^ 64)
    (hmissW : a.n = 0 → probeU y.fe false .whnfCore cur σ = .ok (none, σ)) :
    ExitS (fun a s' => Runs a s'
      ((cuts W K L (f + 1) y R ra t).Tgt ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__ns_kw_miss") s0
      (SepProp.Satisfies (ConLecheX86.F2.Prove.Kept.WcoreGet.Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec a ∗
        Fr2)) := by
  have hC := hcom
  obtain ⟨hS14, hB15, -, -, -, -, -, hsp, -, -, h14, h15, hdf, hkept, hsp16, hlimsp, hsppk, -, -, -, -, -, -, hrep,
    -, -, hacc, -, -⟩ := hC
  have hS : y.S = s0.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s0.regs.r15.toBitVec := by rw [h15, hB15]
  have hSr : RdOK s0.regs.r14.toBitVec 4096 := RdOK.of_wr (hS ▸ hacc.1.1)
  have hback : ∀ m, SepProp.Satisfies (Fr L.r ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x ∗
      KnotWords y.S y.lim φ y.e ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R) m ↔
      SepProp.Satisfies (ConLecheX86.F2.Prove.Kept.WcoreGet.Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec a ∗
        Fr2) m := by
    intro m
    rw [he, kw_mem W heq, hS, hB]
  have hloop := ns_loop (L := L) (fe := y.fe) (e := y.e) (k := K y.fe f y.e) (d := y.a.d) (c := y.a.f) (m := mf)
    (P := P) happ hh hhv hstuck
  refine ConLecheX86.F2.Prove.Kept.WcoreGet.InPlace.miss_ns hk a Fr2 s0 hSr hn ?_ ?_
  · intro fl dm hn0'
    have hp : (if !y.a.f then probeU y.fe y.e .whnfCore cur else Pure.pure none : RM (Option Handle)) σ =
        .ok (none, σ) := by rw [hf, he]; exact hmissW hn0'
    refine R4.exitS_conseq (fun m hm => (hback m).mpr hm)
      (hGo hk H f hbelow y R ra t σ x φ mf P cur h k n0 hn0 hd { s0 with status := fl, dmem := dm } l ?_ hbx
        hφm ?_ ?_ hkk hk1 h16 h32 hh hv hhv hstuck)
    · exact R4.com_next W K hcom hsp rfl rfl rfl rfl hdf hkept hsp16 hlimsp hsppk (Nat.le_refl _)
        (hloop.trans (ns_miss hp)) hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl)
    · exact .of_view happ (fun _ _ => nofun)
    · unfold LiveE; rw [hhv]; rfl
  · intro fl dm _
    refine R4.exitS_conseq (fun m hm => (hback m).mpr hm)
      (ns_kwc_of W K L hGo hk H f hbelow y R ra t σ x φ mf P cur h k n0 hn0 hd { s0 with status := fl, dmem := dm } l ?_
        hbx hdi hφm hf a0 b0 happ hkk hk1 h16 h32 hh hv hhv hstuck)
    exact R4.com_next W K hcom hsp rfl rfl rfl rfl hdf hkept hsp16 hlimsp hsppk (Nat.le_refl _) rfl hrep
      (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl)

set_option maxHeartbeats 16000000 in
/-- **The not-stuck spine**: the lookup, buffer A, the fill loop, the head (a λ inline, else `whnf_core`), then
the head itself back (`whnf_core__same_h`, by `same_h`), the peel or the non-λ spine. -/
theorem r_ns_of (hGo : NsGo W K L) {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K L N) (n : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K n) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ m : Nat) (P : List Handle) (cur : Handle) (k h : Nat)
    (hd : y.a.d < 2 ^ 64) :
    Reg W K L n y R ra t (.ns σ x φ m P cur k h) := by
  revert m; intro mf
  xenterE hk
  obtain ⟨f, hC, hbx, hφm, ⟨a0, b0, happ⟩, hh, hkk, ⟨hv, hhv, hstuck⟩⟩ := hpre
  have hC0 := hC
  obtain ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp, hsppk,
    hP120, rfl, hyφ, hφy, -, hmod, hrep, hgeo, hext, hacc, hlive, hcP⟩ := hC0
  clear hmem
  refine wpS_exists (fun l => ?_)
  refine wpS_pure_and (fun h16 => ?_)
  refine wpS_pure_and (fun h32 => ?_)
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have hwf := hrep.1.wf
  have hcur : ConLecheX86.F2.Prove.F7.KeyE σ.store cur := ConLecheX86.F2.Prove.F7.KeyE.of_view happ (fun _ _ => nofun)
  have hlh : LiveE σ.store h := by unfold LiveE; rw [hhv]; rfl
  have hc32 : cur < 2 ^ 32 := hcur.live.lt32 hwf
  have hk1 : 1 ≤ k := R4.numArgs_pos happ hkk
  have hloop := ns_loop (L := L) (fe := y.fe) (e := y.e) (k := K y.fe f y.e) (d := y.a.d) (c := y.a.f) (m := mf)
    (P := P) happ hh hhv hstuck
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
  rw [← hfr, ← hbp] at hsr hsw
  have hpkN := pk_toNat t P hP120
  have hSw : WrOK s.regs.r14.toBitVec 4096 := hS ▸ hacc.1.1
  have hpk16 : (pk t P).toNat % 16 = 0 := hsp16
  have hsl : cStackSlack = 331776 := rfl
  have hdi0 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = cur := zx32 hbx hc32
  have hSr : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hBacc : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hB ▸ hacc.1.2.1
  have hBrd : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hBacc
  rcases Bool.eq_false_or_eq_true y.e with he | he
  ·
    simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    rw [← hbp]
    simp only [hS, hB, he, Bool.toNat_true]
    xrun hk stops ["whnf_core__ns_go", "whnf_core__ns_kw_call"]
    ·
      show ExitS _ (Kraken.Labels.label! "whnf_core__ns_go") _ _
      have hf : y.a.f = true := R4.cheap_true (by assumption)
      have hp : (if !y.a.f then probeU y.fe y.e .whnfCore cur else Pure.pure none : RM (Option Handle)) σ =
          .ok (none, σ) := by rw [hf]; rfl
      refine R4.exitS_conseq ?_ (hGo hk H f hbelow y R ra t σ x φ mf P cur h k _ ?_ hd _ l ?_ ?_
        hφm hcur hlh hkk hk1 h16 h32 hh hv hhv hstuck)
      · intro m1 hm1
        refine SepProp.Satisfies.mono ?_ hm1
        simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
        rw [← hbp]
        simp only [hS, hB, he, Bool.toNat_true]
        xent
      · simp only [fuelOf, rank]; lia
      · exact R4.com_next W K hC hsp rfl rfl rfl rfl hdf hkept hsp16 hlimsp hsppk (Nat.le_refl _)
          (hloop.trans (ns_miss hp)) hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl)
      · exact hbx
    · show ExitS _ (Kraken.Labels.label! "whnf_core__ns_kw_call") _ _
      have hf : y.a.f = false := R4.cheap_false (by assumption)
      refine R4.exitS_conseq ?_ (ns_kwc_of W K L hGo hk H f hbelow y R ra t σ x φ mf P cur h k _ ?_ hd _ l ?_ ?_ ?_ hφm hf a0 b0
        happ hkk hk1 h16 h32 hh hv hhv hstuck)
      · intro m1 hm1
        refine SepProp.Satisfies.mono ?_ hm1
        simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
        rw [← hbp]
        simp only [hS, hB, he, Bool.toNat_true]
        xent
      · simp only [fuelOf, rank]; lia
      · exact R4.com_next W K hC hsp rfl rfl rfl rfl hdf hkept hsp16 hlimsp hsppk (Nat.le_refl _) rfl hrep
          (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl)
      · exact hbx
      · exact hdi0
  ·
    obtain ⟨a, Fr0, heq0, hah, hae, haus, hl2, hl5, hl32, hsok, han, hRB, hRT, hhit, hmiss⟩ :=
      H.t2 y.S y.B y.lim φ y.fe x σ cur emp hrep hcur.live hcur.nv hacc
    have hroom : y.lo.toNat + 64 ≤ (pk t P).toNat := by unfold cStackSlack at hlo; lia
    have heq := ConLecheX86.F2.Prove.Kept.with_room (F := Fr L.r ra t y.a.d y.a.f l P) (R := R) 64 heq0 hroom
    rw [show pk t P - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 64#64 by rw [hsp]] at heq
    generalize (Fr0 ∗ Fr L.r ra t y.a.d y.a.f l P ∗ memRegion y.lo ((pk t P).toNat - 64 - y.lo.toNat) ∗ R) = Fr1 at heq
    have hstk : StackAt 56 (s.regs.rsp.toBitVec - 8#64) := by
      have h8 : (s.regs.rsp.toBitVec - 8#64).toNat = (pk t P).toNat - 8 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      exact (area_at harea (r' := s.regs.rsp.toBitVec - 8#64) (by rw [h8]; lia) (by rw [h8]; lia)).guard (slack := 56) (by rw [h8]; lia)
    have hback : ∀ m, SepProp.Satisfies (Fr L.r ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x ∗
        KnotWords y.S y.lim φ y.e ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R) m ↔
        SepProp.Satisfies (ConLecheX86.F2.Prove.Kept.WcoreGet.Cells s.regs.r14.toBitVec s.regs.r15.toBitVec a ∗ (memRegion (s.regs.rsp.toBitVec - 64#64) 64 ∗ Fr1)) m := by
      intro m
      rw [he, kw_mem W heq, hS, hB]
    have hj0 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat < x.img.us.length := by rw [hdi0, ← haus]; lia
    rcases Bool.eq_false_or_eq_true (ConLecheX86.F2.Prove.Kept.smallU x.img.us cur) with hs0 | hs0
    ·
      have htag : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat 0#32)) - 5#32) = false := by
        rw [ConLecheX86.F2.Prove.Kept.TypeGet.tag_ult, hdi0, hs0]; rfl
      simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [← hbp]
      simp only [hS, hB, he, Bool.toNat_false]
      xstep 10
      ·
        show ExitS _ (Kraken.Labels.label! "whnf_core__ns_go") _ _
        have hf : y.a.f = true := R4.cheap_true (by assumption)
        have hp : (if !y.a.f then probeU y.fe y.e .whnfCore cur else Pure.pure none : RM (Option Handle)) σ =
            .ok (none, σ) := by rw [hf]; rfl
        refine R4.exitS_conseq ?_ (hGo hk H f hbelow y R ra t σ x φ mf P cur h k _ ?_ hd _ l ?_ ?_
          hφm hcur hlh hkk hk1 h16 h32 hh hv hhv hstuck)
        · intro m1 hm1
          refine SepProp.Satisfies.mono ?_ hm1
          simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
          rw [← hbp]
          simp only [hS, hB, he, Bool.toNat_false]
          xent
        · simp only [fuelOf, rank]; lia
        · exact R4.com_next W K hC hsp rfl rfl rfl rfl hdf hkept hsp16 hlimsp hsppk (Nat.le_refl _)
            (hloop.trans (ns_miss hp)) hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl)
        · exact hbx
      · show ExitS _ (Kraken.Labels.label! "whnf_core__ns_kw_t2m") _ _
        have hf : y.a.f = false := R4.cheap_false (by assumption)
        refine R4.exitS_conseq (fun m1 hm1 => (hback m1).mp ?_) (ConLecheX86.F2.Prove.Kept.WcoreGet.InPlace.t2m_ns hk a Fr1 _ ?_
          (by rw [hah]; exact hc32) hsok ?_ hRT (by rw [hah, haus]; exact hs0) hdf (by show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; exact hsp16) hstk H.far ?_ ?_)
        · refine SepProp.Satisfies.mono ?_ hm1
          simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
          rw [← hbp]
          simp only [hS, hB, he, Bool.toNat_false]
          xent
        · rw [hah]; exact hdi0
        · exact hSr
        · intro va vc vd z fl dm _ hp0
          refine ns_kwm_of W K L hGo hk H f hbelow y R ra t σ x φ mf P cur h k _ ?_ hd _ l ?_ ?_ ?_ hφm hf he a0 b0 happ hkk hk1
            h16 h32 hh hv hhv hstuck a (memRegion (s.regs.rsp.toBitVec - 64#64) 64 ∗ Fr1) heq han (hmiss hp0)
          · simp only [fuelOf, rank]; lia
          · exact R4.com_next W K hC hsp rfl rfl rfl rfl hdf hkept hsp16 hlimsp hsppk (Nat.le_refl _) rfl hrep
              (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl)
          · exact hbx
          · exact hdi0
        · intro va vc vd z fl dm hva hp0
          refine R4.exitS_conseq (fun m1 hm1 => (hback m1).mpr hm1) (ns_kwh W K L hk f y R ra t σ x φ mf P cur h _ ?_ _ l ?_
            hf a0 b0 happ hh hv hhv hstuck _ ?_ ?_ (hhit hp0).2)
          · simp only [fuelOf, rank]; lia
          · exact R4.com_next W K hC hsp rfl rfl rfl rfl hdf hkept hsp16 hlimsp hsppk (Nat.le_refl _) rfl hrep
              (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl)
          · exact hva
          · rw [he]; exact (hhit hp0).1
      ·
        simp only [htag, Bool.false_eq_true] at *
    ·
      have hj5 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat + 5 < x.img.us.length := by
        rw [hdi0]; have := hl5 (by rw [haus]; exact hs0); rw [haus] at this; lia
      have hp : ConLecheX86.F2.Prove.Kept.WcoreGet.plain a = (x.img.us.getD (cur + 5) 0#32).toNat := by
        rw [ConLecheX86.F2.Prove.Kept.WcoreGet.plain_big (x := a) (by rw [haus, hah]; exact hs0), haus, hah]
      simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [← hbp]
      simp only [hS, hB, he, Bool.toNat_false]
      xrun hk stops ["whnf_core__ns_go", "whnf_core__ns_kw_t2m", "whnf_core__ns_kw_hit", "whnf_core__ns_kw_miss"]
      ·
        show ExitS _ (Kraken.Labels.label! "whnf_core__ns_go") _ _
        have hf : y.a.f = true := R4.cheap_true (by assumption)
        have hp : (if !y.a.f then probeU y.fe y.e .whnfCore cur else Pure.pure none : RM (Option Handle)) σ =
            .ok (none, σ) := by rw [hf]; rfl
        refine R4.exitS_conseq ?_ (hGo hk H f hbelow y R ra t σ x φ mf P cur h k _ ?_ hd _ l ?_ ?_
          hφm hcur hlh hkk hk1 h16 h32 hh hv hhv hstuck)
        · intro m1 hm1
          refine SepProp.Satisfies.mono ?_ hm1
          simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
          rw [← hbp]
          simp only [hS, hB, he, Bool.toNat_false]
          xent
        · simp only [fuelOf, rank]; lia
        · exact R4.com_next W K hC hsp rfl rfl rfl rfl hdf hkept hsp16 hlimsp hsppk (Nat.le_refl _)
            (hloop.trans (ns_miss hp)) hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl)
        · exact hbx
      ·
        have hu : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat 0#32)) - 5#32) = false := by assumption
        rw [ConLecheX86.F2.Prove.Kept.TypeGet.tag_ult, hdi0, hs0] at hu
        exact absurd hu (by decide)
      · show ExitS _ (Kraken.Labels.label! "whnf_core__ns_kw_hit") _ _
        have hf : y.a.f = false := R4.cheap_false (by assumption)
        have hnz : (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat + 5) 0#32 == 0#32) = false := by assumption
        rw [hdi0] at hnz
        have hne : ConLecheX86.F2.Prove.Kept.WcoreGet.plain a ≠ 0 := by
          rw [hp]; intro h0
          have : x.img.us.getD (cur + 5) 0#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
          rw [this] at hnz; exact absurd hnz (by decide)
        refine R4.exitS_conseq ?_ (ns_kwh W K L hk f y R ra t σ x φ mf P cur h _ ?_ _ l ?_ hf a0 b0 happ hh hv hhv hstuck
          _ ?_ ?_ (hhit hne).2)
        · intro m1 hm1
          refine SepProp.Satisfies.mono ?_ hm1
          simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
          rw [← hbp]
          simp only [hS, hB, he, Bool.toNat_false]
          xent
        · simp only [fuelOf, rank]; lia
        · exact R4.com_next W K hC hsp rfl rfl rfl rfl hdf hkept hsp16 hlimsp hsppk (Nat.le_refl _) rfl hrep
            (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl)
        · show (BitVec.setWidth 64 (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat + 5) 0#32)).toNat = _
          rw [hdi0, BitVec.toNat_setWidth, hp]
          have := (x.img.us.getD (cur + 5) 0#32).isLt
          lia
        · rw [he]; exact (hhit hne).1
      · show ExitS _ (Kraken.Labels.label! "whnf_core__ns_kw_miss") _ _
        have hf : y.a.f = false := R4.cheap_false (by assumption)
        have hz : x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat + 5) 0#32 = 0#32 := by assumption
        rw [hdi0] at hz
        have hp0 : ConLecheX86.F2.Prove.Kept.WcoreGet.plain a = 0 := by rw [hp, hz]; rfl
        refine R4.exitS_conseq (fun m1 hm1 => (hback m1).mp ?_) (ns_kwm_of W K L hGo hk H f hbelow y R ra t σ x φ mf P cur h k _ ?_
          hd _ l ?_ ?_ ?_ hφm hf he a0 b0 happ hkk hk1 h16 h32 hh hv hhv hstuck a (memRegion (s.regs.rsp.toBitVec - 64#64) 64 ∗ Fr1) heq han (hmiss hp0))
        · refine SepProp.Satisfies.mono ?_ hm1
          simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
          rw [← hbp]
          simp only [hS, hB, he, Bool.toNat_false]
          xent
        · simp only [fuelOf, rank]; lia
        · exact R4.com_next W K hC hsp rfl rfl rfl rfl hdf hkept hsp16 hlimsp hsppk (Nat.le_refl _) rfl hrep
            (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl)
        · exact hbx
        · exact hdi0

end ConLecheX86.F2.Prove.F7.WhnfCore
