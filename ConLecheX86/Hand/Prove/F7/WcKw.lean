import ConLecheX86.F2.Prove.Kept.WcoreGet
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.Prove.F7.WcR4Aux
import ConLecheX86.F2.Prove.Kept.SideWalk

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept (SX smallU)

namespace ConLecheX86.F2.Prove.Kept.WcoreGet.InPlace

theorem exitS_mono {E : Int64 → MachineData → Prop} {a : Int64} {s : MachineData} {M M' : DataMem → Prop}
    (hM : ∀ m, M m → M' m) (h : ExitS E a s M') : ExitS E a s M :=
  fun m hm => h m (hM m hm)

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- **The probe loop at `whnf_core__ns_kw_probe`** (the site's copy of `kr_wcore_get__probe`, without the callee's
pushes): from a place `p` where the walk stands (`XImg.At`), every run reaches the miss head with `rax = 0` and the plain read `0`,
or the hit head with `rax` the plain read, nonzero. -/
theorem probe_ns {T : MachineState → Prop} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k)
    (x : Args) (Q : SepProp) (s0 : MachineData)
    (hdi : s0.regs.rdi.toBitVec.toNat = x.h) (hh : x.h < 2 ^ 32) (hsok : T2OK x.t2)
    (hS : RdOK s0.regs.r14.toBitVec 4096) (hT : RdOK x.t2.base (8 * x.t2.slots.length))
    (hs : smallU x.us x.h = true) (hdf : s0.df = false) (hal : s0.regs.rsp.toBitVec.toNat % 16 = 0) (hstk : StackAt 56 (s0.regs.rsp.toBitVec - 8#64))
    (hfar : (KrFarX.farC 1496#64 1504#64).Meets 56 (Kraken.Labels.label! "kr_far_t2m"))
    (hmiss : ∀ (va vc vd : UInt64) (z : RegZmms) (fl : StatusFlags) (dm : DataMem), va.toBitVec.toNat = 0 → plain x = 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__ns_kw_miss")
        { s0 with regs := { s0.regs with rax := va, rcx := vc, rdx := vd }, zmms := z, status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ (memRegion (s0.regs.rsp.toBitVec - 64#64) 64 ∗ Q))))
    (hhit : ∀ (va vc vd : UInt64) (z : RegZmms) (fl : StatusFlags) (dm : DataMem), va.toBitVec.toNat = plain x → plain x ≠ 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__ns_kw_hit")
        { s0 with regs := { s0.regs with rax := va, rcx := vc, rdx := vd }, zmms := z, status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ (memRegion (s0.regs.rsp.toBitVec - 64#64) 64 ∗ Q)))) :
    ∀ (j p : Nat), XImg.left (SX x.t2) x.h p = j → ∀ (va vc vd : UInt64) (z : RegZmms) (fl : StatusFlags) (dm : DataMem),
      vc.toBitVec = x.t2.base → va.toBitVec.toNat = 8 * p → XImg.At (SX x.t2) x.h p →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__ns_kw_probe")
        { s0 with regs := { s0.regs with rax := va, rcx := vc, rdx := vd }, zmms := z, status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ (memRegion (s0.regs.rsp.toBitVec - 64#64) 64 ∗ Q))) := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
  intro p hj va vc vd z fl dm hrcx hrax hat
  refine exit_runs (fun m0 hm0 => ?_)
  simp only [Cells, TowerCell, T2MCells, SideCells] at hm0
  rw [← hrcx] at hm0
  have hT' : RdOK vc.toBitVec (8 * x.t2.slots.length) := by rw [hrcx]; exact hT
  have hfree : XImg.Free (SX x.t2) := SP.free hsok.toSideOK
  xgoto hk hm0
  have hwl' : p < (SX x.t2).n := hat.lt
  have hwl : p < x.t2.slots.length := by rw [hsok.len]; exact hwl'
  have hi : va.toBitVec.toNat / 8 = p := by lia
  have hsl : x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 = (SX x.t2).slot p := by rw [hi]; rfl
  have hpow : (SX x.t2).n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hsok.lg_le
  xrun hk stops ["whnf_core__ns_kw_probe", "whnf_core__ns_kw_miss", "whnf_core__ns_kw_hit"]
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64) (by assumption)
    have hne := XGet.XB.lo32_of_ne hdi hh (by assumption)
    rw [hsl] at hnz hne
    have ho : XImg.Other (SX x.t2) x.h p := ⟨hnz, hne⟩
    have hra := XImg.next_bytes hrax (Nat.lt_of_lt_of_le hwl' hpow)
    have hg := grp_ne hra (by assumption)
    refine exitS_mono (fun m hm => ?_) (ih _ (hj ▸ XImg.left_next hfree ho hg) (p + 1) rfl _ _ _ _ _ _ hrcx hra (XImg.at_next hfree hsok.ord hsok.lg_pos hat ho hg))
    simp only [Cells, TowerCell, T2MCells, SideCells]
    rw [← hrcx]
    exact hm
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64) (by assumption)
    have hne := XGet.XB.lo32_of_ne hdi hh (by assumption)
    rw [hsl] at hnz hne
    have ho : XImg.Other (SX x.t2) x.h p := ⟨hnz, hne⟩
    have hra := XImg.next_bytes hrax (Nat.lt_of_lt_of_le hwl' hpow)
    have hg := grp_eq hra (by assumption)
    refine wpS_conseq (M' := Satisfies (((memRegion (s0.regs.rsp.toBitVec - 8#64) 8) ∗ memRegion (s0.regs.rsp.toBitVec - 8#64 - 56#64) 56) ∗ KrFarX.FarCells 1496#64 1504#64 s0.regs.r14.toBitVec (SX x.t2) ∗
      (((s0.regs.r14.toBitVec + 1512#64) ↦₆₄ BitVec.ofNat 64 (61 - x.t2.lg)) ∗ ((s0.regs.r14.toBitVec + 1520#64) ↦₆₄ BitVec.ofNat 64 x.t2.count) ∗
        ((s0.regs.r14.toBitVec + 1528#64) ↦₆₄ BitVec.ofNat 64 x.t2.limit) ∗ X86WP.Heap.pointsToWords32 s0.regs.r15.toBitVec x.us ∗ (XCells s0.regs.r14.toBitVec x.xt ∗ TowerCell s0.regs.r14.toBitVec x.e) ∗ ((s0.regs.r14.toBitVec + 536#64) ↦₆₄ BitVec.ofNat 64 x.n) ∗
        ((s0.regs.r14.toBitVec + 3888#64) ↦₃₂ BitVec.ofNat 32 x.n) ∗
        (LCells s0.regs.r14.toBitVec x.l ∗ ((s0.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)) ∗ Q))) (fun m hm => ?_) ?_
    · rw [← room64]
      show m ⊨ _ ∗ (((s0.regs.r14.toBitVec + 1504#64) ↦₆₄ BitVec.ofNat 64 ((x.t2.n - 1) * 8)) ∗ ((s0.regs.r14.toBitVec + 1496#64) ↦₆₄ x.t2.base) ∗ (x.t2.base ↦₆₄* x.t2.slots)) ∗ _
      simp only [TowerCell]
      rw [← hrcx]
      xsep hm
    xcallHe hfar with (⟨SX x.t2, x.h⟩ : KrFarX.FarArgs) (frame := F)
    case hd => decide
    case hmem =>
      simp only [KrFarX.farC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hacc => exact ⟨hS, hT⟩
    case hstk => exact hstk
    case hargs => exact ⟨hdi, hh, hsok.far, XImg.at_end hfree hsok.ord hsok.lg_pos hat ho hg⟩
    case hend => intro _ _ _ hends _; exact hends.elim
    case hret =>
      intro s1 hres
      refine far_back hdf (fun hax => ?_)
      simp only [farAfter]
      xrun hk stops ["whnf_core__ns_kw_probe"]
      refine exitS_mono (fun m hm => ?_) (ih _ (hj ▸ XImg.left_far hfree ho) _ rfl _ _ _ _ _ _ hrcx hax (XImg.at_far _ _))
      simp only [Cells, TowerCell, T2MCells, SideCells]
      rw [room64, show s0.regs.rsp.toBitVec - 8#64 - 56#64 = s0.regs.rsp.toBitVec - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      change m ⊨ _ ∗ _ ∗ (((s0.regs.r14.toBitVec + 1504#64) ↦₆₄ BitVec.ofNat 64 ((x.t2.n - 1) * 8)) ∗ ((s0.regs.r14.toBitVec + 1496#64) ↦₆₄ x.t2.base) ∗ (x.t2.base ↦₆₄* x.t2.slots)) ∗ _ at hm
      simp only [TowerCell] at hm
      xsep hm
  ·
    have hz : (SX x.t2).slot p = 0#64 := by rw [← hsl]; assumption
    have hnone := XImg.find_empty hfree hat hz
    refine exitS_mono (fun m hm => ?_) (hmiss _ _ _ _ _ _ ?_ ?_)
    · simp only [Cells, TowerCell, T2MCells, SideCells]
      rw [← hrcx]
      exact hm
    · rfl
    · rw [plain_small hs, SideGet.get_none hnone]
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64) (by assumption)
    have hl := XGet.XB.lo32_of_eq hdi hh (by assumption)
    rw [hsl] at hnz hl
    have hv := SideGet.get_some (XImg.find_here hfree hat hnz hl)
    have hnz0 : (BitVec.setWidth 32 (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32) == 0#32) = false := by assumption
    have hval : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32))).toNat = plain x := by
      rw [plain_small hs, hv, ← SideGet.hi32_val, ← hsl, hi_val]
    have hne : plain x ≠ 0 := by
      rw [← hval]; intro h0
      have : BitVec.setWidth 32 (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32) = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth] at h0
        rw [BitVec.toNat_zero]
        have := (BitVec.setWidth 32 (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32)).isLt
        lia
      rw [this] at hnz0; exact absurd hnz0 (by decide)
    refine exitS_mono (fun m hm => ?_) (hhit _ _ _ _ _ _ ?_ hne)
    · simp only [Cells, TowerCell, T2MCells, SideCells]
      rw [← hrcx]
      exact hm
    · exact hval
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64) (by assumption)
    have hl := XGet.XB.lo32_of_eq hdi hh (by assumption)
    rw [hsl] at hnz hl
    have hv := SideGet.get_some (XImg.find_here hfree hat hnz hl)
    have hz0 : BitVec.setWidth 32 (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32) = 0#32 := by assumption
    have hval : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32))).toNat = plain x := by
      rw [plain_small hs, hv, ← SideGet.hi32_val, ← hsl, hi_val]
    refine exitS_mono (fun m hm => ?_) (hmiss _ _ _ _ _ _ ?_ ?_)
    · simp only [Cells, TowerCell, T2MCells, SideCells]
      rw [← hrcx]
      exact hm
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32))).toNat = 0
      rw [hz0]; rfl
    · rw [← hval, hz0]; rfl

set_option maxHeartbeats 2000000 in
/-- **The T2M arm at `whnf_core__ns_kw_t2m`**: the first place of `h`'s path (`rax`) and T2M's base (`rcx`), then the
probe loop (`probe_ns`). -/
theorem t2m_ns {T : MachineState → Prop} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k)
    (x : Args) (Q : SepProp) (s0 : MachineData)
    (hdi : s0.regs.rdi.toBitVec.toNat = x.h) (hh : x.h < 2 ^ 32) (hsok : T2OK x.t2)
    (hS : RdOK s0.regs.r14.toBitVec 4096) (hT : RdOK x.t2.base (8 * x.t2.slots.length))
    (hs : smallU x.us x.h = true) (hdf : s0.df = false) (hal : s0.regs.rsp.toBitVec.toNat % 16 = 0) (hstk : StackAt 56 (s0.regs.rsp.toBitVec - 8#64))
    (hfar : (KrFarX.farC 1496#64 1504#64).Meets 56 (Kraken.Labels.label! "kr_far_t2m"))
    (hmiss : ∀ (va vc vd : UInt64) (z : RegZmms) (fl : StatusFlags) (dm : DataMem), va.toBitVec.toNat = 0 → plain x = 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__ns_kw_miss")
        { s0 with regs := { s0.regs with rax := va, rcx := vc, rdx := vd }, zmms := z, status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ (memRegion (s0.regs.rsp.toBitVec - 64#64) 64 ∗ Q))))
    (hhit : ∀ (va vc vd : UInt64) (z : RegZmms) (fl : StatusFlags) (dm : DataMem), va.toBitVec.toNat = plain x → plain x ≠ 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__ns_kw_hit")
        { s0 with regs := { s0.regs with rax := va, rcx := vc, rdx := vd }, zmms := z, status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ (memRegion (s0.regs.rsp.toBitVec - 64#64) 64 ∗ Q)))) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__ns_kw_t2m") s0
      (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ (memRegion (s0.regs.rsp.toBitVec - 64#64) 64 ∗ Q))) := by
  refine exit_runs (fun m0 hm0 => ?_)
  simp only [Cells, TowerCell, T2MCells, SideCells] at hm0
  xgoto hk hm0
  have hr0 := side_rax0 x.t2 (D := 10240#64) hsok.ord rfl (by decide) hdi hh hsok.lg_pos hsok.lg_le
  xrun hk stops ["whnf_core__ns_kw_probe"]
  refine exitS_mono (fun m hm => ?_) (probe_ns hk x Q s0 hdi hh hsok hS hT hs hdf hal hstk hfar hmiss hhit _ _ rfl _ _ _ _ _ _ rfl hr0 (XImg.at_home _ _))
  simp only [Cells, TowerCell, T2MCells, SideCells]
  exact hm

set_option maxHeartbeats 2000000 in
/-- **The miss head `whnf_core__ns_kw_miss`**: outside a phase (`S_OVL_N = 0`) on to the site's miss target `whnf_core__ns_go`;
inside one on to `whnf_core__ns_kw_call` (the call of `kr_wcore_get`). -/
theorem miss_ns {T : MachineState → Prop} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k)
    (x : Args) (Q : SepProp) (s0 : MachineData) (hS : RdOK s0.regs.r14.toBitVec 4096) (hn : x.n < 2 ^ 64)
    (hgo : ∀ (fl : StatusFlags) (dm : DataMem), x.n = 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__ns_go") { s0 with status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q)))
    (hcall : ∀ (fl : StatusFlags) (dm : DataMem), x.n ≠ 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__ns_kw_call")
        { s0 with status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q))) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__ns_kw_miss") s0
      (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q)) := by
  refine exit_runs (fun m0 hm0 => ?_)
  simp only [Cells, TowerCell, T2MCells, SideCells] at hm0
  xgoto hk hm0
  xrun hk stops ["whnf_core__ns_go", "whnf_core__ns_kw_call"]
  · have hN : BitVec.ofNat 64 x.n = 0#64 := by assumption
    refine exitS_mono (fun m hm => ?_) (hgo _ _ (ConLecheX86.Prove.Kept.TypeGet.n_eq hN hn))
    simp only [Cells, TowerCell, T2MCells, SideCells]
    exact hm
  · have hN : (BitVec.ofNat 64 x.n == 0#64) = false := by assumption
    refine exitS_mono (fun m hm => ?_) (hcall _ _ (ConLecheX86.Prove.Kept.TypeGet.n_ne hN))
    simp only [Cells, TowerCell, T2MCells, SideCells]
    exact hm

set_option maxHeartbeats 4000000 in
/-- **The probe loop at `whnf_core__proj_kw_probe`** (the site's copy of `kr_wcore_get__probe`, without the callee's
pushes): from a place `p` where the walk stands (`XImg.At`), every run reaches the miss head with `rax = 0` and the plain read `0`,
or the hit head with `rax` the plain read, nonzero. -/
theorem probe_proj {T : MachineState → Prop} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k)
    (x : Args) (Q : SepProp) (s0 : MachineData)
    (hdi : s0.regs.rdi.toBitVec.toNat = x.h) (hh : x.h < 2 ^ 32) (hsok : T2OK x.t2)
    (hS : RdOK s0.regs.r14.toBitVec 4096) (hT : RdOK x.t2.base (8 * x.t2.slots.length))
    (hs : smallU x.us x.h = true) (hdf : s0.df = false) (hal : s0.regs.rsp.toBitVec.toNat % 16 = 0) (hstk : StackAt 56 (s0.regs.rsp.toBitVec - 8#64))
    (hfar : (KrFarX.farC 1496#64 1504#64).Meets 56 (Kraken.Labels.label! "kr_far_t2m"))
    (hmiss : ∀ (va vc vd : UInt64) (z : RegZmms) (fl : StatusFlags) (dm : DataMem), va.toBitVec.toNat = 0 → plain x = 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__proj_kw_miss")
        { s0 with regs := { s0.regs with rax := va, rcx := vc, rdx := vd }, zmms := z, status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ (memRegion (s0.regs.rsp.toBitVec - 64#64) 64 ∗ Q))))
    (hhit : ∀ (va vc vd : UInt64) (z : RegZmms) (fl : StatusFlags) (dm : DataMem), va.toBitVec.toNat = plain x → plain x ≠ 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__proj_kw_hit")
        { s0 with regs := { s0.regs with rax := va, rcx := vc, rdx := vd }, zmms := z, status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ (memRegion (s0.regs.rsp.toBitVec - 64#64) 64 ∗ Q)))) :
    ∀ (j p : Nat), XImg.left (SX x.t2) x.h p = j → ∀ (va vc vd : UInt64) (z : RegZmms) (fl : StatusFlags) (dm : DataMem),
      vc.toBitVec = x.t2.base → va.toBitVec.toNat = 8 * p → XImg.At (SX x.t2) x.h p →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__proj_kw_probe")
        { s0 with regs := { s0.regs with rax := va, rcx := vc, rdx := vd }, zmms := z, status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ (memRegion (s0.regs.rsp.toBitVec - 64#64) 64 ∗ Q))) := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
  intro p hj va vc vd z fl dm hrcx hrax hat
  refine exit_runs (fun m0 hm0 => ?_)
  simp only [Cells, TowerCell, T2MCells, SideCells] at hm0
  rw [← hrcx] at hm0
  have hT' : RdOK vc.toBitVec (8 * x.t2.slots.length) := by rw [hrcx]; exact hT
  have hfree : XImg.Free (SX x.t2) := SP.free hsok.toSideOK
  xgoto hk hm0
  have hwl' : p < (SX x.t2).n := hat.lt
  have hwl : p < x.t2.slots.length := by rw [hsok.len]; exact hwl'
  have hi : va.toBitVec.toNat / 8 = p := by lia
  have hsl : x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 = (SX x.t2).slot p := by rw [hi]; rfl
  have hpow : (SX x.t2).n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hsok.lg_le
  xrun hk stops ["whnf_core__proj_kw_probe", "whnf_core__proj_kw_miss", "whnf_core__proj_kw_hit"]
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64) (by assumption)
    have hne := XGet.XB.lo32_of_ne hdi hh (by assumption)
    rw [hsl] at hnz hne
    have ho : XImg.Other (SX x.t2) x.h p := ⟨hnz, hne⟩
    have hra := XImg.next_bytes hrax (Nat.lt_of_lt_of_le hwl' hpow)
    have hg := grp_ne hra (by assumption)
    refine exitS_mono (fun m hm => ?_) (ih _ (hj ▸ XImg.left_next hfree ho hg) (p + 1) rfl _ _ _ _ _ _ hrcx hra (XImg.at_next hfree hsok.ord hsok.lg_pos hat ho hg))
    simp only [Cells, TowerCell, T2MCells, SideCells]
    rw [← hrcx]
    exact hm
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64) (by assumption)
    have hne := XGet.XB.lo32_of_ne hdi hh (by assumption)
    rw [hsl] at hnz hne
    have ho : XImg.Other (SX x.t2) x.h p := ⟨hnz, hne⟩
    have hra := XImg.next_bytes hrax (Nat.lt_of_lt_of_le hwl' hpow)
    have hg := grp_eq hra (by assumption)
    refine wpS_conseq (M' := Satisfies (((memRegion (s0.regs.rsp.toBitVec - 8#64) 8) ∗ memRegion (s0.regs.rsp.toBitVec - 8#64 - 56#64) 56) ∗ KrFarX.FarCells 1496#64 1504#64 s0.regs.r14.toBitVec (SX x.t2) ∗
      (((s0.regs.r14.toBitVec + 1512#64) ↦₆₄ BitVec.ofNat 64 (61 - x.t2.lg)) ∗ ((s0.regs.r14.toBitVec + 1520#64) ↦₆₄ BitVec.ofNat 64 x.t2.count) ∗
        ((s0.regs.r14.toBitVec + 1528#64) ↦₆₄ BitVec.ofNat 64 x.t2.limit) ∗ X86WP.Heap.pointsToWords32 s0.regs.r15.toBitVec x.us ∗ (XCells s0.regs.r14.toBitVec x.xt ∗ TowerCell s0.regs.r14.toBitVec x.e) ∗ ((s0.regs.r14.toBitVec + 536#64) ↦₆₄ BitVec.ofNat 64 x.n) ∗
        ((s0.regs.r14.toBitVec + 3888#64) ↦₃₂ BitVec.ofNat 32 x.n) ∗
        (LCells s0.regs.r14.toBitVec x.l ∗ ((s0.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)) ∗ Q))) (fun m hm => ?_) ?_
    · rw [← room64]
      show m ⊨ _ ∗ (((s0.regs.r14.toBitVec + 1504#64) ↦₆₄ BitVec.ofNat 64 ((x.t2.n - 1) * 8)) ∗ ((s0.regs.r14.toBitVec + 1496#64) ↦₆₄ x.t2.base) ∗ (x.t2.base ↦₆₄* x.t2.slots)) ∗ _
      simp only [TowerCell]
      rw [← hrcx]
      xsep hm
    xcallHe hfar with (⟨SX x.t2, x.h⟩ : KrFarX.FarArgs) (frame := F)
    case hd => decide
    case hmem =>
      simp only [KrFarX.farC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hacc => exact ⟨hS, hT⟩
    case hstk => exact hstk
    case hargs => exact ⟨hdi, hh, hsok.far, XImg.at_end hfree hsok.ord hsok.lg_pos hat ho hg⟩
    case hend => intro _ _ _ hends _; exact hends.elim
    case hret =>
      intro s1 hres
      refine far_back hdf (fun hax => ?_)
      simp only [farAfter]
      xrun hk stops ["whnf_core__proj_kw_probe"]
      refine exitS_mono (fun m hm => ?_) (ih _ (hj ▸ XImg.left_far hfree ho) _ rfl _ _ _ _ _ _ hrcx hax (XImg.at_far _ _))
      simp only [Cells, TowerCell, T2MCells, SideCells]
      rw [room64, show s0.regs.rsp.toBitVec - 8#64 - 56#64 = s0.regs.rsp.toBitVec - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      change m ⊨ _ ∗ _ ∗ (((s0.regs.r14.toBitVec + 1504#64) ↦₆₄ BitVec.ofNat 64 ((x.t2.n - 1) * 8)) ∗ ((s0.regs.r14.toBitVec + 1496#64) ↦₆₄ x.t2.base) ∗ (x.t2.base ↦₆₄* x.t2.slots)) ∗ _ at hm
      simp only [TowerCell] at hm
      xsep hm
  ·
    have hz : (SX x.t2).slot p = 0#64 := by rw [← hsl]; assumption
    have hnone := XImg.find_empty hfree hat hz
    refine exitS_mono (fun m hm => ?_) (hmiss _ _ _ _ _ _ ?_ ?_)
    · simp only [Cells, TowerCell, T2MCells, SideCells]
      rw [← hrcx]
      exact hm
    · rfl
    · rw [plain_small hs, SideGet.get_none hnone]
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64) (by assumption)
    have hl := XGet.XB.lo32_of_eq hdi hh (by assumption)
    rw [hsl] at hnz hl
    have hv := SideGet.get_some (XImg.find_here hfree hat hnz hl)
    have hnz0 : (BitVec.setWidth 32 (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32) == 0#32) = false := by assumption
    have hval : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32))).toNat = plain x := by
      rw [plain_small hs, hv, ← SideGet.hi32_val, ← hsl, hi_val]
    have hne : plain x ≠ 0 := by
      rw [← hval]; intro h0
      have : BitVec.setWidth 32 (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32) = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth] at h0
        rw [BitVec.toNat_zero]
        have := (BitVec.setWidth 32 (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32)).isLt
        lia
      rw [this] at hnz0; exact absurd hnz0 (by decide)
    refine exitS_mono (fun m hm => ?_) (hhit _ _ _ _ _ _ ?_ hne)
    · simp only [Cells, TowerCell, T2MCells, SideCells]
      rw [← hrcx]
      exact hm
    · exact hval
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64) (by assumption)
    have hl := XGet.XB.lo32_of_eq hdi hh (by assumption)
    rw [hsl] at hnz hl
    have hv := SideGet.get_some (XImg.find_here hfree hat hnz hl)
    have hz0 : BitVec.setWidth 32 (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32) = 0#32 := by assumption
    have hval : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32))).toNat = plain x := by
      rw [plain_small hs, hv, ← SideGet.hi32_val, ← hsl, hi_val]
    refine exitS_mono (fun m hm => ?_) (hmiss _ _ _ _ _ _ ?_ ?_)
    · simp only [Cells, TowerCell, T2MCells, SideCells]
      rw [← hrcx]
      exact hm
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32))).toNat = 0
      rw [hz0]; rfl
    · rw [← hval, hz0]; rfl

set_option maxHeartbeats 2000000 in
/-- **The T2M arm at `whnf_core__proj_kw_t2m`**: the first place of `h`'s path (`rax`) and T2M's base (`rcx`), then the
probe loop (`probe_proj`). -/
theorem t2m_proj {T : MachineState → Prop} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k)
    (x : Args) (Q : SepProp) (s0 : MachineData)
    (hdi : s0.regs.rdi.toBitVec.toNat = x.h) (hh : x.h < 2 ^ 32) (hsok : T2OK x.t2)
    (hS : RdOK s0.regs.r14.toBitVec 4096) (hT : RdOK x.t2.base (8 * x.t2.slots.length))
    (hs : smallU x.us x.h = true) (hdf : s0.df = false) (hal : s0.regs.rsp.toBitVec.toNat % 16 = 0) (hstk : StackAt 56 (s0.regs.rsp.toBitVec - 8#64))
    (hfar : (KrFarX.farC 1496#64 1504#64).Meets 56 (Kraken.Labels.label! "kr_far_t2m"))
    (hmiss : ∀ (va vc vd : UInt64) (z : RegZmms) (fl : StatusFlags) (dm : DataMem), va.toBitVec.toNat = 0 → plain x = 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__proj_kw_miss")
        { s0 with regs := { s0.regs with rax := va, rcx := vc, rdx := vd }, zmms := z, status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ (memRegion (s0.regs.rsp.toBitVec - 64#64) 64 ∗ Q))))
    (hhit : ∀ (va vc vd : UInt64) (z : RegZmms) (fl : StatusFlags) (dm : DataMem), va.toBitVec.toNat = plain x → plain x ≠ 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__proj_kw_hit")
        { s0 with regs := { s0.regs with rax := va, rcx := vc, rdx := vd }, zmms := z, status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ (memRegion (s0.regs.rsp.toBitVec - 64#64) 64 ∗ Q)))) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__proj_kw_t2m") s0
      (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ (memRegion (s0.regs.rsp.toBitVec - 64#64) 64 ∗ Q))) := by
  refine exit_runs (fun m0 hm0 => ?_)
  simp only [Cells, TowerCell, T2MCells, SideCells] at hm0
  xgoto hk hm0
  have hr0 := side_rax0 x.t2 (D := 10240#64) hsok.ord rfl (by decide) hdi hh hsok.lg_pos hsok.lg_le
  xrun hk stops ["whnf_core__proj_kw_probe"]
  refine exitS_mono (fun m hm => ?_) (probe_proj hk x Q s0 hdi hh hsok hS hT hs hdf hal hstk hfar hmiss hhit _ _ rfl _ _ _ _ _ _ rfl hr0 (XImg.at_home _ _))
  simp only [Cells, TowerCell, T2MCells, SideCells]
  exact hm

set_option maxHeartbeats 2000000 in
/-- **The miss head `whnf_core__proj_kw_miss`**: outside a phase (`S_OVL_N = 0`) on to the site's miss target `whnf_core__proj_go`;
inside one on to `whnf_core__proj_kw_call` (the call of `kr_wcore_get`). -/
theorem miss_proj {T : MachineState → Prop} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k)
    (x : Args) (Q : SepProp) (s0 : MachineData) (hS : RdOK s0.regs.r14.toBitVec 4096) (hn : x.n < 2 ^ 64)
    (hgo : ∀ (fl : StatusFlags) (dm : DataMem), x.n = 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__proj_go") { s0 with status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q)))
    (hcall : ∀ (fl : StatusFlags) (dm : DataMem), x.n ≠ 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__proj_kw_call")
        { s0 with status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q))) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core__proj_kw_miss") s0
      (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q)) := by
  refine exit_runs (fun m0 hm0 => ?_)
  simp only [Cells, TowerCell, T2MCells, SideCells] at hm0
  xgoto hk hm0
  xrun hk stops ["whnf_core__proj_go", "whnf_core__proj_kw_call"]
  · have hN : BitVec.ofNat 64 x.n = 0#64 := by assumption
    refine exitS_mono (fun m hm => ?_) (hgo _ _ (ConLecheX86.Prove.Kept.TypeGet.n_eq hN hn))
    simp only [Cells, TowerCell, T2MCells, SideCells]
    exact hm
  · have hN : (BitVec.ofNat 64 x.n == 0#64) = false := by assumption
    refine exitS_mono (fun m hm => ?_) (hcall _ _ (ConLecheX86.Prove.Kept.TypeGet.n_ne hN))
    simp only [Cells, TowerCell, T2MCells, SideCells]
    exact hm

end ConLecheX86.F2.Prove.Kept.WcoreGet.InPlace
