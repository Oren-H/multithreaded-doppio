import ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode
import ConLecheX86.F2.Prove.F7.WcR4

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept (SX smallU)

namespace ConLecheX86.Hand.Prove.F7.WhnfCoreUaKw

/-- `whnf_core_ua`'s blocks from `whnf_core_ua__kw_miss` to `whnf_core_ua__kw_t2miss`, one per label. -/
def uaKwT : Program :=
  ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_kw_miss ++ ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_kw_call ++
    ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_kw_hit ++ ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_kw_t2m ++
    ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_kw_probe ++ ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_kw_t2hit ++
    ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_kw_t2miss

open ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode in
/-- `uaKwT` inside `whnf_core_ua`'s blocks. -/
theorem uaKwT_infix_of_ua [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.codeUA k) :
    ∃ k', XInfixAt uaKwT k' := by
  have h1 := hk
  simp only [codeUA] at h1
  have h2 := h1.append_left.append_left
  rw [show uaPre ++ uaKw ++ uaHit ++ uaT2 = uaPre ++ uaKwT by
      simp only [uaKw, uaHit, uaT2, uaKwT, List.append_assoc]] at h2
  exact ⟨_, h2.append_right⟩

section Sites

open ConLecheX86.F2.Prove.Kept ConLecheX86.F2.Prove.Kept.WcoreGet ConLecheX86.F2.Prove.Kept.WcoreGet.InPlace

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- **The probe loop at `whnf_core_ua__kw_probe`** (the site's copy of `kr_wcore_get__probe`, without the callee's
pushes): from the `d`-th slot of `h`'s chain, every run reaches the miss head with `rax = 0` and the plain read `0`,
or the hit head with `rax` the plain read, nonzero. -/
theorem probe_ua {T : MachineState → Prop} {k : Nat} (hk : XInfixAt uaKwT k)
    (x : ConLecheX86.F2.Prove.Kept.WcoreGet.Args) (Q : SepProp) (s0 : MachineData)
    (hdi : s0.regs.rdi.toBitVec.toNat = x.h) (hh : x.h < 2 ^ 32) (hsok : SideOK x.t2)
    (hS : RdOK s0.regs.r14.toBitVec 4096) (hT : RdOK x.t2.base (8 * x.t2.slots.length))
    (hs : smallU x.us x.h = true)
    (hmiss : ∀ (va vc vd : UInt64) (fl : StatusFlags) (dm : DataMem), va.toBitVec.toNat = 0 → plain x = 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core_ua__kw_miss")
        { s0 with regs := { s0.regs with rax := va, rcx := vc, rdx := vd }, status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q)))
    (hhit : ∀ (va vc vd : UInt64) (fl : StatusFlags) (dm : DataMem), va.toBitVec.toNat = plain x → plain x ≠ 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core_ua__kw_hit")
        { s0 with regs := { s0.regs with rax := va, rcx := vc, rdx := vd }, status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q))) :
    ∀ (j d : Nat), (SX x.t2).n - d = j → ∀ (va vc vd : UInt64) (fl : StatusFlags) (dm : DataMem),
      vc.toBitVec = x.t2.base →
      va.toBitVec.toNat = 8 * (SX x.t2).walk ((SX x.t2).home x.h) d → d < (SX x.t2).n →
      (SX x.t2).findAux x.h ((SX x.t2).n - d) d = (SX x.t2).find x.h →
      (∀ e, e < d → (SX x.t2).slot ((SX x.t2).walk ((SX x.t2).home x.h) e) ≠ 0#64) →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core_ua__kw_probe")
        { s0 with regs := { s0.regs with rax := va, rcx := vc, rdx := vd }, status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q)) := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
  intro d hj va vc vd fl dm hrcx hrax hd hfind hprev
  refine exit_runs (fun m0 hm0 => ?_)
  simp only [Cells, TowerCell, T2MCells, SideCells] at hm0
  rw [← hrcx] at hm0
  have hT' : RdOK vc.toBitVec (8 * x.t2.slots.length) := by rw [hrcx]; exact hT
  xgoto hk hm0
  have hwl' : (SX x.t2).walk ((SX x.t2).home x.h) d < (SX x.t2).n := XGet.XL.walk_lt _ _ _
  have hwl : (SX x.t2).walk ((SX x.t2).home x.h) d < x.t2.slots.length := by rw [hsok.len]; exact hwl'
  have hi : va.toBitVec.toNat / 8 = (SX x.t2).walk ((SX x.t2).home x.h) d := by omega
  have hnd : (SX x.t2).n - d = ((SX x.t2).n - (d + 1)) + 1 := by omega
  have hsl : x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 =
      (SX x.t2).slot ((SX x.t2).walk ((SX x.t2).home x.h) d) := by
    rw [hi]; rfl
  have hpow : (SX x.t2).n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hsok.lg_le
  xrun hk stops ["whnf_core_ua__kw_probe", "whnf_core_ua__kw_miss", "whnf_core_ua__kw_hit"]
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64) (by assumption)
    have hne := XGet.XB.lo32_of_ne hdi hh (by assumption)
    rw [hsl] at hnz hne
    have hd1 : d + 1 < (SX x.t2).n := by
      refine Nat.lt_of_not_le fun hc => ?_
      obtain ⟨de, hde, hz⟩ := SP.exists_empty hsok ((SX x.t2).home x.h)
      rcases Nat.lt_or_ge de d with h | h
      · exact hprev de h hz
      · have : de = d := by omega
        subst this; exact hnz hz
    refine exitS_mono (fun m hm => ?_)
      (ih ((SX x.t2).n - (d + 1)) (by omega) (d + 1) rfl _ _ _ _ _ hrcx ?_ hd1 ?_ ?_)
    · simp only [Cells, TowerCell, T2MCells, SideCells]
      rw [← hrcx]
      exact hm
    · show ((va.toBitVec + 8#64) &&& BitVec.ofNat 64 (((SX x.t2).n - 1) * 8)).toNat =
        8 * (SX x.t2).walk ((SX x.t2).home x.h) (d + 1)
      rw [XGet.XB.wrap8 (SX x.t2) hrax hwl' hsok.lg_le, XGet.XL.walk_succ]
    · rw [← hfind, hnd, XGet.XL.findAux_next (SX x.t2) hnz hne]
    · intro e he
      rcases Nat.lt_or_ge e d with h | h
      · exact hprev e h
      · have : e = d := by omega
        subst this; exact hnz
  ·
    have hz : (SX x.t2).slot ((SX x.t2).walk ((SX x.t2).home x.h) d) = 0#64 := by rw [← hsl]; assumption
    have hnone : (SX x.t2).find x.h = none := by rw [← hfind, hnd, XGet.XL.findAux_miss (SX x.t2) hz]
    refine exitS_mono (fun m hm => ?_) (hmiss _ _ _ _ _ ?_ ?_)
    · simp only [Cells, TowerCell, T2MCells, SideCells]
      rw [← hrcx]
      exact hm
    · rfl
    · rw [plain_small hs, SideGet.get_none hnone]
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64) (by assumption)
    have hl := XGet.XB.lo32_of_eq hdi hh (by assumption)
    rw [hsl] at hnz hl
    have hsome : (SX x.t2).find x.h = some ((SX x.t2).walk ((SX x.t2).home x.h) d) := by
      rw [← hfind, hnd, XGet.XL.findAux_hit (SX x.t2) hnz hl]
    have hv := SideGet.get_some hsome
    have hnz0 : (BitVec.setWidth 32 (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32) == 0#32) =
      false := by assumption
    have hval : (BitVec.setWidth 64 (BitVec.setWidth 32
        (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32))).toNat = plain x := by
      rw [plain_small hs, hv, ← SideGet.hi32_val, ← hsl, hi_val]
    have hne : plain x ≠ 0 := by
      rw [← hval]; intro h0
      have : BitVec.setWidth 32 (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32) = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth] at h0
        rw [BitVec.toNat_zero]
        have := (BitVec.setWidth 32 (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32)).isLt
        omega
      rw [this] at hnz0; exact absurd hnz0 (by decide)
    refine exitS_mono (fun m hm => ?_) (hhit _ _ _ _ _ ?_ hne)
    · simp only [Cells, TowerCell, T2MCells, SideCells]
      rw [← hrcx]
      exact hm
    · exact hval
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64) (by assumption)
    have hl := XGet.XB.lo32_of_eq hdi hh (by assumption)
    rw [hsl] at hnz hl
    have hsome : (SX x.t2).find x.h = some ((SX x.t2).walk ((SX x.t2).home x.h) d) := by
      rw [← hfind, hnd, XGet.XL.findAux_hit (SX x.t2) hnz hl]
    have hv := SideGet.get_some hsome
    have hz0 : BitVec.setWidth 32 (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32) = 0#32 := by
      assumption
    have hval : (BitVec.setWidth 64 (BitVec.setWidth 32
        (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32))).toNat = plain x := by
      rw [plain_small hs, hv, ← SideGet.hi32_val, ← hsl, hi_val]
    refine exitS_mono (fun m hm => ?_) (hmiss _ _ _ _ _ ?_ ?_)
    · simp only [Cells, TowerCell, T2MCells, SideCells]
      rw [← hrcx]
      exact hm
    · show (BitVec.setWidth 64 (BitVec.setWidth 32
        (x.t2.slots.getD (va.toBitVec.toNat / 8) 0#64 >>> 32))).toNat = 0
      rw [hz0]; rfl
    · rw [← hval, hz0]; rfl

set_option maxHeartbeats 2000000 in
/-- **The T2M arm at `whnf_core_ua__kw_t2m`**: the home slot of `h` (`rax`) and T2M's base (`rcx`), then the
probe loop (`probe_ua`). -/
theorem t2m_ua {T : MachineState → Prop} {k : Nat} (hk : XInfixAt uaKwT k)
    (x : ConLecheX86.F2.Prove.Kept.WcoreGet.Args) (Q : SepProp) (s0 : MachineData)
    (hdi : s0.regs.rdi.toBitVec.toNat = x.h) (hh : x.h < 2 ^ 32) (hsok : SideOK x.t2)
    (hS : RdOK s0.regs.r14.toBitVec 4096) (hT : RdOK x.t2.base (8 * x.t2.slots.length))
    (hs : smallU x.us x.h = true)
    (hmiss : ∀ (va vc vd : UInt64) (fl : StatusFlags) (dm : DataMem), va.toBitVec.toNat = 0 → plain x = 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core_ua__kw_miss")
        { s0 with regs := { s0.regs with rax := va, rcx := vc, rdx := vd }, status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q)))
    (hhit : ∀ (va vc vd : UInt64) (fl : StatusFlags) (dm : DataMem), va.toBitVec.toNat = plain x → plain x ≠ 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core_ua__kw_hit")
        { s0 with regs := { s0.regs with rax := va, rcx := vc, rdx := vd }, status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q))) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core_ua__kw_t2m") s0
      (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q)) := by
  refine exit_runs (fun m0 hm0 => ?_)
  simp only [Cells, TowerCell, T2MCells, SideCells] at hm0
  xgoto hk hm0
  have hr0 := XGet.XB.rax0 (SX x.t2) hdi hsok.lg_pos hsok.lg_le
  have hf0 : (SX x.t2).findAux x.h ((SX x.t2).n - 0) 0 = (SX x.t2).find x.h := by rw [Nat.sub_zero]; rfl
  xrun hk stops ["whnf_core_ua__kw_probe"]
  refine exitS_mono (fun m hm => ?_)
    (probe_ua hk x Q s0 hdi hh hsok hS hT hs hmiss hhit _ 0 rfl _ _ _ _ _ rfl hr0 (Nat.two_pow_pos _) hf0
      (fun e he => absurd he (Nat.not_lt_zero e)))
  simp only [Cells, TowerCell, T2MCells, SideCells]
  exact hm

set_option maxHeartbeats 2000000 in
/-- **The miss head `whnf_core_ua__kw_miss`**: outside a phase (`S_OVL_N = 0`) on to the site's miss target `whnf_core_ua__go`;
inside one on to `whnf_core_ua__kw_call` (the call of `kr_wcore_get`). -/
theorem miss_ua {T : MachineState → Prop} {k : Nat} (hk : XInfixAt uaKwT k)
    (x : ConLecheX86.F2.Prove.Kept.WcoreGet.Args) (Q : SepProp) (s0 : MachineData) (hS : RdOK s0.regs.r14.toBitVec 4096) (hn : x.n < 2 ^ 64)
    (hgo : ∀ (fl : StatusFlags) (dm : DataMem), x.n = 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core_ua__go") { s0 with status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q)))
    (hcall : ∀ (fl : StatusFlags) (dm : DataMem), x.n ≠ 0 →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core_ua__kw_call")
        { s0 with status := fl, dmem := dm }
        (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q))) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "whnf_core_ua__kw_miss") s0
      (SepProp.Satisfies (Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec x ∗ Q)) := by
  refine exit_runs (fun m0 hm0 => ?_)
  simp only [Cells, TowerCell, T2MCells, SideCells] at hm0
  xgoto hk hm0
  xrun hk stops ["whnf_core_ua__go", "whnf_core_ua__kw_call"]
  · have hN : BitVec.ofNat 64 x.n = 0#64 := by assumption
    refine exitS_mono (fun m hm => ?_) (hgo _ _ (ConLecheX86.Prove.Kept.TypeGet.n_eq hN hn))
    simp only [Cells, TowerCell, T2MCells, SideCells]
    exact hm
  · have hN : (BitVec.ofNat 64 x.n == 0#64) = false := by assumption
    refine exitS_mono (fun m hm => ?_) (hcall _ _ (ConLecheX86.Prove.Kept.TypeGet.n_ne hN))
    simp only [Cells, TowerCell, T2MCells, SideCells]
    exact hm

end Sites

end ConLecheX86.Hand.Prove.F7.WhnfCoreUaKw

open ConLeche
open ConLecheX86.Model.WhnfCoreH
open ConLecheX86.Hand.Model.ProjLazy

namespace ConLecheX86.F2.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore
open_if_ns ConLecheX86.F2.Prove.F7

section UaKw

/-- A memory that satisfies `∃∗ x, P x` satisfies `P x` for some `x`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaKw.uaSatEx {α : Sort _} {P : α → SepProp} {m : DataMem}
    (h : SepProp.Satisfies (∃∗ x, P x) m) : ∃ x, SepProp.Satisfies (P x) m := by
  obtain ⟨hp, ⟨x, hx⟩, hk⟩ := h
  exact ⟨x, hp, hx, hk⟩

/-- A memory that satisfies `⌜φ⌝ ∗ P` witnesses `φ` and satisfies `P`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaKw.uaSatPure {φ : Prop} {P : SepProp} {m : DataMem}
    (h : SepProp.Satisfies (⌜φ⌝ ∗ P) m) : φ ∧ SepProp.Satisfies P m := by
  obtain ⟨hh, hQ, hk⟩ := h
  simp only [pure_sepConj] at hQ
  exact ⟨hQ.1, hh, hQ.2, hk⟩

/-- A memory that satisfies `P x` with `φ x` satisfies `∃∗ y, ⌜φ y⌝ ∗ P y`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaKw.uaSatAny {α : Sort _} {φ : α → Prop} {P : α → SepProp}
    {m : DataMem} (x : α) (hφ : φ x) (h : SepProp.Satisfies (P x) m) :
    SepProp.Satisfies (∃∗ y, ⌜φ y⌝ ∗ P y) m :=
  SepProp.Satisfies.mono
    (SepProp.entails_trans (SepProp.pure_intro hφ) (sepExists_intro (P := fun y => ⌜φ y⌝ ∗ P y) x)) h

variable [XHost]

/-- Opening the existential of the memory assertion of a `wpS`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaKw.uaWpEx {α : Sort _} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : α → SepProp}
    (h : ∀ x, wpS p Q E s (SepProp.Satisfies (P x))) : wpS p Q E s (SepProp.Satisfies (∃∗ x, P x)) := by
  intro m hm
  obtain ⟨x, hx⟩ := ConLecheX86.Hand.Prove.F7.WhnfCoreUaKw.uaSatEx hm
  exact h x m hx

/-- A pure fact in front of the memory assertion of a `wpS` is a hypothesis. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaKw.uaWpPure {φ : Prop} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp}
    (h : φ → wpS p Q E s (SepProp.Satisfies P)) : wpS p Q E s (SepProp.Satisfies (⌜φ⌝ ∗ P)) := by
  intro m hm
  obtain ⟨hφ, hP⟩ := ConLecheX86.Hand.Prove.F7.WhnfCoreUaKw.uaSatPure hm
  exact h hφ m hP

variable (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : Lim2)

/-- `WhnfCoreUaCuts.MemB` from its parts. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaKw.uaMemB {y : KArgs (KView.withEnv W) HD} {R : SepProp}
    {ra : Int64} {t : MachineData} {x : KImg (KView.withEnv W)} {φ v : Nat} {ws : List (BitVec 32)} (l : Loc)
    {m : DataMem} (h16 : l.w16.toNat = ws.length) (h24 : l.w24.toNat = bufSz ws.length) (h32 : l.w32.toNat = v)
    (hm : SepProp.Satisfies (Fr ra t y.a.d false l [] ∗
      Buf (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length) ws (bufSz ws.length) ∗
      (KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
        memRegion y.lo ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length).toNat - y.lo.toNat)) ∗ R) m) :
    SepProp.Satisfies (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.MemB W y R ra t x φ v ws) m := by
  unfold ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.MemB
  exact ConLecheX86.Hand.Prove.F7.WhnfCoreUaKw.uaSatAny l ⟨h16, h24, h32⟩ hm

set_option maxHeartbeats 16000000 in
/-- **The region of the cut `kwT2m`** (`whnf_core_ua__kw_t2m`: the plain tower, `A` a 12-byte node): the probe of
T2M (`t2m_ua`) over the ghost of the knot's plain read (`H.t2`); a nonzero answer `r` goes to the cut `hit` with the
model's probe answering `r` (`ns_hit`); a miss outside an overlay goes to `go` with the probe answering `none`, `A`'s
arguments read and the λ head's peel from argument 1; a miss inside an overlay goes to `kwCall`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaKw.r_kwT2m {k : Nat}
    (hk : XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaKw.uaKwT k) {N : Needs} (H : Hyp W K L N) (nua n : Nat)
    (y : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState)
    (x : KImg (KView.withEnv W)) (φ mf A v : Nat) (ws : List (BitVec 32)) :
    (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts W K L nua n y R ra t).Region
      ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (KView.withEnv W) K nua n).Outcome 0 y R ra t)
      (.kwT2m σ x φ mf A v ws) := by
  intro s (hpre : ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Pr W K L nua n y t σ x φ mf A v ws s ∧ y.e = false ∧
      ConLecheX86.F2.Prove.Kept.smallU x.img.us A = true) m
    (hmem : SepProp.Satisfies (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.MemB W y R ra t x φ v ws) m)
  obtain ⟨⟨f, σ2, x2, φ2, hEnt, hMade, hφ2, hC, hbx, hdi, h13, hφm, hA, hroom⟩, he, hsm⟩ := hpre
  obtain ⟨l, hl⟩ := ConLecheX86.Hand.Prove.F7.WhnfCoreUaKw.uaSatEx hmem
  obtain ⟨⟨h16, h24, h32⟩, hm⟩ := ConLecheX86.Hand.Prove.F7.WhnfCoreUaKw.uaSatPure hl
  have hA0 := hA
  obtain ⟨hlA, hlv, hlws, h1ws, hnA, hfA, hargs, ⟨a0, b0, happ⟩, ty, body, hlam⟩ := hA0
  have hC0 := hC
  obtain ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp, hsppk,
    hP120, hn, hyφ, hφy, -, hmod, hrep, hgeo, hext, hacc, hlive, hcP⟩ := hC0
  dsimp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.yv] at hS14 hB15 hyφ hφy
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have hwf := hrep.1.wf
  have hc32 : A < 2 ^ 32 := hlA.lt32 hwf
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [← hS]; exact hacc.1.1
  have hSr : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  obtain ⟨a, Fr2, heq, hah, hae, haus, hl2, hl5, hl32, hsok, han, hRB, hRT, hhitW, hmissW⟩ :=
    H.t2 y.S y.B y.lim φ y.fe x σ A
      (Fr ra t y.a.d false l [] ∗ Buf (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length) ws (bufSz ws.length) ∗
        memRegion y.lo ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length).toNat - y.lo.toNat) ∗ R)
      hrep hlA hacc
  have hEq : (Fr ra t y.a.d false l [] ∗
      Buf (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length) ws (bufSz ws.length) ∗
      (KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ false ∗
        memRegion y.lo ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length).toNat - y.lo.toNat)) ∗ R) =
      (ConLecheX86.F2.Prove.Kept.WcoreGet.Cells y.S y.B a ∗ Fr2) := by
    rw [← heq]; ac_rfl
  have hback : ∀ m', SepProp.Satisfies (Fr ra t y.a.d false l [] ∗
      Buf (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length) ws (bufSz ws.length) ∗
      (KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
        memRegion y.lo ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length).toNat - y.lo.toNat)) ∗ R) m' ↔
      SepProp.Satisfies (ConLecheX86.F2.Prove.Kept.WcoreGet.Cells s.regs.r14.toBitVec s.regs.r15.toBitVec a ∗ Fr2)
        m' := by
    intro m'
    rw [he, hEq, hS, hB]
  have hloop := ns_loop (L := L) (fe := y.fe) (e := y.e) (k := K y.fe (f' + 1) y.e) (d := y.a.d) (c := false)
    (m := mf) (P := []) happ hfA hlam (rfl : Red.isStuckHeadN (.lam ty body) = false)
  have hargsA : Red.appArgsArr A σ = .ok (hs ws, σ) := ConLecheX86.Prove.F7.WhnfCore.appArgsArr_run hargs
  have hsz : 0 < (hs ws).size := by rw [hs_size]; omega
  have hrestGo : (if !false then probeU y.fe y.e .whnfCore A else pure none : RM (Option Handle)) σ =
      .ok (none, σ) →
      whnfCoreLoopPF2 L y.fe y.e (K y.fe (f' + 1) y.e) y.a.d false (mf + 1) [] A σ =
        peelRest L y.fe y.e (K y.fe (f' + 1) y.e) y.a.d false mf [] A body (hs ws) 1 σ := fun hp =>
    hloop.trans ((ns_miss hp).trans ((R4.nsBody_args hargsA).trans
      ((R4.ncRest_call (core_lam H.hKC hlam)).trans (nlRest_lam hlam hsz))))
  have hrestHit : ∀ r : Handle,
      (if !false then probeU y.fe y.e .whnfCore A else pure none : RM (Option Handle)) σ = .ok (some r, σ) →
      whnfCoreLoopPF2 L y.fe y.e (K y.fe (f' + 1) y.e) y.a.d false (mf + 1) [] A σ =
        finH L y.fe y.e false [] r σ := fun r hp =>
    hloop.trans (ns_hit hp)
  refine (ConLecheX86.Hand.Prove.F7.WhnfCoreUaKw.t2m_ua
    (T := (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts W K L nua n y R ra t).Tgt
      ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (KView.withEnv W) K nua n).Outcome 0 y R ra t) (2 ^ 160))
    hk a Fr2 s (by rw [hah]; exact hdi) (by rw [hah]; exact hc32) hsok hSr hRT (by rw [hah, haus]; exact hsm)
    ?_ ?_) m ((hback m).mp hm)
  ·
    intro va vc vd fl dm _ hp0
    refine ConLecheX86.Hand.Prove.F7.WhnfCoreUaKw.miss_ua hk a Fr2 _ hSr han ?_ ?_
    ·
      intro fl' dm' hn0
      have hp : (if !false then probeU y.fe y.e .whnfCore A else pure none : RM (Option Handle)) σ =
          .ok (none, σ) := by
        rw [he]; exact hmissW hp0 hn0
      xcut (.go σ x φ mf A v ws)
      · exact ⟨f' + 1, σ2, x2, φ2, ty, body, hEnt, hMade, hφ2, hlam,
          R4.com_next W K hC hsp rfl rfl rfl rfl hdf hkept hsp16 hlimsp hsppk (Nat.le_refl _) (hrestGo hp) hrep
            (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl), hbx, h13, hφm, hA, hroom⟩
      · exact ConLecheX86.Hand.Prove.F7.WhnfCoreUaKw.uaMemB W l h16 h24 h32 ((hback m).mpr hm)
      all_goals first | exact Nat.two_pow_pos _ | decide
    ·
      intro fl' dm' _
      xcut (.kwCall σ x φ mf A v ws)
      · exact ⟨f' + 1, σ2, x2, φ2, hEnt, hMade, hφ2,
          R4.com_next W K hC hsp rfl rfl rfl rfl hdf hkept hsp16 hlimsp hsppk (Nat.le_refl _) rfl hrep
            (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl), hbx, hdi, h13, hφm, hA, hroom⟩
      · exact ConLecheX86.Hand.Prove.F7.WhnfCoreUaKw.uaMemB W l h16 h24 h32 ((hback m).mpr hm)
      all_goals first | exact Nat.two_pow_pos _ | decide
  ·
    intro va vc vd fl dm hva hpne
    obtain ⟨hpW, hlr⟩ := hhitW hpne
    have hp : (if !false then probeU y.fe y.e .whnfCore A else pure none : RM (Option Handle)) σ =
        .ok (some (ConLecheX86.F2.Prove.Kept.WcoreGet.plain a), σ) := by
      rw [he]; exact hpW
    xcut (.hit σ x φ A (ConLecheX86.F2.Prove.Kept.WcoreGet.plain a) ws)
    · exact ⟨f' + 1, σ2, x2, φ2, hEnt, hMade, hφ2,
        R4.com_next W K hC hsp rfl rfl rfl rfl hdf hkept hsp16 hlimsp hsppk (Nat.le_refl _) (hrestHit _ hp) hrep
          (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl), hva, hlr, h1ws, hroom⟩
    · exact ConLecheX86.Hand.Prove.F7.WhnfCoreUaKw.uaSatAny l h24 ((hback m).mpr hm)
    all_goals first | exact Nat.two_pow_pos _ | decide

set_option maxHeartbeats 16000000 in
/-- **The region of the cut `kwCall`** (`whnf_core_ua__kw_call`: an eager tower, or a plain miss inside an
overlay): the call of `kr_wcore_get` on `A` (`H.get`); a miss goes to the cut `go` (the model's probe answering
`none`, `A`'s arguments read, the λ head's peel from argument 1), a hit to the cut `hit`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaKw.r_kwCall {k : Nat}
    (hk : XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaKw.uaKwT k) {N : Needs} (H : Hyp W K L N) (nua n : Nat)
    (y : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState)
    (x : KImg (KView.withEnv W)) (φ mf A v : Nat) (ws : List (BitVec 32)) :
    (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts W K L nua n y R ra t).Region
      ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (KView.withEnv W) K nua n).Outcome 0 y R ra t)
      (.kwCall σ x φ mf A v ws) := by
  xenter hk
  obtain ⟨f, σ2, x2, φ2, hEnt, hMade, hφ2, hC, hbx, hdi, h13, hφm, hA, hroom⟩ := hpre
  unfold ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.MemB
  refine ConLecheX86.Hand.Prove.F7.WhnfCoreUaKw.uaWpEx (fun l => ?_)
  refine ConLecheX86.Hand.Prove.F7.WhnfCoreUaKw.uaWpPure (fun ⟨h16, h24, h32⟩ => ?_)
  have hA0 := hA
  obtain ⟨hlA, hlv, hlws, h1ws, hnA, hfA, hargs, ⟨a0, b0, happ⟩, ty, body, hlam⟩ := hA0
  have hC0 := hC
  obtain ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp, hsppk,
    hP120, hn, hyφ, hφy, -, hmod, hrep, hgeo, hext, hacc, hlive, hcP⟩ := hC0
  dsimp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.yv] at hS14 hB15 harea hlo hlimt htop hyφ hφy hlimsp
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have hwf := hrep.1.wf
  have hpkN := pk_toNat t [] hP120
  have hsl : cStackSlack = 1048576 := rfl
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; omega
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
  rw [← hfr, ← hbp] at hsr hsw
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [← hS]; exact hacc.1.1
  have hloop := ns_loop (L := L) (fe := y.fe) (e := y.e) (k := K y.fe (f' + 1) y.e) (d := y.a.d) (c := false)
    (m := mf) (P := []) happ hfA hlam (rfl : Red.isStuckHeadN (.lam ty body) = false)
  have hargsA : Red.appArgsArr A σ = .ok (hs ws, σ) := ConLecheX86.Prove.F7.WhnfCore.appArgsArr_run hargs
  have hsz : 0 < (hs ws).size := by rw [hs_size]; omega
  have hrestGo : (if !false then probeU y.fe y.e .whnfCore A else pure none : RM (Option Handle)) σ =
      .ok (none, σ) →
      whnfCoreLoopPF2 L y.fe y.e (K y.fe (f' + 1) y.e) y.a.d false (mf + 1) [] A σ =
        peelRest L y.fe y.e (K y.fe (f' + 1) y.e) y.a.d false mf [] A body (hs ws) 1 σ := fun hp =>
    hloop.trans ((ns_miss hp).trans ((R4.nsBody_args hargsA).trans
      ((R4.ncRest_call (core_lam H.hKC hlam)).trans (nlRest_lam hlam hsz))))
  have hrestHit : ∀ r : Handle,
      (if !false then probeU y.fe y.e .whnfCore A else pure none : RM (Option Handle)) σ = .ok (some r, σ) →
      whnfCoreLoopPF2 L y.fe y.e (K y.fe (f' + 1) y.e) y.a.d false (mf + 1) [] A σ =
        finH L y.fe y.e false [] r σ := fun r hp =>
    hloop.trans (ns_hit hp)
  simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2]
  rw [← hbp]
  simp only [hS, hB]
  try xrun hk
  wcallK2 H.get with (⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim, A⟩ : KArgs (KView.withEnv W) Handle)
    (frame := F1)
  case hmem =>
    simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2]
    simp only [hS, hB, hsp]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs => exact ⟨hdi, hlA⟩
  case hrep => exact hrep
  case hn => show φ ≤ fuelTop; omega
  case htop => show φ ≤ fuelTop; omega
  case hlo => exact hlo
  case hneed =>
    show y.lo.toNat + N.ng + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hsp]; have := H.hng; omega
  case hacc => exact hacc
  case hxacc => trivial
  case harea =>
    show StackArea y.lo (s.regs.rsp.toBitVec - 8#64)
    rw [hsp]
    refine stack_sub harea ?_ ?_ <;> rw [toNat_sub_of_le (by omega)] <;> omega
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; exact hsp16
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg' h14 h15 hkept,
      ConLecheX86.Prove.F7.WhnfCore.R5Aux.end_any hm' (by xent)⟩))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hm1' : probeU y.fe y.e .whnfCore A σ = .ok (v1, σ1) := hm1
    have hσ : σ1 = σ := probeU_state hm1'
    have hφ1' : φ1 ≤ φ := hφ1
    simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2]
    simp only [hS, hB]
    xrun hk stops ["whnf_core_ua__go", "whnf_core_ua__kw_hit"]
    ·
      rename_i hz
      cases v1 with
      | some r1 =>
        obtain ⟨hr1, hl1⟩ := hres1
        obtain ⟨hr0, -, hr132⟩ := live_small hrep1.1 hl1
        exact absurd (Whnf.low32_eq0 hr1 hr132 hz) hr0
      | none =>
      have hp : (if !false then probeU y.fe y.e .whnfCore A else pure none : RM (Option Handle)) σ =
          .ok (none, σ) := by
        rw [hσ] at hm1'; exact hm1'
      rw [hσ] at hrep1 hext1_pk
      xcut (.go σ x1 φ1 mf A v ws)
      · exact ⟨f' + 1, σ2, x2, φ2, ty, body, hEnt, hMade, by omega, hlam,
          R4.com_next W K hC hsp rfl rfl rfl rfl (by first | rfl | exact hdf) hkept hsp16 hlimsp hsppk hφ1'
            (hrestGo hp) hrep1 hgeo1 (Store.Ext.refl _) hext1_pk, hbx, h13, Nat.le_trans hφ1' hφm, hA, hroom⟩
      · refine ConLecheX86.Hand.Prove.F7.WhnfCoreUaKw.uaMemB W l h16 h24 h32 ?_
        simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell,
          StoreCells2]
        rw [← hbp]
        simp only [hS, hB]
        simp only [hsp] at hm
        xsep hm
      all_goals first | exact Nat.two_pow_pos _ | decide
    ·
      rename_i hz
      cases v1 with
      | none => exact absurd (Whnf.low32_ne0 hres1 hz) id
      | some r1 =>
      obtain ⟨hr1, hl1⟩ := hres1
      have hp : (if !false then probeU y.fe y.e .whnfCore A else pure none : RM (Option Handle)) σ =
          .ok (some r1, σ) := by
        rw [hσ] at hm1'; exact hm1'
      rw [hσ] at hrep1 hext1_pk hl1
      xcut (.hit σ x1 φ1 A r1 ws)
      · exact ⟨f' + 1, σ2, x2, φ2, hEnt, hMade, by omega,
          R4.com_next W K hC hsp rfl rfl rfl rfl (by first | rfl | exact hdf) hkept hsp16 hlimsp hsppk hφ1'
            (hrestHit r1 hp) hrep1 hgeo1 (Store.Ext.refl _) hext1_pk, hr1, hl1, h1ws, hroom⟩
      · refine ConLecheX86.Hand.Prove.F7.WhnfCoreUaKw.uaSatAny l h24 ?_
        simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell,
          StoreCells2]
        rw [← hbp]
        simp only [hS, hB]
        simp only [hsp] at hm
        xsep hm
      all_goals first | exact Nat.two_pow_pos _ | decide

end UaKw

end ConLecheX86.F2.Prove.F7.WhnfCore
