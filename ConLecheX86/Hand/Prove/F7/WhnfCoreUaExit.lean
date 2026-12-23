import ConLecheX86.F2.Prove.F7.WhnfCore
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode
import ConLecheX86.Prove.F7.InstSpine

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

open ConLecheX86.Hand.Model.ProjLazy

namespace ConLecheX86.F2.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore
open_if_ns ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7.WhnfCore.R1Aux

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : ConLecheX86.F2.Prove.F7.WhnfCore.WcL)

/-- **`whnf_core`'s cut fixpoint at every cut**, for every entry state `t` and arguments `y`: the 15 regions of
`whnf_core_meets_code`, at `t`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.cut_runs {k : Nat} (hk : XInfixAt code k) {N : ConLecheX86.Prove.F7.WhnfCore.Needs}
    (H : Hyp W K L N) (n : Nat) (hbelow : KnotBelow (KView.withEnv W) K n)
    (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (hd : y.a.d < 2 ^ 64)
    (i : Cut (KView.withEnv W)) (s : MachineData) (hp : (cuts W K L n y R ra t).P i s) :
    Runs ((cuts W K L n y R ra t).addr i) s ((whnfCoreC (KView.withEnv W) K n).Outcome 0 y R ra t) :=
  (cuts W K L n y R ra t).runs
    (fun
      | .entry => r_entry W K L hk H n hbelow y R ra t hd
      | .loop σ x φ m P cur => r_loop W K L hk H n hbelow y R ra t σ x φ m P cur hd
      | .app σ x φ m P cur => r_app W K L hk H n hbelow y R ra t σ x φ m P cur hd
      | .ns σ x φ m P cur k h => r_ns W K L hk H n hbelow y R ra t σ x φ m P cur k h hd
      | .peel σ x φ m P cur ws tb i => r_peel W K L hk H n hbelow y R ra t σ x φ m P cur ws tb i hd
      | .peel_l σ x φ m P cur ws tb i => r_peel_l W K L hk H n hbelow y R ra t σ x φ m P cur ws tb i hd
      | .pend σ x φ m P cur ws tb i => r_pend W K L hk H n hbelow y R ra t σ x φ m P cur ws tb i hd
      | .nl σ x φ m P cur ws v => r_nl W K L hk H n hbelow y R ra t σ x φ m P cur ws v hd
      | .contk σ x φ m P cur r => r_contk W K L hk H n hbelow y R ra t σ x φ m P cur r hd
      | .donek σ x φ P cur r => r_donek W K L hk H n hbelow y R ra t σ x φ P cur r hd
      | .donep σ x φ P cur r => r_donep W K L hk H n hbelow y R ra t σ x φ P cur r hd
      | .proj σ x φ m P cur => r_proj W K L hk H n hbelow y R ra t σ x φ m P cur hd
      | .lett σ x φ m P cur => r_lett W K L hk H n hbelow y R ra t σ x φ m P cur hd
      | .finish σ x φ P r => r_finish W K L hk H n hbelow y R ra t σ x φ P r hd
      | .store σ x φ P r => r_store W K L hk H n hbelow y R ra t σ x φ P r hd)
    i s hp

/-! ## The regions of `whnf_core_ua`'s exit cuts (the cut table `WhnfCoreUaCuts.cuts`) -/

omit [XHost] in
/-- `uaH` on a made term `A`: the knot's `whnfCore false d A` from the state `unfold_def` left. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.uaH_some {k : KnotH} {fe : EnvV} {d i A v : Nat} {σ σ2 σ' : RState}
    (h1 : M3c.unfoldFusedHF2 fe i σ = .ok (some A, σ2)) (h2 : k.whnfCore false d A σ2 = .ok (v, σ')) :
    ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaH k fe d i σ = .ok (some v, σ') := by
  simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaH, bind, StateT.bind, h1, Except.bind, Functor.map, StateT.map, h2]
  rfl

omit [XHost] in
/-- `uaH` where `unfold_def` answers `none`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.uaH_none {k : KnotH} {fe : EnvV} {d i : Nat} {σ σ' : RState}
    (h1 : M3c.unfoldFusedHF2 fe i σ = .ok (none, σ')) : ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaH k fe d i σ = .ok (none, σ') := by
  simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaH, bind, StateT.bind, h1, Except.bind]
  rfl

/-- **`whnf_core`'s Outcome on the made term is `whnf_core_ua`'s**: `whnf_core` entered at `t2` (the stack
pointer and the saved registers of `t`) with the ghost `yv y σ2 x2 (φ2 - 1) A` on the term `unfold_def` made
(`Made`); its answer is `uaH`'s (`uaH_some`), its fuel `φ' ≤ φ2 - 1` gives the conjunct `φ' + 1 ≤ y.φ`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.ua_out (nua n : Nat) {y : KArgs (KView.withEnv W) HD} {σ2 : RState}
    {x2 : KImg (KView.withEnv W)} {φ2 A : Nat} {R : SepProp} {ra : Int64} {t t2 : MachineData}
    {st : MachineState} (hmade : ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Made y σ2 x2 φ2 A) (hφ : 1 ≤ φ2)
    (hsp : t2.regs.rsp.toBitVec = t.regs.rsp.toBitVec) (hsv : Kraken.X64.SysV.SavedRegs t t2)
    (h : (whnfCoreC (KView.withEnv W) K n).Outcome 0 (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.yv y σ2 x2 (φ2 - 1) A) R ra t2 st) :
    (ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (KView.withEnv W) K nua n).Outcome 0 y R ra t st := by
  obtain ⟨hud, hrep2, hgeo2, hext2, hpk2, hφ2⟩ := hmade
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsv
  have hent : ∀ mm : DataMem,
      Satisfies ((whnfCoreC (KView.withEnv W) K n).post (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.yv y σ2 x2 (φ2 - 1) A) t2.noMem st.data.noMem ∗ R) mm →
      Satisfies ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (KView.withEnv W) K nua n).post y t.noMem st.data.noMem ∗ R) mm := by
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [whnfCoreC, rmC, sepExists_sepConj_left] at hh1
    obtain ⟨v, σ', x', φ', hh1⟩ := hh1
    simp only [sepConj_assoc] at hh1
    rw [pure_sepConj] at hh1
    obtain ⟨⟨hrun, hres', hrep, hgeo, hext, hle, hext_pk⟩, hh1⟩ := hh1
    refine ⟨hh, ?_, hh2⟩
    simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.yv, MachineData.noMem] at hh1 hrun hres' hgeo hext hle hext_pk
    rw [hsp] at hh1
    simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC, MachineData.noMem]
    refine (SepProp.entails_trans ?_ (sepConj_mono_left (Entails.sepExists_right (some v)
      (Entails.sepExists_right σ' (Entails.sepExists_right x' (Entails.sepExists_right φ'
        (SepProp.pure_intro ⟨ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.uaH_some hud hrun, hres', hrep, KGeom.trans hgeo2 hgeo, hext2.trans hext,
          by omega, Or.inr (by omega), KPadsKept.trans hext2 hext hpk2 hext_pk⟩))))))) hh hh1
    simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaSig]
    xent
  rcases h with ⟨hpc, ⟨hrsp, hdf, ⟨hbx', hbp', h12', h13', h14', h15'⟩, hm⟩, hk', hres⟩ | ⟨hend, hm⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf, ⟨hbx'.trans hbx, hbp'.trans hbp, h12'.trans h12, h13'.trans h13,
      h14'.trans h14, h15'.trans h15⟩, ?_⟩, Kept.intro, trivial⟩
    · rw [hrsp, hsp]
    · rw [hsp] at hm
      exact Std.ExtHashMap.sep_mono (fun _ hh => hh)
        (fun _ hh => Std.ExtHashMap.sep_mono (fun _ hh' => hh') hent hh) hm
  · exact Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hend h14 h15 Kept.intro, hm⟩

set_option maxHeartbeats 4000000 in
/-- **The region of `.k0`**: `movl %eax, %edi; jmp whnf_core_ua__tail`, the cut `.tail σ x φ v`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.r_k0 {kg : Nat} (hkg : XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.uaExits kg) (nua n : Nat)
    (y : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (x : KImg (KView.withEnv W)) (φ v : Nat) :
    (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts W K nua n y R ra t).Region ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (KView.withEnv W) K nua n).Outcome 0 y R ra t)
      (.k0 σ x φ v) := by
  xenter hkg
  obtain ⟨hEnt, hFr, hMade, hacc, hax, hlv⟩ := hpre
  have hv32 : v < 2 ^ 32 := hlv.lt32 hMade.2.1.1.wf
  simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem0]
  refine wpS_sepExists (fun l => ?_)
  xrun hkg
  xcut (.tail σ x φ v)
  · exact ⟨hEnt, hFr, hMade, hacc, zx32 hax hv32, hlv⟩
  · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem0]
    exact sat_sepExists.2 ⟨l, hm⟩

theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.wpS_pureL {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {φ : Prop} {P : SepProp} (h : φ → wpS p Q E s (SepProp.Satisfies P)) :
    wpS p Q E s (SepProp.Satisfies (⌜φ⌝ ∗ P)) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := hm
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- **A return of `whnf_core_ua`** (after `rmC.out_ret`): `uaC`'s Outcome from the answer's facts, the
conjunct included. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.ua_ret (nua n : Nat) {a : KArgs (KView.withEnv W) HD} {F : SepProp} {ra : Int64}
    {t st : MachineData} (v : Option Handle) (σ' : RState) (x' : KImg (KView.withEnv W)) (φ' : Nat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaH (K a.fe n a.e) a.fe a.a.d a.a.i a.σ = .ok (v, σ') ∧ ConLecheX86.Prove.F7.resOH v σ' st.noMem ∧
      KRep (KView.withEnv W) a.fe x' σ' ∧ KGeom (KView.withEnv W) a.x x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧
      (v = none ∨ φ' + 1 ≤ a.φ) ∧ KPadsKept a.σ.store σ'.store a.x.img x'.img)
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      ((KCells (KView.withEnv W) a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗ (ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaSig nua).xcells a.a ∗
        memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ F)) :
    (ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (KView.withEnv W) K nua n).Outcome 0 a F ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x'
    (Entails.sepExists_right φ' (SepProp.pure_intro hres))))

set_option maxHeartbeats 4000000 in
/-- **The region of `.none`**: `xorl %eax, %eax`, the frame popped, `retq`: `uaC`'s return of `none`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.r_none {kg : Nat} (hkg : XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.uaExits kg) (nua n : Nat)
    (y : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (x : KImg (KView.withEnv W)) (φ : Nat) :
    (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts W K nua n y R ra t).Region ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (KView.withEnv W) K nua n).Outcome 0 y R ra t)
      (.none σ x φ) := by
  xenter hkg
  obtain ⟨⟨hal, ⟨-, -, -, -, -, -, hslk, -⟩, ⟨-, -, harea⟩, hlimt⟩, ⟨hsp, hbp, h14, h15, hdf, hkept⟩, hud,
    ⟨hrep, hgeo, hext, hpk, hφ⟩, hacc⟩ := hpre
  have hlo : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslk; omega
  have ht120 : 120 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hfb := R1Aux.fb_toNat ht120
  have hlofb : y.lo.toNat ≤ (fb t).toNat := by omega
  simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem0]
  refine wpS_sepExists (fun l => ?_)
  simp only [Fr, saved_rel, pk_nil, PendAt] at *
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hlo
  change RdOK (fb t) (120 + 8) at hsr
  change WrOK (fb t) (120 + 8) at hsw
  rw [← hsp] at hsr hsw
  rw [← hsp]
  xrun hkg
  xend
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 := by rw [hsp]; exact rsp_of_fb t
  have hs120 : s.regs.rsp.toBitVec.toNat + 120 < 2 ^ 64 := by
    have := harea.2.1; rw [ht] at this hlo
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this hlo; omega
  refine ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.ua_ret W K nua n none σ x φ ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ Kept.intro
    ⟨ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.uaH_none hud, ?_, hrep, hgeo, hext, hφ, Or.inl rfl, hpk⟩ ?_
  · show s.regs.rsp.toBitVec + 128#64 = t.regs.rsp.toBitVec + 8#64
    rw [ht]; bv_omega
  · simp [ConLecheX86.Prove.F7.resOH]
  · rw [ht, area_frame (by rw [hsp]; omega) hs120]
    refine SepProp.Satisfies.mono ?_ hm
    simp only [LocCells, ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaSig]
    xent

set_option maxHeartbeats 4000000 in
/-- **The region of `.none0`**: `xorl %eax, %eax; retq` with no frame made: `uaC`'s return of `none`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.r_none0 {kg : Nat} (hkg : XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.uaExits kg) (nua n : Nat)
    (y : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts W K nua n y R ra t).Region ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (KView.withEnv W) K nua n).Outcome 0 y R ra t)
      .none0 := by
  xenter hkg
  obtain ⟨⟨hal, ⟨-, -, -, hrep, -, -, hslk, -⟩, ⟨-, -, harea⟩, hlimt⟩, ⟨hsp, -, -, hsaved, hdf, hkept⟩, hud⟩ := hpre
  obtain ⟨hsr, hsw⟩ : StackAt 0 t.regs.rsp.toBitVec := harea.guard (by have := harea.1; omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 0 = t.regs.rsp.toBitVec by simp] at hsr hsw
  simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem00]
  rw [← hsp] at hsr hsw ⊢
  xrun hkg
  xend
  refine ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.ua_ret W K nua n none y.σ y.x y.φ ?_ hdf hsaved Kept.intro
    ⟨ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.uaH_none hud, ?_, hrep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _,
      Or.inl rfl, fun _ _ _ => rfl⟩ ?_
  · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
    rw [hsp]
  · simp [ConLecheX86.Prove.F7.resOH]
  · rw [← hsp]
    refine SepProp.Satisfies.mono ?_ hm
    simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaSig]
    xent

set_option maxHeartbeats 16000000 in
/-- **The region of `.tail`**: `d` back from the frame, the frame popped, `S_FUEL` less one (a give-up when empty),
`rsi = 0`, the tail jump to `whnf_core` on `a` (its contract `whnf_core_meets_code` at rank `n`, ghost
`yv y σ x (φ - 1) a`); its outcome is `uaC`'s (`ua_out`). -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.r_tail {kg k0 : Nat} (hkg : XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.uaExits kg) (hk : XInfixAt code k0)
    {N : ConLecheX86.Prove.F7.WhnfCore.Needs} (H : Hyp W K L N) (nua n : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K n)
    (y : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (x : KImg (KView.withEnv W)) (φ a : Nat) :
    (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts W K nua n y R ra t).Region ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (KView.withEnv W) K nua n).Outcome 0 y R ra t)
      (.tail σ x φ a) := by
  xenter hkg
  obtain ⟨hEnt, ⟨hsp, hbp, h14, h15, hdf, hkept⟩, hMade, hacc, hdi, hla⟩ := hpre
  have hE := hEnt
  obtain ⟨hal, ⟨hS, hB, ⟨-, hdx0, -⟩, -, hφn, hφt, hslk, -⟩, ⟨-, -, harea⟩, hlimt⟩ := hE
  have hM := hMade
  obtain ⟨-, hrep1, hgeo1, hext1, hpk1, hφ1y⟩ := hM
  have hlo : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslk; omega
  have ht120 : 120 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hfb := R1Aux.fb_toNat ht120
  have hφ64 : φ < 2 ^ 64 := by unfold fuelTop at hφt; omega
  have hd64 : y.a.d < 2 ^ 64 := by rw [← hdx0]; exact BitVec.isLt _
  rw [pk_nil] at hsp
  have hS' : y.S = s.regs.r14.toBitVec := by rw [h14, hS]
  have hB' : y.B = s.regs.r15.toBitVec := by rw [h15, hB]
  have hSw : WrOK s.regs.r14.toBitVec 4096 := hS' ▸ hacc.1.1
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hlo
  change RdOK (fb t) (120 + 8) at hsr
  change WrOK (fb t) (120 + 8) at hsw
  have hsrb := hsr
  have hswb := hsw
  rw [← hsp] at hsr hsw
  rw [← hbp] at hsrb hswb
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 := by rw [hsp]; exact R1Aux.rsp_of_fb t
  have hs120 : s.regs.rsp.toBitVec.toNat + 120 < 2 ^ 64 := by
    have := harea.2.1; rw [ht] at this hlo
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this hlo; omega
  have hlos : y.lo.toNat ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp]; omega
  simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem0]
  refine wpS_sepExists (fun l => ?_)
  simp only [Fr, saved_rel, pk_nil, PendAt, LocCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell,
    TowerCell]
  rw [← hbp]
  simp only [hS', hB']
  xstep
  rw [hbp.trans hsp.symm]
  xrun hkg
  ·
    xend
    exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, by first | rfl | exact hdf, Kept.intro⟩,
      end_any hm (by xent)⟩
  ·
    rename_i hf _
    have hφ1 : 1 ≤ φ := Whnf.fuel_pos hf hφ64
    rw [Whnf.fuel_sub1 hφ1 hφ64]
    refine ConLecheX86.Prove.F7.IotaB.ISpine.exitS_tail (whnf_core_meets_code W K L hk H n hbelow)
      (x := ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.yv y σ x (φ - 1) a) (R := R) (ra := ra) (by decide) ?_ ?_ (by first | rfl | exact hdf) ?_ ?_ ?_ ?_
    · simp only [whnfCoreC, rmC, ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.yv, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
        MachineData.noMem, hS', hB']
      rw [memRegion_zero, area_frame hlos hs120]
      xent
    · show (s.regs.rsp.toBitVec + 120#64).toNat % 16 = 8
      rw [← ht]; exact hal
    · refine ⟨?_, ?_, ⟨?_, ?_, ?_, hla⟩, hrep1, by show φ - 1 ≤ n; omega,
        by show φ - 1 ≤ ConLecheX86.Prove.F7.fuelTop; omega, hslk, ?_⟩
      · show s.regs.r14.toBitVec = y.S
        exact hS'.symm
      · show s.regs.r15.toBitVec = y.B
        exact hB'.symm
      · show s.regs.rdi.toBitVec.toNat = a
        exact hdi
      · rfl
      · show (BitVec.ofNat 64 y.a.d).toNat = y.a.d
        rw [BitVec.toNat_ofNat]; omega
      · show y.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec + 120#64).toNat
        rw [← ht]; omega
    · refine ⟨hacc, trivial, ?_⟩
      show StackArea y.lo (s.regs.rsp.toBitVec + 120#64)
      rw [← ht]; exact harea
    · show StackAt 0 (s.regs.rsp.toBitVec + 120#64)
      rw [← ht]; exact harea.guard (by omega)
    · intro m st _ ho
      refine Or.inl (ConLecheX86.Hand.Prove.F7.WhnfCoreUaExit.ua_out W K nua n hMade hφ1 ?_ ?_ ho)
      · show s.regs.rsp.toBitVec + 120#64 = t.regs.rsp.toBitVec
        rw [ht]
      · exact ⟨rfl, rfl, rfl, rfl, h14, h15⟩

end ConLecheX86.F2.Prove.F7.WhnfCore
