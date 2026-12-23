import ConLecheX86.F2.Prove.Head.FrBase

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

variable [XHost] (L : Lim2) {W : KView} (hs : W.Stk) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns) (wm : WMem (KView.withEnv W))

variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

/-- **What the open projection owes** (`wm_run__proj_open`, R11): from the state of the dispatch, an open projection at the head, outside `whnf_core`'s mode. -/
def OpenRuns (n : Nat) (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64)
    (M : Except Stop ((Handle × Bool) × RState)) (post : MachineState → Prop) : Prop :=
  ∀ (S : Handle) (i : Nat) (x : Handle) (g : G W) (n₀ : Nat) (q : MachineData), Facts L hs K C wm n y t b M .disp g q →
    g.σ.store.viewE? g.s.t = some (.proj S i x) → g.σ.store.lbr g.s.t ≠ 0 → g.s.mode ≠ 1 → wmMeas g.σ.store g.φ .disp g.s ≤ n₀ + 1 →
    ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__proj_open") q
      (SepProp.Satisfies (Mem y R ra t b g))

set_option maxHeartbeats 1600000 in
/-- **R10, the arm of a projection.** -/
theorem arm_proj {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {post : MachineState → Prop}
    (hkp : StepKeeps L (runP K C n y)) (hf : StepFalls L (runP K C n y)) (hopen : OpenRuns L hs K C wm n y R ra t b M post) (S : Handle) (i : Nat) (x : Handle)
    (g : G W) : (cuts L hs K C wm n y R ra t b M).Region post (.arm false (.proj S i x) g) := by
  xenter hk
  obtain ⟨h, hv, -⟩ := hpre
  obtain ⟨h14, h15, hB, hS, hA, hA2⟩ := h.rgs
  obtain ⟨hbx, h13, h12, -⟩ := h.head
  have hl : LiveE g.σ.store g.s.t := by rw [LiveE, hv]; rfl
  obtain ⟨-, h3, -, -, h32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts h.rep.1 hl
  have hbn : s.regs.rbx.toBitVec.toNat = g.s.t := by rw [hbx, BitVec.toNat_ofNat]; omega
  obtain rfl := h.rbp
  simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC] at hmem ⊢
  rw [← h15] at hmem ⊢
  xrun hk stops ["wm_run__hand", "wm_run__pk", "wm_run__proj_open"]
  case ht =>
    rename_i hm1
    have hmode : g.s.mode = 1 := h.mode_eq hm1 (by decide)
    refine exit_lab hkp hf h (by simp only [armL]; omega) .hand rfl (fun m hm => ⟨g, ?_, ?_⟩)
    · refine (h.fway ⟨by simp [armL], by simp [armL]⟩).did (s' := g.s) (w' := g.w) ?_ hl rfl rfl h.df rfl rfl ⟨hbx, h13, h12, trivial⟩
        (h.hw.to (by simp [armL]) (by simp [armL, Lab.looseC]) (by simp [armL]) (by simp) ⟨rfl, rfl, rfl, rfl, rfl⟩) (NoteOK.mono (show NoteOK wm g.s.sb _ _ _ _ from h.note) (Nat.zero_le _))
      show wmStepF2 L _ .disp _ _ = _
      rw [step_proj hv, ite_eq_left hmode]; rfl
    · simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC]
      rw [← h15]; exact hm
  case ht =>
    rename_i hm1 hz
    have hmode : g.s.mode ≠ 1 := fun e => by
      have := h.hw.mode; rw [e] at this; rw [this] at hm1; exact absurd hm1 (by decide)
    have e : wmMeas g.σ.store g.φ (armL false) g.s = wmMeas g.σ.store g.φ .disp g.s := rfl
    refine ExitS_congr rfl rfl ?_ (hopen S i x g _ _ (h.same rfl rfl) hv (lbr_ne_zero16 h.rep.1 hv (by rw [← hbn]; exact hz)) hmode (by rw [e]; omega))
    simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC]; rw [← h15]
  case h.hf.h.hf =>
    rename_i hm1 hz
    have hmode : g.s.mode ≠ 1 := fun e => by
      have := h.hw.mode; rw [e] at this; rw [this] at hm1; exact absurd hm1 (by decide)
    have hz' : g.σ.store.lbr g.s.t = 0 := lbr_zero16 h.rep.1 hv (by rw [← hbn]; exact hz)
    refine exit_lab hkp hf h (by simp only [armL]; omega) .pk rfl (fun m hm => ⟨g, ?_, ?_⟩)
    · refine (h.fway ⟨by simp [armL], by simp [armL]⟩).did (s' := g.s) (w' := g.w) ?_ hl rfl rfl h.df rfl rfl ⟨hbx, h13, h12, trivial⟩
        (h.hw.to (by simp [armL]) (by simp [armL, Lab.looseC]) (by simp [armL]) (by simp) ⟨rfl, rfl, rfl, rfl, rfl⟩) (show NoteOK wm g.s.sb _ _ _ _ from h.note)
      show wmStepF2 L _ .disp _ _ = _
      rw [step_proj hv, ite_eq_right hmode, ite_eq_left hz']; rfl
    · simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC]
      rw [← h15]; exact hm

end ConLecheX86.F2.Prove.Head
