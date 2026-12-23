import ConLecheX86.F2.Prove.Head.RFrBuilt
import ConLecheX86.F2.Prove.Head.KnotC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {wm : WMem (KView.withEnv W)} {lr : EnvV → Handle → Handle → Array Handle → RM Handle}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

structure CtorCallees (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns)
    (lr : EnvV → Handle → Handle → Array Handle → RM Handle) (wm : WMem (KView.withEnv W)) (n : Nat) (y : KArgs (KView.withEnv W) RunA) : Prop where
  core : (whnfCoreC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf_core")
  put : ∃ np, np + 48 ≤ cStackSlack ∧ (cputC L W np).Meets 0 (Kraken.Labels.label! "kr_wcore_put")
  force : ∀ m, (forceC GdS LvS lr (KView.withEnv W) wm m).Meets 0 (Kraken.Labels.label! "wm_force")
  forceF : ∀ A i, (runP K C n y).C.force A i = wmForceHF2 (lr y.fe) A i
  lrOK : LrOK (LvS y.fe) (lr y.fe)

/-- The header's cells without the note's. -/
def HwN (b : BitVec 64) (w : HW) : SepProp :=
  (b ↦₆₄ w.d) ∗ ((b + 8#64) ↦₆₄ w.want) ∗ ((b + 16#64) ↦₆₄ w.sn) ∗ ((b + 24#64) ↦₆₄ w.i) ∗ ((b + 32#64) ↦₆₄ w.sb) ∗ ((b + 40#64) ↦₆₄ w.nx) ∗
    ((b + 48#64) ↦₆₄ w.c) ∗ ((b + 64#64) ↦₆₄ w.l) ∗ ((b + 72#64) ↦₆₄ w.w72) ∗ ((b + 80#64) ↦₆₄ w.w80) ∗
    ((b + 88#64) ↦₆₄ w.w88) ∗ ((b + 96#64) ↦₆₄ w.w96) ∗ ((b + 104#64) ↦₆₄ w.mode) ∗ ((b + 112#64) ↦₆₄ w.u) ∗ ((b + 120#64) ↦₆₄ w.rk)

omit [XHost] in
theorem slot_live {st : Store} (hwf : st.WF) {v : Handle} {X : ConLeche.Expr} (h : st.decodeE v = some X) : LiveE st v := by
  obtain ⟨w, hw⟩ := ConLecheX86.Link.Head.view_of_decode h
  rw [LiveE, hw]; rfl

set_option maxHeartbeats 6400000 in
/-- **`wm_run__fr_full`.** -/
theorem fr_full_runs {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {post : MachineState → Prop} (hkp : StepKeeps L (runP K C n y))
    (hf : StepFalls L (runP K C n y)) (H : CtorCallees L W K C lr wm n y) (hpost : EndsAt t R post)
    {l : Lab} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) {n₀ : Nat}
    (hm : wmMeas g.σ.store g.φ l g.s ≤ n₀ + 1) (g' : G W) (j : Nat) (q : MachineData)
    (hw : FWay L K C n y t b l g ((runP K C n y).C.force g'.s.A j >>= fun r => rFrBuiltF2 L (runP K C n y) { g'.s with A := r.2 } r.1) g' q)
    (hAw : g'.s.A.Wf) {lo : Nat} (hfr : FrR y.fe g'.σ.store g'.s.A lo g'.s.mode) (hmd : 1 < g'.s.mode) {lo' bt hi : Nat} {X : ConLeche.Expr}
    (hsl : SlotR GdS (LvS y.fe) g'.σ.store g'.s.A lo' bt hi j X) (hbt : placeLo g'.s.mode ≤ bt)
    (hnt : NoteOK wm lo' g'.w.nt g'.s.A g'.σ.store g'.x.kept) (hdi : q.regs.rdi.toBitVec = slotAt b j)
    (hhw : HwOK (runP K C n y) b .pk g'.s g'.w) :
    ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__fr_full") q
      (SepProp.Satisfies (Mem y R ra t b g')) := by
  refine exit_runs (fun m0 hm0 => ?_)
  obtain ⟨h14, h15, hB, hS, hA, hA2⟩ := hw.regs h
  have hacc := KAcc.of_geom h.acc hw.geom
  have hφt : g'.φ ≤ fuelTop := Nat.le_trans (Nat.le_trans hw.fuel h.fuel) h.run.top
  obtain ⟨hal, hlo, harea⟩ := h.stk hw.rsp (u := 0) (by decide)
  have hac := h.run.acc
  obtain rfl := hw.rbp
  obtain ⟨np, hnp, hput⟩ := H.put
  simp only [Mem, HwC] at hm0
  xgoto hk hm0
  xrun hk stops ["wm_run__fr_built"]
  refine wpS_callA (KView.withEnv W) (y := ⟨y.S, y.B, y.fe, g'.x, g'.σ, g'.φ, y.e, y.lo, y.lim, ⟨j, q.regs.rbp.toBitVec, g'.s.A, g'.w.nt, lo'⟩⟩)
    (F := HwN q.regs.rbp.toBitVec g'.w ∗ (WFrame ra t ∗ R)) (by xtgt) (H.force q.regs.rsp.toBitVec.toNat) ?_ h14 h15 rfl ?_ hw.rep hφt h.run.slack hlo
    ⟨bt, hi, X, hsl⟩ hAw ?_ hnt hacc hac harea hal hw.df ?_ ?_
  · simp only [ArAt, HwN, hw.rsp]; xent
  · exact hdi
  · show q.regs.rsp.toBitVec.toNat ≤ _; omega
  · intro s1 v A1 nt1 σ1 x1 φ1 hrun hres h3 h4 h5 h6 h7 hnt1
    replace hrun : wmForceHF2 (lr y.fe) g'.s.A j g'.σ = .ok ((v, A1), σ1) := hrun
    obtain ⟨hB1, hv, -, -⟩ := (all_specF2 (relOK_safe y.fe) H.lrOK).1 _ _ _ _ _ hrun _ _ hw.rep.1.wf hAw hsl
    have hlv : LiveE σ1.store v := slot_live h3.1.wf hv
    obtain ⟨-, -, -, -, hv32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts h3.1 hlv
    have hfr1 : FrR y.fe σ1.store A1 lo g'.s.mode := hfr.moves (b₀ := 0) (Moves.built hB1) (Nat.zero_le _) hbt
    have hrax : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = v := hres
    have hmo : g'.w.mode = BitVec.ofNat 64 g'.s.mode := hhw.mode
    simp only [ArAt, HwN]
    xrun hk stops ["wm_run__fr_built"]
    refine ExitS_mono (fun m hm' => ?_) (fr_built_runs hk hkp hf H.core hput hnp hpost h hm ⟨{ g'.s with A := A1 }, σ1, x1, φ1, { g'.w with nt := nt1 }⟩ v _
      (hw.after (v := (v, A1)) (by rw [H.forceF]; exact hrun) h3 h4 h5 h6 h7 { g'.s with A := A1 } { g'.w with nt := nt1 } ?_) hB1.awf hfr1 hmd hlv ?_ ?_ ?_)
    · refine Satisfies.mono ?_ hm'
      simp only [Mem, HwN, HwC, hw.rsp]
      xent
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = v
      rw [BitVec.toNat_setWidth, hrax]; omega
    · exact hmo
    · exact ⟨hhw.d, hhw.want, hhw.sn, hhw.i, hhw.mode, hhw.rk, hhw.sb, fun e => (hhw.nx e).trans (by show _ = BitVec.ofNat 64 A1.nx; rw [hB1.nx]), hhw.c, hhw.u, hhw.l⟩
  · intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (hpost a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hg hw.r14 hw.r15 Kept.intro) (any_absorb (any_absorb hm'))))

set_option maxHeartbeats 6400000 in
theorem ctor_ans_runs {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {post : MachineState → Prop} (hkp : StepKeeps L (runP K C n y))
    (hf : StepFalls L (runP K C n y)) (H : CtorCallees L W K C lr wm n y) (hpost : EndsAt t R post)
    {l : Lab} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) {n₀ : Nat}
    (hm : wmMeas g.σ.store g.φ l g.s ≤ n₀ + 1) (g' : G W) (j : Nat) (q : MachineData)
    (hw : FWay L K C n y t b l g ((runP K C n y).C.force g'.s.A j >>= fun r => pure (.ret true, { g'.s with A := r.2, t := r.1 })) g' q)
    (hAw : g'.s.A.Wf) {lo' bt hi : Nat} {X : ConLeche.Expr}
    (hsl : SlotR GdS (LvS y.fe) g'.σ.store g'.s.A lo' bt hi j X)
    (hnt : NoteOK wm lo' g'.w.nt g'.s.A g'.σ.store g'.x.kept) (hdi : q.regs.rdi.toBitVec = slotAt b j)
    (hhw : HwOK (runP K C n y) b .pk g'.s g'.w) :
    ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__ctor_ans") q
      (SepProp.Satisfies (Mem y R ra t b g')) := by
  refine exit_runs (fun m0 hm0 => ?_)
  obtain ⟨h14, h15, hB, hS, hA, hA2⟩ := hw.regs h
  have hacc := KAcc.of_geom h.acc hw.geom
  have hφt : g'.φ ≤ fuelTop := Nat.le_trans (Nat.le_trans hw.fuel h.fuel) h.run.top
  obtain ⟨hal, hlo, harea⟩ := h.stk hw.rsp (u := 0) (by decide)
  have hac := h.run.acc
  obtain rfl := hw.rbp
  simp only [Mem, HwC] at hm0
  xgoto hk hm0
  xrun hk stops ["wm_run__ret"]
  refine wpS_callA (KView.withEnv W) (y := ⟨y.S, y.B, y.fe, g'.x, g'.σ, g'.φ, y.e, y.lo, y.lim, ⟨j, q.regs.rbp.toBitVec, g'.s.A, g'.w.nt, lo'⟩⟩)
    (F := HwN q.regs.rbp.toBitVec g'.w ∗ (WFrame ra t ∗ R)) (by xtgt) (H.force q.regs.rsp.toBitVec.toNat) ?_ h14 h15 rfl ?_ hw.rep hφt h.run.slack hlo
    ⟨bt, hi, X, hsl⟩ hAw ?_ hnt hacc hac harea hal hw.df ?_ ?_
  · simp only [ArAt, HwN, hw.rsp]; xent
  · exact hdi
  · show q.regs.rsp.toBitVec.toNat ≤ _; omega
  · intro s1 v A1 nt1 σ1 x1 φ1 hrun hres h3 h4 h5 h6 h7 hnt1
    replace hrun : wmForceHF2 (lr y.fe) g'.s.A j g'.σ = .ok ((v, A1), σ1) := hrun
    obtain ⟨hB1, hv, -, -⟩ := (all_specF2 (relOK_safe y.fe) H.lrOK).1 _ _ _ _ _ hrun _ _ hw.rep.1.wf hAw hsl
    have hlv : LiveE σ1.store v := slot_live h3.1.wf hv
    obtain ⟨-, -, -, -, hv32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts h3.1 hlv
    have hrax : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = v := hres
    have hw1 := hw.after (v := (v, A1)) (by rw [H.forceF]; exact hrun) h3 h4 h5 h6 h7 { g'.s with A := A1 } { g'.w with nt := nt1 } (q' := q)
      ⟨rfl, rfl, hw.df, rfl, rfl⟩
    simp only [ArAt, HwN]
    xrun hk stops ["wm_run__ret"]
    refine exit_lab hkp hf h hm (.ret true) rfl (fun m hm' => ?_)
    refine ⟨_, hw1.did (s' := { g'.s with A := A1, t := v }) (w' := { g'.w with nt := nt1 }) rfl hlv rfl rfl rfl rfl rfl ⟨?_, rfl⟩ ?_ trivial, ?_⟩
    · apply BitVec.eq_of_toNat_eq
      show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = _
      rw [BitVec.toNat_setWidth, hrax, ofNat64_toNat hv32]; omega
    · exact {
        d := hhw.d
        want := hhw.want
        sn := hhw.sn
        i := hhw.i
        mode := hhw.mode
        rk := hhw.rk
        sb := fun _ => hhw.sb (by simp)
        nx := fun _ => (hhw.nx (by simp)).trans (by show _ = BitVec.ofNat 64 A1.nx; rw [hB1.nx])
        c := fun _ => (hhw.c (by simp)).elim .inl (fun e => absurd e.1 (by simp [Lab.looseC]))
        u := fun _ => (hhw.u (by simp)).elim .inl (fun e => absurd e.1 (by simp))
        l := fun e => by cases e }
    · refine Satisfies.mono ?_ hm'
      simp only [Mem, HwC, hw.rsp]
      xent
  · intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (hpost a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hg hw.r14 hw.r15 Kept.intro) (any_absorb (any_absorb hm'))))

end

end ConLecheX86.F2.Prove.Head
