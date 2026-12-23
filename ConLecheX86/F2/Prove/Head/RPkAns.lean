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

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns} {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

/-- The head's registers at an inner place. -/
def HdR (b : BitVec 64) (s : MS) (q : MachineData) : Prop :=
  q.regs.rbx.toBitVec = BitVec.ofNat 64 s.t ∧ q.regs.r13.toBitVec = slotAt b s.a ∧ q.regs.r12.toBitVec = slotAt b s.e

/-- **The registers on the way**: the arena's base and its access, the state area's, the area's. -/
theorem FWay.regs {l : Lab} {g g' : G W} {q₀ q : MachineData} {run : RM Next} (h : Facts L hs K C wm n y t b M l g q₀) (hw : FWay L K C n y t b l g run g' q) :
    q.regs.r14.toBitVec = y.S ∧ q.regs.r15.toBitVec = y.B ∧ WrOK q.regs.r15.toBitVec (4 * g'.x.img.us.length) ∧ WrOK q.regs.r14.toBitVec 4096 ∧
      WrOK q.regs.rbp.toBitVec 24880 ∧ q.regs.rbp.toBitVec.toNat + 24880 < 2 ^ 64 := by
  have h14 : q.regs.r14.toBitVec = y.S := by rw [hw.r14]; exact h.run.h14
  have h15 : q.regs.r15.toBitVec = y.B := by rw [hw.r15]; exact h.run.h15
  have hacc := KAcc.of_geom h.acc hw.geom
  refine ⟨h14, h15, h15 ▸ hacc.1.2.1, h14 ▸ hacc.1.1, ?_, ?_⟩
  · rw [hw.rbp]; exact h.run.acc.1
  · rw [hw.rbp]; exact h.run.acc.2

omit [XHost] in
/-- One step paid, or the counter used up. -/
theorem cnt_sub {k : Nat} {w : BitVec 64} (h : w = BitVec.ofNat 64 k) (hk : k ≤ 4096) :
    (BitVec.ult w 1#64 = true ↔ k = 0) ∧ (k = 0 → w - 1#64 = -1#64) ∧ (k ≠ 0 → w - 1#64 = BitVec.ofNat 64 (k - 1)) := by
  subst h
  refine ⟨?_, ?_, ?_⟩
  · simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
  · rintro rfl; rfl
  · intro h0
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

set_option maxHeartbeats 3200000 in
/-- **`wm_run__enter`**: a closed term is the next head; any other is handed over with its arguments. -/
theorem enter_runs {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {post : MachineState → Prop} (hkp : StepKeeps L (runP K C n y))
    (hf : StepFalls L (runP K C n y)) {l : Lab} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) {n₀ : Nat}
    (hm : wmMeas g.σ.store g.φ l g.s ≤ n₀ + 1) (g' : G W) (q : MachineData) (hw : FWay L K C n y t b l g (rEnter g'.s) g' q)
    (hv : LiveE g'.σ.store g'.s.t) (hhd : HdR b g'.s q)
    (hhw : HwOK (runP K C n y) b .pk g'.s g'.w) (hnt : g'.w.nt = 0#64) :
    ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__enter") q
      (SepProp.Satisfies (Mem y R ra t b g')) := by
  refine exit_runs (fun m0 hm0 => ?_)
  obtain ⟨h14, h15, hB, hS, hA, hA2⟩ := hw.regs h
  obtain ⟨hbx, h13, h12⟩ := hhd
  obtain ⟨-, h3, -, -, h32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hw.rep.1 hv
  obtain ⟨vv, hvv⟩ := Option.isSome_iff_exists.mp hv
  have hbn : q.regs.rbx.toBitVec.toNat = g'.s.t := by rw [hbx, BitVec.toNat_ofNat]; omega
  obtain rfl := hw.rbp
  simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC] at hm0
  rw [← h15] at hm0
  xgoto hk hm0
  xrun hk stops ["wm_run__disp", "wm_run__hand_t"]
  case ht =>
    rename_i hz
    have hz' : g'.σ.store.lbr g'.s.t = 0 := lbr_zero16 hw.rep.1 hvv (by rw [← hbn]; exact hz)
    refine exit_lab hkp hf h hm .disp rfl (fun m hm' => ⟨g', ?_, ?_⟩)
    · refine hw.did (s' := g'.s) (w' := g'.w) ?_ hv rfl rfl hw.df rfl rfl ⟨hbx, h13, h12, trivial⟩
        (hhw.to (by simp) (by simp [Lab.looseC]) (by simp) (by simp) ⟨rfl, rfl, rfl, rfl, rfl⟩) (noteAt_zero hnt)
      show (lbrM _ >>= _) _ = _
      rw [runBind (lbrM_ok _ _), ite_eq_left hz']; rfl
    · simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC]
      rw [← h15]; exact hm'
  case h.hf =>
    rename_i hz
    have hz' : g'.σ.store.lbr g'.s.t ≠ 0 := lbr_ne_zero16 hw.rep.1 hvv (by rw [← hbn]; exact hz)
    refine exit_lab hkp hf h hm .handT rfl (fun m hm' => ⟨g', ?_, ?_⟩)
    · refine hw.did (s' := g'.s) (w' := g'.w) ?_ hv rfl rfl hw.df rfl rfl ⟨hbx, h13, h12⟩
        (hhw.to (by simp) (by simp [Lab.looseC]) (by simp) (by simp) ⟨rfl, rfl, rfl, rfl, rfl⟩) (noteAt_zero hnt)
      show (lbrM _ >>= _) _ = _
      rw [runBind (lbrM_ok _ _), ite_eq_right hz']; rfl
    · simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC]
      rw [← h15]; exact hm'

set_option maxHeartbeats 3200000 in
/-- **`wm_run__pk_ans`**: the answer `v` in `rax`: the projection itself is the end; any other term costs a step and becomes the head. -/
theorem pk_ans_runs {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {post : MachineState → Prop} (hkp : StepKeeps L (runP K C n y))
    (hf : StepFalls L (runP K C n y)) {l : Lab} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) {n₀ : Nat}
    (hm : wmMeas g.σ.store g.φ l g.s ≤ n₀ + 1) (g' : G W) (v : Handle) (q : MachineData) (hw : FWay L K C n y t b l g (rPkAns g'.s v) g' q)
    (hv : LiveE g'.σ.store v) (hvt : LiveE g'.σ.store g'.s.t) (hhd : HdR b g'.s q) (hax : (BitVec.setWidth 32 q.regs.rax.toBitVec).toNat = v)
    (hc : g'.s.c ≤ 4096) (hhw : HwOK (runP K C n y) b .pk g'.s g'.w) (hnt : g'.w.nt = 0#64) :
    ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__pk_ans") q
      (SepProp.Satisfies (Mem y R ra t b g')) := by
  refine exit_runs (fun m0 hm0 => ?_)
  obtain ⟨h14, h15, hB, hS, hA, hA2⟩ := hw.regs h
  obtain ⟨hbx, h13, h12⟩ := hhd
  obtain ⟨-, -, -, -, hv32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hw.rep.1 hv
  obtain ⟨-, -, -, -, ht32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hw.rep.1 hvt
  have hwc : g'.w.c = BitVec.ofNat 64 g'.s.c := (hhw.c (by simp)).elim id (fun e => absurd e.1 (by simp [Lab.looseC]))
  obtain ⟨hc1, hc2, hc3⟩ := cnt_sub hwc hc
  have hbx32 : BitVec.setWidth 32 q.regs.rbx.toBitVec = BitVec.ofNat 32 g'.s.t := by
    rw [hbx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hax32 : BitVec.setWidth 32 q.regs.rax.toBitVec = BitVec.ofNat 32 v := by
    apply BitVec.eq_of_toNat_eq; rw [hax, BitVec.toNat_ofNat]; omega
  obtain rfl := hw.rbp
  simp only [Mem, HwC] at hm0
  xgoto hk hm0
  xrun hk stops ["wm_run__stop", "wm_run__hand_t", "wm_run__enter"]
  case ht =>
    rename_i hz
    have hvt' : v = g'.s.t := by
      rw [hax32, hbx32] at hz
      have := congrArg BitVec.toNat hz
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv32, Nat.mod_eq_of_lt ht32] at this
    refine exit_lab hkp hf h hm .stop rfl (fun m hm' => ⟨g', ?_, ?_⟩)
    · refine hw.did (s' := g'.s) (w' := g'.w) ?_ hvt rfl rfl hw.df rfl rfl ⟨hbx, h13, h12, trivial⟩
        (hhw.to (by simp) (by simp [Lab.looseC]) (by simp) (by simp) ⟨rfl, rfl, rfl, rfl, rfl⟩) (noteAt_zero hnt)
      unfold rPkAns; rw [ite_eq_left hvt']; rfl
    · simp only [Mem, HwC]; exact hm'
  case ht =>
    rename_i hz hb
    have hne : v ≠ g'.s.t := by
      rintro rfl; rw [hax32, hbx32] at hz; simp at hz
    have hc0 : g'.s.c = 0 := hc1.1 hb
    refine exit_lab hkp hf h hm .handT rfl (fun m hm' => ⟨{ g' with s := { g'.s with t := v }, w := { g'.w with c := g'.w.c - 1#64 } }, ?_, ?_⟩)
    · refine hw.did (s' := { g'.s with t := v }) (w' := { g'.w with c := g'.w.c - 1#64 }) ?_ hv rfl rfl hw.df rfl rfl ⟨?_, h13, h12⟩
        { hhw.to (l' := .handT) (s' := { g'.s with t := v }) (by simp) (by simp [Lab.looseC]) (by simp) (by simp) ⟨rfl, rfl, rfl, rfl, rfl⟩ with
          c := fun _ => .inr ⟨trivial, hc0, hc2 hc0⟩ } (noteAt_zero hnt)
      · unfold rPkAns; rw [ite_eq_right hne, ite_eq_left hc0]; rfl
      · show BitVec.setWidth 64 (BitVec.setWidth 32 q.regs.rax.toBitVec) = _
        rw [hax32]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    · simp only [Mem, HwC]; xsep hm'
  case h.hf.h.h.hf =>
    rename_i hz hb
    have hne : v ≠ g'.s.t := by
      rintro rfl; rw [hax32, hbx32] at hz; simp at hz
    have hc0 : g'.s.c ≠ 0 := fun e => by rw [hc1.2 e] at hb; exact absurd hb (by decide)
    refine ExitS_mono (fun m hm' => ?_) (enter_runs hk hkp hf h hm { g' with s := { g'.s with t := v, c := g'.s.c - 1 }, w := { g'.w with c := g'.w.c - 1#64 } } _
      (hw.next (s' := { g'.s with t := v, c := g'.s.c - 1 }) (w' := { g'.w with c := g'.w.c - 1#64 }) ?_ ⟨rfl, rfl, hw.df, rfl, rfl⟩) hv ⟨?_, h13, h12⟩
      { hhw.to (l' := .pk) (s' := { g'.s with t := v }) (by simp) (by simp [Lab.looseC]) (by simp) (by simp) ⟨rfl, rfl, rfl, rfl, rfl⟩ with
          c := fun _ => .inl (hc3 hc0) } hnt)
    · simp only [Mem, HwC]; xsep hm'
    · unfold rPkAns; rw [ite_eq_right hne, ite_eq_right hc0]
    · show BitVec.setWidth 64 (BitVec.setWidth 32 q.regs.rax.toBitVec) = _
      rw [hax32]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

end

end ConLecheX86.F2.Prove.Head
