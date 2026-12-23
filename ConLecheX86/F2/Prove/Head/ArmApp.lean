import ConLecheX86.F2.Prove.Head.ArmCuts
import ConLecheX86.F2.Prove.Head.Ends

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.ArmApp

open WmCode

/-- The text of the arm, with the dispatch in front of it. -/
def code : Program := r3 ++ r4 ++ r5 ++ r6 ++ r7 ++ r8 ++ r9 ++ r10

section
variable [XHost] (L : Lim2) {W : KView} (hs : W.Stk) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns)
variable (wm : WMem (KView.withEnv W))
variable (n : Nat) (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64)
variable (M : Except Stop ((Handle × Bool) × RState)) (n₀ : Nat)

/-- The arm's own cuts. `f`, `x`: the head's function and argument. -/
inductive PCut (W : KView)
  | app (g : G W) (f x : Handle)
  | appL (g : G W) (f x : Handle)
  /-- the argument has variables -/
  | opn (g : G W) (f x : Handle)
  /-- it is no variable -/
  | rcd (g : G W) (f x : Handle)
  /-- there is no room for a record -/
  | full (g : G W) (f x : Handle)
  /-- an argument has been pushed; the new head has not been looked at -/
  | next (g : G W)
  | dispC (g : G W) (v : NodeE)

/-- In the middle of a push: the registers hold the function, the argument and the slot below the first argument's. -/
def Push (g : G W) (f x : Handle) (q : MachineData) : Prop :=
  (∃ q₀, Facts L hs K C wm n y t b M .disp g q₀) ∧ wmMeas g.σ.store g.φ .disp g.s ≤ n₀ + 1 ∧ g.σ.store.viewE? g.s.t = some (.app f x) ∧ Rg t b q ∧
    q.regs.rbx.toBitVec = BitVec.ofNat 64 f ∧ q.regs.rcx.toBitVec = BitVec.ofNat 64 x ∧ q.regs.r13.toBitVec = slotAt b (g.s.a - 1) ∧
    q.regs.r12.toBitVec = slotAt b g.s.e ∧ q.regs.r8.toBitVec = b + 128#64 ∧ g.s.a ≠ 0 ∧ g.σ.store.lbr x ≠ 0

/-- The arm's cut table. -/
def cuts : Cuts (PCut W) where
  lab
    | .app .. => "wm_run__app"
    | .appL .. => "wm_run__app_l"
    | .opn .. => "wm_run__app_open"
    | .rcd .. => "wm_run__app_rec"
    | .full .. => "wm_run__app_full"
    | .next _ => "wm_run__app_n"
    | .dispC .. => "wm_run__disp_c"
  pre
    | .app g f x => fun q => Facts L hs K C wm n y t b M .disp g q ∧ wmMeas g.σ.store g.φ .disp g.s ≤ n₀ + 1 ∧ g.σ.store.viewE? g.s.t = some (.app f x)
    | .appL g f x => fun q => Facts L hs K C wm n y t b M .disp g q ∧ wmMeas g.σ.store g.φ .disp g.s ≤ n₀ + 1 ∧ g.σ.store.viewE? g.s.t = some (.app f x) ∧
        q.regs.r8.toBitVec = b + 128#64
    | .opn g f x => Push L hs K C wm n y t b M n₀ g f x
    | .rcd g f x => fun q => Push L hs K C wm n y t b M n₀ g f x q ∧ ∀ v, g.σ.store.viewE? x = some v → ∀ j, v ≠ .bvar j
    | .full g f x => fun q => Push L hs K C wm n y t b M n₀ g f x q ∧ (∀ v, g.σ.store.viewE? x = some v → ∀ j, v ≠ .bvar j) ∧ g.s.A.room = false
    | .next g => fun q => Facts L hs K C wm n y t b M .disp g q ∧ wmMeas g.σ.store g.φ .disp g.s + 1 ≤ n₀ ∧ q.regs.r8.toBitVec = b + 128#64
    | .dispC g v => fun q => Facts L hs K C wm n y t b M .disp g q ∧ wmMeas g.σ.store g.φ .disp g.s + 1 ≤ n₀ ∧ g.σ.store.viewE? g.s.t = some v ∧
        (∀ f x, v ≠ .app f x) ∧ BitVec.setWidth 32 q.regs.rax.toBitVec = BitVec.ofNat 32 (tagOf (.e v))
  mem
    | .app g .. | .appL g .. | .opn g .. | .rcd g .. | .full g .. | .next g | .dispC g _ => fun _ => SepProp.Satisfies (Mem y R ra t b g)
  meas
    | .app g .. => fun _ => 8 * wmMeas g.σ.store g.φ .disp g.s + 7
    | .appL g .. => fun _ => 8 * wmMeas g.σ.store g.φ .disp g.s + 6
    | .opn g .. => fun _ => 8 * wmMeas g.σ.store g.φ .disp g.s + 5
    | .rcd g .. => fun _ => 8 * wmMeas g.σ.store g.φ .disp g.s + 4
    | .full g .. => fun _ => 8 * wmMeas g.σ.store g.φ .disp g.s + 3
    | .next g => fun _ => 8 * wmMeas g.σ.store g.φ .disp g.s + 7
    | .dispC g _ => fun _ => 8 * wmMeas g.σ.store g.φ .disp g.s + 1

variable {L hs K C wm n y R ra t b M n₀}
variable {post : MachineState → Prop} {i : Nat}

/-- **What a push gives**: the machine's facts at the new ghost, and a smaller measure. -/
theorem pushed (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) {g : G W} {q₀ q : MachineData}
    (h : Facts L hs K C wm n y t b M .disp g q₀) {A' : Area} {w' : HW} {f : Handle} (hr : Rg t b q)
    (hst : wmStepF2 L (runP K C n y) .disp g.s g.σ = .ok ((.disp, { g.s with A := A', a := g.s.a - 1, t := f }), g.σ))
    (hbx : q.regs.rbx.toBitVec = BitVec.ofNat 64 f) (h13 : q.regs.r13.toBitVec = slotAt b (g.s.a - 1)) (h12 : q.regs.r12.toBitVec = slotAt b g.s.e)
    (hhw : HwOK (runP K C n y) b .disp { g.s with A := A', a := g.s.a - 1, t := f } w') (hlf : LiveE g.σ.store f)
    (hA : ∀ i, g.s.sb ≤ i → i < 1024 → A'.h i = g.s.A.h i) (hnt : w'.nt = g.w.nt) :
    Facts L hs K C wm n y t b M .disp ⟨{ g.s with A := A', a := g.s.a - 1, t := f }, g.σ, g.x, g.φ, w'⟩ q ∧
      wmMeas g.σ.store g.φ .disp { g.s with A := A', a := g.s.a - 1, t := f } + 1 < wmMeas g.σ.store g.φ .disp g.s :=
  Did.out keeps falls h (Did.same (.inl rfl) h hr hst ⟨hbx, h13, h12, trivial⟩ hhw hlf hA (Nat.le_refl _) hnt)

set_option maxHeartbeats 4000000 in
theorem r_app (hk : XInfixAt code i) {T : MachineState → Prop} (g : G W) (f x : Handle) :
    (cuts L hs K C wm n y R ra t b M n₀).Region T (.app g f x) := by
  xenter hk
  obtain ⟨h, hms, hv⟩ := hpre
  xrun hk
  xcut (.appL g f x)
  · exact ⟨h.regs (.inl rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl, hms, hv, by show s.regs.rbp.toBitVec + 128#64 = _; rw [h.rbp]⟩
  · exact hm
  all_goals omega

set_option maxHeartbeats 8000000 in
/-- A closed argument pushed, an argument with variables sent on, or no slot left. -/
theorem r_appL (hk : XInfixAt code i) (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) (g : G W) (f x : Handle) :
    (cuts L hs K C wm n y R ra t b M n₀).Region ((ConLecheX86.F2.Prove.Head.cuts L hs K C wm n y R ra t b M).Tgt post n₀) (.appL g f x) := by
  xenter hk
  obtain ⟨h, hms, hv, h8⟩ := hpre
  obtain rfl := h.rbp
  obtain ⟨hbx, h13, h12, -⟩ := id h.head
  have hac := h.run.acc
  have hsb := h.safe.sb
  have hab := h.safe.a
  have hok := h.rep.1
  simp only [Area.nSlots] at hsb
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h.r15]; exact h.run.h15
  have hwB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [h15s]; exact RdOK.of_wr h.acc.1.2.1
  obtain ⟨htg, hsp3, ht32⟩ := nodeTag hok hv
  obtain ⟨hf1, hx1, hlf, hlx, -⟩ := nodeApp hok hv
  obtain ⟨vx, hvx⟩ := Option.isSome_iff_exists.mp hlx
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  obtain ⟨-, hspx, hx32⟩ := nodeTag hok hvx
  obtain ⟨-, hspf, hf32⟩ := nodeTag hok hvf
  obtain ⟨hlbx, -⟩ := nodeLbr hok hvx
  have hbx' : s.regs.rbx.toBitVec.toNat = g.s.t := by rw [hbx, ofNat64_toNat ht32]
  have hx64 := ofNat64_toNat hx32
  have hrg : Rg t s.regs.rbp.toBitVec s := h.rg
  have hwA := h.safe.wf
  simp only [Mem, KCells, StoreCells2] at hmem ⊢
  rw [← h15s] at hmem ⊢
  xstep 4
  ·
    rename_i hjbe
    have ha0 : g.s.a = 0 := by
      have h1 := slotAt_toNat hac.2 (show g.s.a ≤ 1024 by omega)
      have h2 := hac.2
      rw [h8, h13] at hjbe
      simp only [BitVec.ult, decide_eq_false_iff_not, h1, BitVec.toNat_add, BitVec.toNat_ofNat] at hjbe
      omega
    have hst : wmStepF2 L (runP K C n y) .disp g.s g.σ = .ok ((.hand, g.s), g.σ) := (step_disp hv).trans (rApp_zero ha0)
    refine exit_out (exit_lab keeps falls h hms .hand rfl (fun m' hm' => ?_))
    refine ⟨g, Did.same (.inl rfl) h ⟨rfl, hrg.rsp, hrg.df, hrg.r14, hrg.r15⟩ hst ⟨hbx, h13, h12, trivial⟩
      (h.hw.next (.inl rfl) rfl (h.hw.sb (by intro h; cases h)) (h.hw.nx (by intro h; cases h)) rfl (.inl (h.hw.c_eq (.inl rfl))) (by intro h; cases h))
      (by show (g.σ.store.viewE? _).isSome; rw [hv]; rfl) (fun _ _ _ => rfl) (Nat.le_refl _) rfl, ?_⟩
    simp only [Mem, KCells, StoreCells2]
    rw [← h15s]
    xsep hm'
  rename_i hjbe
  have ha0 : g.s.a ≠ 0 := by
    intro ha0
    rw [h8, h13, ha0, show slotAt s.regs.rbp.toBitVec 0 = s.regs.rbp.toBitVec + 128#64 from rfl] at hjbe
    simp [BitVec.ult] at hjbe
  have hp1 : PtrAt s.regs.r13.toBitVec s.regs.rbp.toBitVec g.s.a := ⟨h13⟩
  have ha1 := slot_wr hac (by omega) (IsSlot.pred hp1 (by omega))
  have h13' : s.regs.r13.toBitVec - 4#64 = slotAt s.regs.rbp.toBitVec (g.s.a - 1) := by rw [h13, slotAt_pred (by omega)]
  refine wpS_rcx (v := BitVec.ofNat 64 x) ?_ ?_
  · rw [hbx']; exact zext hx1
  xstep 1
  refine wpS_rbx (v := BitVec.ofNat 64 f) ?_ ?_
  · rw [hbx']; exact zext hf1
  xrun hk
  ·
    rename_i hz
    have hz' : g.σ.store.lbr x ≠ 0 := by
      intro h0
      rw [← hlbx, ← range0, ← hx64] at h0
      rw [h0] at hz; simp at hz
    xcut (.opn g f x)
    · exact ⟨⟨s, h⟩, hms, hv, ⟨rfl, hrg.rsp, hrg.df, hrg.r14, hrg.r15⟩, rfl, rfl, h13', h12, h8, ha0, hz'⟩
    · simp only [Mem, KCells, StoreCells2]
      rw [← h15s]
      xsep hm
    all_goals omega
  ·
    rename_i hz
    have hz' : g.σ.store.lbr x = 0 := by rw [← hlbx, ← range0, ← hx64]; exact hz
    have hxv : (BitVec.setWidth 32 (BitVec.ofNat 64 x)).toNat = x := by simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have hst : wmStepF2 L (runP K C n y) .disp g.s g.σ = _ := (step_disp hv).trans (rApp_closed ha0 hz')
    have hp := fun q hq h1 h2 h3 => pushed (q := q) (w' := g.w) keeps falls h hq hst h1 h2 h3
      (h.hw.next (.inl rfl) rfl (h.hw.sb (by intro h; cases h)) (h.hw.nx (by intro h; cases h)) rfl (.inl (h.hw.c_eq (.inl rfl))) (by intro h; cases h)) hlf
      (fun i h1 _ => Area.h_setH_ne _ (by omega)) rfl
    have hmm := (hp { s with regs := { s.regs with rbx := ⟨BitVec.ofNat 64 f⟩, r13 := ⟨s.regs.r13.toBitVec - 4#64⟩ } } ⟨rfl, hrg.rsp, hrg.df, hrg.r14, hrg.r15⟩ rfl h13' h12).2
    dsimp only at hmm
    xcut (.next ⟨{ g.s with A := g.s.A.setH (g.s.a - 1) x, a := g.s.a - 1, t := f }, g.σ, g.x, g.φ, g.w⟩)
    · refine ⟨(hp _ ?_ ?_ ?_ ?_).1, by omega, h8⟩
      · exact ⟨rfl, hrg.rsp, hrg.df, hrg.r14, hrg.r15⟩
      · exact rfl
      · exact h13'
      · exact h12
    · rw [hxv] at hm
      simp only [Mem, KCells, StoreCells2]
      rw [← h15s]
      xsep hm
    all_goals omega

set_option maxHeartbeats 4000000 in
/-- The new head looked at: another application, or the dispatch. -/
theorem r_next (hk : XInfixAt code i) {T : MachineState → Prop} (g : G W) : (cuts L hs K C wm n y R ra t b M n₀).Region T (.next g) := by
  xenter hk
  obtain ⟨h, hms, h8⟩ := hpre
  obtain ⟨hbx, h13, h12, -⟩ := id h.head
  have hok := h.rep.1
  have hl : LiveE g.σ.store g.s.t := by
    obtain ⟨T, _, _, _, hd, _⟩ := h.safe.at'
    exact live_of_dec (by rw [hd]; rfl)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨htg, hsp3, ht32⟩ := nodeTag hok hv
  have hbx' : s.regs.rbx.toBitVec.toNat = g.s.t := by rw [hbx, ofNat64_toNat ht32]
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h.r15]; exact h.run.h15
  have hwB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [h15s]; exact RdOK.of_wr h.acc.1.2.1
  simp only [Mem, KCells, StoreCells2] at hmem ⊢
  rw [← h15s] at hmem ⊢
  xrun hk
  ·
    rename_i htag
    rw [hbx', tag8 (by decide), htg] at htag
    obtain ⟨f, x, rfl⟩ := isApp htag
    xcut (.appL g f x)
    · exact ⟨h.regs (.inl rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl, by omega, hv, h8⟩
    · simp only [Mem, KCells, StoreCells2]
      rw [← h15s]
      xsep hm
    all_goals omega
  ·
    rename_i htag
    have hna : ∀ f x, v ≠ .app f x := by
      rintro f x rfl
      have : BitVec.setWidth 8 (g.x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) = 5#8 := by rw [hbx']; exact (tag8 (by decide)).mpr htg
      rw [this] at htag; simp at htag
    xcut (.dispC g v)
    · exact ⟨h.regs (.inl rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl, hms, hv, hna, by
        show BitVec.setWidth 32 (BitVec.setWidth 8 (g.x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) = _
        rw [hbx']; exact tag32 htg⟩
    · simp only [Mem, KCells, StoreCells2]
      rw [← h15s]
      xsep hm
    all_goals omega

set_option maxHeartbeats 4000000 in
/-- **The dispatch behind the test for an application.** -/
theorem r_dispC (hk : XInfixAt code i) (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) (g : G W) (v : NodeE) :
    (cuts L hs K C wm n y R ra t b M n₀).Region ((ConLecheX86.F2.Prove.Head.cuts L hs K C wm n y R ra t b M).Tgt post n₀) (.dispC g v) := by
  xenter hk
  obtain ⟨h, hms, hv, hna, hax⟩ := hpre
  have harm : ∀ {lb : String} {q : MachineData}, armed false v = true → armS false v = lb →
      (q.regs.rbp = s.regs.rbp ∧ q.regs.rsp = s.regs.rsp ∧ q.regs.r14 = s.regs.r14 ∧ q.regs.r15 = s.regs.r15 ∧ q.regs.rbx = s.regs.rbx ∧
        q.regs.r13 = s.regs.r13 ∧ q.regs.r12 = s.regs.r12) → q.df = s.df →
      ExitS (fun a s' => Runs a s' ((ConLecheX86.F2.Prove.Head.cuts L hs K C wm n y R ra t b M).Tgt post n₀)) (Kraken.Labels.label! lb) q
        (SepProp.Satisfies (Mem y R ra t b g)) := by
    intro lb q ha hlb hr hdf m hm
    refine Runs.done (Or.inr ⟨.arm false v g, by simp only [Cuts.addr, cuts_arm, hlb], ⟨⟨h.regs (.inl rfl) hr hdf, hv, ha⟩, hm⟩, ?_⟩)
    show wmMeas _ _ .disp _ - 1 < n₀
    omega
  xrun hk
  iterate 5
    case ht =>
      rename_i he
      rw [hax] at he
      refine exit_out ?_
      cases v <;> first | exact harm rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl | (exfalso; revert he; simp [tagOf]; done) | exact absurd rfl (hna _ _)
  rename_i a1 a2 a3 a4 a5
  rw [hax] at a1 a2 a3 a4 a5
  have hst : wmStepF2 L (runP K C n y) .disp g.s g.σ = .ok ((.stop, g.s), g.σ) := by
    rw [step_disp hv]
    cases v <;> first | rfl | (exfalso; revert a1 a2 a3 a4 a5; simp [tagOf]; done) | exact absurd rfl (hna _ _)
  obtain ⟨hbx, h13, h12, -⟩ := id h.head
  refine exit_out (exit_lab keeps falls h (by omega) .stop rfl (fun m' hm' => ?_))
  exact ⟨g, Did.same (.inl rfl) h ⟨h.rbp, h.rsp, h.df, h.r14, h.r15⟩ hst ⟨hbx, h13, h12, trivial⟩
    (h.hw.next (.inl rfl) rfl (h.hw.sb (by intro h; cases h)) (h.hw.nx (by intro h; cases h)) rfl (.inl (h.hw.c_eq (.inl rfl))) (by intro h; cases h))
    (by show (g.σ.store.viewE? _).isSome; rw [hv]; rfl) (fun _ _ _ => rfl) (Nat.le_refl _) rfl, hm'⟩

end

end ConLecheX86.F2.Prove.Head.ArmApp
