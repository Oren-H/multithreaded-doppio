import ConLecheX86.F2.Prove.Head.Ldisp
import ConLecheX86.F2.Prove.Head.LvC
import ConLecheX86.F2.Prove.Head.OldR
import ConLecheX86.F2.Prove.Head.ArmSteps
import ConLecheX86.F2.Models.Head.Keeps

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

open ConLecheX86.F2.Prove.Head.WmCode (code_wm_run)
open ConLecheX86.F2.Prove.F7.Infer.Body.App (live_facts end_any)

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)} {post : MachineState → Prop}

/-- The registers of a head whose levels are still to come. -/
structure HRegs (t : MachineData) (b : BitVec 64) (s : MS) (q : MachineData) : Prop where
  rbp : q.regs.rbp.toBitVec = b
  rsp : q.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64
  df : q.df = false
  r14 : q.regs.r14 = t.regs.r14
  r15 : q.regs.r15 = t.regs.r15
  rbx : q.regs.rbx.toBitVec = BitVec.ofNat 64 s.t
  r13 : q.regs.r13.toBitVec = slotAt b s.a
  r12 : q.regs.r12.toBitVec = slotAt b s.e

/-- The ghost with another counter word. -/
def G.cw (g : G W) (c : BitVec 64) : G W := { g with w := { g.w with c := c } }

/-- The two labels as a cut table of their own: `none` is `wm_run__lconv`, `some w0` is `wm_run__lconv_0` with the counter's word `w0`. -/
def vcuts (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g : G W) (c' : Nat) :
    Cuts (Option (BitVec 64)) where
  lab | none => "wm_run__lconv" | some _ => "wm_run__lconv_0"
  pre | none => HRegs t b g.s | some _ => fun q => HRegs t b g.s q ∧ c' = 0
  mem | none => fun _ => SepProp.Satisfies (Mem y R ra t b (g.cw (BitVec.ofNat 64 c'))) | some w0 => fun _ => SepProp.Satisfies (Mem y R ra t b (g.cw w0))
  meas | none => fun _ => 0 | some _ => fun _ => 1

theorem v_zero {k : Nat} (hk : XInfixAt code_wm_run k) {T : MachineState → Prop} (hacc : AreaAcc b) (g : G W) (c' : Nat) (w0 : BitVec 64) :
    (vcuts y R ra t b g c').Region T (some w0) := by
  xenter hk
  obtain ⟨h, rfl⟩ := hpre
  obtain rfl := h.rbp
  have hWr := hacc.1
  simp only [Mem, HwC, G.cw] at hmem ⊢
  xrun hk
  xcut none
  · exact ⟨rfl, h.rsp, h.df, h.r14, h.r15, h.rbx, h.r13, h.r12⟩
  · simp only [Mem, HwC, G.cw]; xsep hm

/-- An exit of the two labels' own table to the machine's. -/
theorem exit_out' {ι : Type} {C' : Cuts ι} {T : MachineState → Prop} {n' : Nat} {a : Int64} {s : MachineData} {M : DataMem → Prop}
    (h : ExitS (fun a s' => Runs a s' T) a s M) : ExitS (fun a s' => Runs a s' (C'.Tgt (fun st => Runs st.pc st.data T) n')) a s M :=
  fun m hm => Runs.done (Or.inl (h m hm))

set_option maxHeartbeats 8000000 in
theorem v_conv {k : Nat} (hk : XInfixAt code_wm_run k) (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) (hend : EndsAt t R post)
    (hlv : (lvC (KView.withEnv W) (fun fe => (C fe y.e (K fe n y.e)).lv) n).Meets 0 (Kraken.Labels.label! "asks_wm_lv")) (g : G W) {n₀ : Nat} {q₀ : MachineData}
    (h : Facts L hs K C wm n y t b M .ldisp g q₀) (hms : wmMeas g.σ.store g.φ .ldisp g.s ≤ n₀ + 1) (c' : Nat)
    (hst : wmStepF2 L (runP K C n y) .ldisp g.s g.σ = rLconv (runP K C n y) { g.s with c := c' } g.σ) :
    (vcuts y R ra t b g c').Region (fun st => Runs st.pc st.data ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) none := by
  xenter hk
  have hr : HRegs t b g.s s := hpre
  obtain rfl := hr.rbp
  have h14' : s.regs.r14.toBitVec = y.S := by rw [hr.r14]; exact h.run.h14
  have h15' : s.regs.r15.toBitVec = y.B := by rw [hr.r15]; exact h.run.h15
  have hWr := h.run.acc.1
  obtain ⟨⟨T, T', V, X, hT, -, hLv, -⟩, hL0⟩ := h.safe.at'
  have hwf := h.rep.1.wf
  have hl : LiveE g.σ.store g.s.t := live_of_dec (by rw [hT]; rfl)
  obtain ⟨-, -, -, -, h32⟩ := live_facts h.rep.1 hl
  have hL32 := lvS_lt hwf hLv
  have hlw := h.hw.l rfl
  obtain ⟨hal, hlo, harea⟩ := h.stk hr.rsp (u := 48) (by decide)
  simp only [Mem, HwC, G.cw] at hmem ⊢
  xrun hk
  refine wpS_callKF _ (F := ?F1) (by xtgt) hlv (⟨y.S, y.B, y.fe, g.x, g.σ, g.φ, y.e, y.lo, y.lim, ⟨g.s.t, g.s.L⟩⟩ : KArgs (KView.withEnv W) LvArg)
    ?hmem ?h14 ?h15 ?hregs ?hxi ?hxf ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem => simp only [KAt]; rw [hr.rsp]; xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs =>
    refine ⟨?_, ?_⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = g.s.t
      rw [hr.rbx]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 g.w.l)).toNat = g.s.L
      rw [hlw, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL32]; exact Nat.mod_eq_of_lt (Nat.lt_trans hL32 (by decide))
  case hxi => trivial
  case hxf => exact ⟨T, T', hT, hL0, hLv⟩
  case hrep => exact h.rep
  case hn => exact h.le_n (by decide)
  case htop => exact Nat.le_trans h.fuel h.run.top
  case hlo => exact h.run.slack
  case hneed => exact hlo
  case hacc => exact h.acc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hr.df
  case hend =>
    intro ra' a' s1 hg' hm'
    exact Runs.done (Or.inl (Runs.done (Or.inl (hend _ _ (ConLecheX86.Prove.Exit.GiveUpAt.trans hg' hr.r14 hr.r15 Kept.intro) (end_any hm' (by xent))))))
  case hret =>
    intro s1 v σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
    obtain ⟨hr1, hlv1⟩ : s1.regs.rax.toBitVec.toNat = v ∧ LiveE σ1.store v := hres1
    obtain ⟨-, -, -, -, hv32⟩ := live_facts hrep1.1 hlv1
    have hlo1 := lo_of hr1 hv32
    dsimp only at hm1 hrep1 hgeo1 hext1 hφ1 hpk1
    simp only [KAt]
    xrun hk stops ["wm_run__disp"]
    refine exit_out' (exit_lab keeps falls h hms .disp rfl fun m' hm' => ?_)
    refine ⟨⟨{ g.s with c := c', t := v }, σ1, x1, φ1, { g.w with c := BitVec.ofNat 64 c', nt := 0#64 }⟩, ?_, ?_⟩
    · exact { step := hst.trans (rLconv_run hm1), live := hlv1, paid := (by rintro (e | e) <;> cases e), round := (fun e => by cases e), rbp := rfl, rsp := hr.rsp,
              df := (by first | rfl | exact hr.df), r14 := hr.r14, r15 := hr.r15, head := ⟨hlo1, hr.r13, hr.r12, trivial⟩,
              hw := { d := h.hw.d, want := h.hw.want, sn := h.hw.sn, i := h.hw.i, mode := h.hw.mode, rk := h.hw.rk, sb := fun _ => h.hw.sb (by decide),
                      nx := fun _ => h.hw.nx (by decide), c := fun _ => .inl rfl, u := fun _ => (h.hw.u (by decide)).imp (fun e => by cases e), l := fun e => by cases e },
              note := NoteOK.zero, rep := hrep1, geom := hgeo1, ext := hext1, fuel := hφ1, pads := hpk1 }
    · simp only [Mem, HwC]
      rw [← hr.rsp]
      xsep hm'

/-- **The exit to `wm_run__lconv`** of an arm of `ldisp`: the counter's word is the number `c'`, and what is left of the step is the levels put into the head. -/
theorem conv_exit {k : Nat} (hk : XInfixAt code_wm_run k) (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) (hend : EndsAt t R post)
    (hlv : (lvC (KView.withEnv W) (fun fe => (C fe y.e (K fe n y.e)).lv) n).Meets 0 (Kraken.Labels.label! "asks_wm_lv")) (g : G W) {n₀ : Nat} {q₀ : MachineData}
    (h : Facts L hs K C wm n y t b M .ldisp g q₀) (hms : wmMeas g.σ.store g.φ .ldisp g.s ≤ n₀ + 1) (c' : Nat)
    (hst : wmStepF2 L (runP K C n y) .ldisp g.s g.σ = rLconv (runP K C n y) { g.s with c := c' } g.σ) {q : MachineData} (hr : HRegs t b g.s q)
    {A : DataMem → Prop} (hA : ∀ m, A m → m ⊨ Mem y R ra t b (g.cw (BitVec.ofNat 64 c'))) :
    ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__lconv") q A := fun m hm =>
  runs_trans ((vcuts y R ra t b g c').runs_label (fun i => by
    cases i with
    | none => exact v_conv hk keeps falls hend hlv g h hms c' hst
    | some w0 => exact v_zero hk h.run.acc g c' w0) none rfl (s := { q with dmem := m }) ⟨hr.rbp, hr.rsp, hr.df, hr.r14, hr.r15, hr.rbx, hr.r13, hr.r12⟩ (hA m hm))
    fun _ h => h

/-- **The exit to `wm_run__lconv_0`**: no step is left; the counter's word is any. -/
theorem conv0_exit {k : Nat} (hk : XInfixAt code_wm_run k) (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) (hend : EndsAt t R post)
    (hlv : (lvC (KView.withEnv W) (fun fe => (C fe y.e (K fe n y.e)).lv) n).Meets 0 (Kraken.Labels.label! "asks_wm_lv")) (g : G W) {n₀ : Nat} {q₀ : MachineData}
    (h : Facts L hs K C wm n y t b M .ldisp g q₀) (hms : wmMeas g.σ.store g.φ .ldisp g.s ≤ n₀ + 1) (hc : g.s.c = 0)
    (hst : wmStepF2 L (runP K C n y) .ldisp g.s g.σ = rLconv (runP K C n y) g.s g.σ) {q : MachineData} (hr : HRegs t b g.s q) (w0 : BitVec 64)
    {A : DataMem → Prop} (hA : ∀ m, A m → m ⊨ Mem y R ra t b (g.cw w0)) :
    ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__lconv_0") q A := fun m hm =>
  runs_trans ((vcuts y R ra t b g 0).runs_label (fun i => by
    cases i with
    | none => exact v_conv hk keeps falls hend hlv g h hms 0 (by rw [hst, show ({ g.s with c := 0 } : MS) = g.s by rw [← hc]])
    | some w0 => exact v_zero hk h.run.acc g 0 w0) (some w0) rfl (s := { q with dmem := m })
      ⟨⟨hr.rbp, hr.rsp, hr.df, hr.r14, hr.r15, hr.rbx, hr.r13, hr.r12⟩, rfl⟩ (hA m hm))
    fun _ h => h

/-- **A head without an arm of its own** at `ldisp`: the levels are put in. -/
theorem r_lconv {k : Nat} (hk : XInfixAt code_wm_run k) (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) (hend : EndsAt t R post)
    (hlv : (lvC (KView.withEnv W) (fun fe => (C fe y.e (K fe n y.e)).lv) n).Meets 0 (Kraken.Labels.label! "asks_wm_lv")) (g : G W) (v : NodeE)
    (ha : ∀ f x, v ≠ .app f x) (hl : ∀ ty b, v ≠ .lam ty b) (hb : ∀ j, v ≠ .bvar j) (he : ∀ ty x b, v ≠ .letE ty x b) :
    (cuts L hs K C wm n y R ra t b M).Region post (.arm true v g) := by
  intro s hpre m hmem
  obtain ⟨h, hv, -⟩ := hpre
  have h : Facts L hs K C wm n y t b M .ldisp g s := h
  have hcw : g.w.c = BitVec.ofNat 64 g.s.c := by
    rcases h.hw.c (by decide) with e | ⟨e, -⟩
    · exact e
    · exact e.elim
  have hst : wmStepF2 L (runP K C n y) .ldisp g.s g.σ = rLconv (runP K C n y) { g.s with c := g.s.c } g.σ := by
    rw [step_ldisp hv]
    cases v <;> first | rfl | exact absurd rfl (ha _ _) | exact absurd rfl (hl _ _) | exact absurd rfl (hb _) | exact absurd rfl (he _ _ _)
  have hx := conv_exit (R := R) (ra := ra) hk keeps falls hend hlv g h (n₀ := wmMeas g.σ.store g.φ .ldisp g.s - 1) (by lia) g.s.c hst
    (q := s) ⟨h.rbp, h.rsp, h.df, h.r14, h.r15, h.head.1, h.head.2.1, h.head.2.2.1⟩ (A := SepProp.Satisfies (Mem y R ra t b g))
    (fun m hm => by simp only [G.cw, ← hcw]; exact hm) m hmem
  have ha' : (cuts L hs K C wm n y R ra t b M).addr (.arm true v g) = Kraken.Labels.label! "wm_run__lconv" := by
    simp only [Cuts.addr, cuts_arm]
    cases v <;> first | rfl | exact absurd rfl (ha _ _) | exact absurd rfl (hl _ _) | exact absurd rfl (hb _) | exact absurd rfl (he _ _ _)
  rw [ha']
  exact hx

end ConLecheX86.F2.Prove.Head
