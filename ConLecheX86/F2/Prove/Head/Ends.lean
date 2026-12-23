import ConLecheX86.F2.Prove.Head.Rounds
import ConLecheX86.F2.Prove.Head.KnotC
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Head.KForm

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
open ConLecheX86.F2.Prove.F7.Infer.Body.App (KCells_eq live_facts end_any)

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)} {post : MachineState → Prop}

/-- The header's cells without the note's. -/
def HwR (b : BitVec 64) (w : HW) : SepProp :=
  (b ↦₆₄ w.d) ∗ ((b + 8#64) ↦₆₄ w.want) ∗ ((b + 16#64) ↦₆₄ w.sn) ∗ ((b + 24#64) ↦₆₄ w.i) ∗ ((b + 32#64) ↦₆₄ w.sb) ∗ ((b + 40#64) ↦₆₄ w.nx) ∗
    ((b + 48#64) ↦₆₄ w.c) ∗ ((b + 64#64) ↦₆₄ w.l) ∗ ((b + 72#64) ↦₆₄ w.w72) ∗ ((b + 80#64) ↦₆₄ w.w80) ∗
    ((b + 88#64) ↦₆₄ w.w88) ∗ ((b + 96#64) ↦₆₄ w.w96) ∗ ((b + 104#64) ↦₆₄ w.mode) ∗ ((b + 112#64) ↦₆₄ w.u) ∗ ((b + 120#64) ↦₆₄ w.rk)

/-- `st_mk_app(rdi f, rsi a)`, the kept image unchanged. -/
def mkAppQ (V : KView) (nd : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.HH) :=
  rmCQ V { regs := ConLecheX86.Prove.F7.HH.regs, res := ConLecheX86.Prove.F7.resH, need := nd } (fun _ _ _ _ => True)
    (fun _ _ x _ _ _ x' _ => x'.kept = x.kept) (fun x _ _ => M3c.mkAppHF2 x.a x.b) fuelTop

/-- What the machine's `force` and `inst` are. -/
structure ForceInst (C : EnvV → Bool → KnotH → WmFns) (lr : EnvV → Handle → Handle → Array Handle → RM Handle) : Prop where
  force : ∀ fe e k, (C fe e k).force = fun A i => wmForceHF2 (lr fe) A i
  inst : ∀ fe e k, (C fe e k).inst = fun A t e => wmInstHF2 (lr fe) A t e

variable {lr : EnvV → Handle → Handle → Array Handle → RM Handle}

set_option maxHeartbeats 8000000 in
theorem r_stop {k : Nat} (hk : XInfixAt code_wm_run k) (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) (hend : EndsAt t R post)
    (hC : ForceInst C lr) (hlr : LrOK (LvS y.fe) (lr y.fe)) {ni : Nat} (hinst : (instC GdS LvS lr (KView.withEnv W) wm ni).Meets 0 (Kraken.Labels.label! "wm_inst"))
    (hni : ∀ r : BitVec 64, r.toNat ≤ ni) (g : G W) :
    (cuts L hs K C wm n y R ra t b M).Region post (.lab .stop g) := by
  xenter hk
  have h : Facts L hs K C wm n y t b M .stop g s := hpre
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h.r14]; exact h.run.h14
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h.r15]; exact h.run.h15
  obtain ⟨hbx, h13, h12, -⟩ := id h.head
  obtain ⟨T, T', V, X, hd, hsat, hlv, hgd, henv, -⟩ := h.safe.at'
  have hl : LiveE g.σ.store g.s.t := live_of_dec (by rw [hd]; rfl)
  obtain ⟨-, h3, -, -, h32⟩ := live_facts h.rep.1 hl
  have hbn : s.regs.rbx.toBitVec.toNat = g.s.t := by rw [hbx, BitVec.toNat_ofNat]; omega
  obtain ⟨hal, hlo, harea⟩ := h.stk h.rsp (u := 0) (by decide)
  xrun hk
  refine wpS_callA (KView.withEnv W) (y := ⟨y.S, y.B, y.fe, g.x, g.σ, g.φ, y.e, y.lo, y.lim, ⟨⟨g.s.t, g.s.e, 0⟩, b, g.s.A, g.w.nt, 0⟩⟩)
    (F := HwR b g.w ∗ (WFrame ra t ∗ R)) (by xtgt) hinst ?_ h14' h15' h.rbp ⟨?_, rfl, .inr ?_⟩ h.rep (Nat.le_trans h.fuel h.run.top) h.run.slack hlo
    ⟨_, _, T, T', V, hd, hsat, hlv, henv, hgd⟩ h.safe.wf ?_ h.note h.acc h.run.acc harea hal (by first | rfl | exact h.df) ?_ ?_
  · show Mem y R ra t b g ⊢ _
    simp only [ArAt, Mem, HwC, HwR, h.rsp]
    xent
  · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = g.s.t
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hbn]; omega
  · show s.regs.r12.toBitVec = s.regs.rbp.toBitVec + _
    rw [h12, h.rbp]; rfl
  · show s.regs.rsp.toBitVec.toNat ≤ _
    have := hni s.regs.rsp.toBitVec; omega
  · intro s' v A1 nt1 σ1 x1 φ1 hrun hres hrep1 hgeo1 hext1 hφ1 hpk1 hnt1
    replace hrun : wmInstHF2 (lr y.fe) g.s.A g.s.t g.s.e g.σ = .ok ((v, A1), σ1) := hrun
    have hT := (relOK_safe y.fe).zero hlv
    subst hT
    obtain ⟨hbt, hv⟩ := (all_specF2 (bt := placeLo g.s.mode) (relOK_safe y.fe) hlr).2.2.2 _ _ _ _ _ _ hrun _ _ _ h.rep.1.wf h.safe.wf hd hsat henv hgd
    have hlv1 : LiveE σ1.store v := live_of_dec (by rw [hv]; rfl)
    obtain ⟨-, k3, -, -, k32⟩ := live_facts hrep1.1 hlv1
    let g1 : G W := { s := { g.s with A := A1, t := v }, σ := σ1, x := x1, φ := φ1, w := { g.w with nt := nt1 } }
    have hd1 : ∀ q : MachineData, q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → q.df = false →
        q.regs.rbx.toBitVec = BitVec.ofNat 64 v → q.regs.r13 = s.regs.r13 → q.regs.r12 = s.regs.r12 → Did L K C wm n y t b .stop g .stopT g1 q := by
      intro q e1 e2 e3 e4 e5 e6 e7 e8
      exact { step := (by
                show ((C y.fe y.e (K y.fe n y.e)).inst g.s.A g.s.t g.s.e >>= fun p => pure (Lab.stopT, { g.s with A := p.2, t := p.1 })) g.σ = _
                rw [hC.inst, runBind hrun]; rfl),
              live := hlv1, paid := (by rintro (e | e) <;> cases e), round := (fun e => by cases e), rbp := (by rw [e1]; exact h.rbp),
              rsp := (by rw [e2]; exact h.rsp), df := e5, r14 := (by rw [e3]; exact h.r14), r15 := (by rw [e4]; exact h.r15),
              head := ⟨e6, by rw [e7]; exact h13, by rw [e8]; exact h12⟩,
              hw := { h.hw.relab (l' := .stopT) (by decide) (fun e => e.elim) (by decide) (by decide) with nx := fun _ => (h.hw.nx (by decide)).trans (by rw [show g1.s.A.nx = g.s.A.nx from hbt.nx]) }, note := hnt1, rep := hrep1, geom := hgeo1,
              ext := hext1, fuel := hφ1, pads := hpk1 }
    have hrax : (afterCall _ s').regs.rax.toBitVec.toNat = v := hres
    simp only [ArAt]
    xrun hk
    xcut (.lab .stopT g1)
    case pre =>
      refine (Did.out keeps falls h (hd1 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)).1
      all_goals first | rfl | exact h.df | skip
      apply BitVec.eq_of_toNat_eq
      show (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat = _
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, show s'.regs.rax.toBitVec.toNat = v from hrax, BitVec.toNat_ofNat]; omega
    case mem =>
      simp only [Mem, HwC, ← h.rsp]
      simp only [HwR] at hm
      xsep hm
    case meas =>
      exact Nat.lt_of_succ_lt (Did.out keeps falls h (hd1 { s with df := false, regs := { s.regs with rbx := ⟨BitVec.ofNat 64 v⟩ } } rfl rfl rfl rfl rfl rfl rfl rfl)).2
  · intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (hend _ _ (ConLecheX86.Prove.Exit.GiveUpAt.trans hg' h.r14 h.r15 Kept.intro) (end_any hm' (by xent))))

set_option maxHeartbeats 8000000 in
theorem r_hand {k : Nat} (hk : XInfixAt code_wm_run k) (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) (hend : EndsAt t R post)
    (hC : ForceInst C lr) (hlr : LrOK (LvS y.fe) (lr y.fe)) {ni : Nat} (hinst : (instC GdS LvS lr (KView.withEnv W) wm ni).Meets 0 (Kraken.Labels.label! "wm_inst"))
    (hni : ∀ r : BitVec 64, r.toNat ≤ ni) (g : G W) :
    (cuts L hs K C wm n y R ra t b M).Region post (.lab .hand g) := by
  xenter hk
  have h : Facts L hs K C wm n y t b M .hand g s := hpre
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h.r14]; exact h.run.h14
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h.r15]; exact h.run.h15
  obtain ⟨hbx, h13, h12, -⟩ := id h.head
  obtain ⟨T, T', V, X, hd, hsat, hlv, hgd, henv, -⟩ := h.safe.at'
  have hl : LiveE g.σ.store g.s.t := live_of_dec (by rw [hd]; rfl)
  obtain ⟨-, h3, -, -, h32⟩ := live_facts h.rep.1 hl
  have hbn : s.regs.rbx.toBitVec.toNat = g.s.t := by rw [hbx, BitVec.toNat_ofNat]; omega
  obtain ⟨hal, hlo, harea⟩ := h.stk h.rsp (u := 0) (by decide)
  xrun hk
  refine wpS_callA (KView.withEnv W) (y := ⟨y.S, y.B, y.fe, g.x, g.σ, g.φ, y.e, y.lo, y.lim, ⟨⟨g.s.t, g.s.e, 0⟩, b, g.s.A, g.w.nt, 0⟩⟩)
    (F := HwR b g.w ∗ (WFrame ra t ∗ R)) (by xtgt) hinst ?_ h14' h15' h.rbp ⟨?_, rfl, .inr ?_⟩ h.rep (Nat.le_trans h.fuel h.run.top) h.run.slack hlo
    ⟨_, _, T, T', V, hd, hsat, hlv, henv, hgd⟩ h.safe.wf ?_ h.note h.acc h.run.acc harea hal (by first | rfl | exact h.df) ?_ ?_
  · show Mem y R ra t b g ⊢ _
    simp only [ArAt, Mem, HwC, HwR, h.rsp]
    xent
  · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = g.s.t
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hbn]; omega
  · show s.regs.r12.toBitVec = s.regs.rbp.toBitVec + _
    rw [h12, h.rbp]; rfl
  · show s.regs.rsp.toBitVec.toNat ≤ _
    have := hni s.regs.rsp.toBitVec; omega
  · intro s' v A1 nt1 σ1 x1 φ1 hrun hres hrep1 hgeo1 hext1 hφ1 hpk1 hnt1
    replace hrun : wmInstHF2 (lr y.fe) g.s.A g.s.t g.s.e g.σ = .ok ((v, A1), σ1) := hrun
    have hT := (relOK_safe y.fe).zero hlv
    subst hT
    obtain ⟨hbt, hv⟩ := (all_specF2 (bt := placeLo g.s.mode) (relOK_safe y.fe) hlr).2.2.2 _ _ _ _ _ _ hrun _ _ _ h.rep.1.wf h.safe.wf hd hsat henv hgd
    have hlv1 : LiveE σ1.store v := live_of_dec (by rw [hv]; rfl)
    obtain ⟨-, k3, -, -, k32⟩ := live_facts hrep1.1 hlv1
    let g1 : G W := { s := { g.s with A := A1, t := v }, σ := σ1, x := x1, φ := φ1, w := { g.w with nt := nt1 } }
    have hd1 : ∀ q : MachineData, q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → q.df = false →
        q.regs.rbx.toBitVec = BitVec.ofNat 64 v → q.regs.r13 = s.regs.r13 → q.regs.r12 = s.regs.r12 → Did L K C wm n y t b .hand g .handT g1 q := by
      intro q e1 e2 e3 e4 e5 e6 e7 e8
      exact { step := (by
                show ((C y.fe y.e (K y.fe n y.e)).inst g.s.A g.s.t g.s.e >>= fun p => pure (Lab.handT, { g.s with A := p.2, t := p.1 })) g.σ = _
                rw [hC.inst, runBind hrun]; rfl),
              live := hlv1, paid := (by rintro (e | e) <;> cases e), round := (fun e => by cases e), rbp := (by rw [e1]; exact h.rbp),
              rsp := (by rw [e2]; exact h.rsp), df := e5, r14 := (by rw [e3]; exact h.r14), r15 := (by rw [e4]; exact h.r15),
              head := ⟨e6, by rw [e7]; exact h13, by rw [e8]; exact h12⟩,
              hw := { h.hw.relab (l' := .handT) (by decide) (fun e => e) (by decide) (by decide) with nx := fun _ => (h.hw.nx (by decide)).trans (by rw [show g1.s.A.nx = g.s.A.nx from hbt.nx]) }, note := hnt1, rep := hrep1, geom := hgeo1,
              ext := hext1, fuel := hφ1, pads := hpk1 }
    have hrax : (afterCall _ s').regs.rax.toBitVec.toNat = v := hres
    simp only [ArAt]
    xrun hk
    xcut (.lab .handT g1)
    case pre =>
      refine (Did.out keeps falls h (hd1 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)).1
      all_goals first | rfl | exact h.df | skip
      apply BitVec.eq_of_toNat_eq
      show (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat = _
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, show s'.regs.rax.toBitVec.toNat = v from hrax, BitVec.toNat_ofNat]; omega
    case mem =>
      simp only [Mem, HwC, ← h.rsp]
      simp only [HwR] at hm
      xsep hm
    case meas =>
      exact Nat.lt_of_succ_lt (Did.out keeps falls h (hd1 { s with df := false, regs := { s.regs with rbx := ⟨BitVec.ofNat 64 v⟩ } } rfl rfl rfl rfl rfl rfl rfl rfl)).2
  · intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (hend _ _ (ConLecheX86.Prove.Exit.GiveUpAt.trans hg' h.r14 h.r15 Kept.intro) (end_any hm' (by xent))))

omit [XHost] in
private theorem slotAt_ne {b : BitVec 64} {i j : Nat} (hi : i ≤ Area.nSlots) (hj : j ≤ Area.nSlots) (h : i ≠ j) : slotAt b i ≠ slotAt b j := by
  intro e
  unfold slotAt at e
  have h1 := congrArg (fun x => (x - b).toNat) e
  simp only [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Area.off, Area.nSlots] at h1 hi hj
  omega

omit [XHost] in
theorem slotAt_eq {b : BitVec 64} {i j : Nat} (hi : i ≤ Area.nSlots) (hj : j ≤ Area.nSlots) (h : slotAt b i = slotAt b j) : i = j := by
  by_cases e : i = j
  · exact e
  · exact absurd h (slotAt_ne hi hj e)

omit [XHost] in
theorem slotAt_succ_end (b : BitVec 64) (i : Nat) : slotAt b i + 4#64 = slotAt b (i + 1) := by
  unfold slotAt
  rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]
  congr 2

omit [XHost] in
/-- The frame word is small. -/
theorem mode_lt {fe : EnvV} {st : Store} {A : Area} {b mode : Nat} (hA : A.Wf) (h : FrR fe st A b mode) : mode < 2 ^ 32 := by
  cases h with
  | none h => omega
  | frame _ hm =>
    have h1 := hm.hi; have h2 := hA.hi
    simp only [Area.recHi] at h2; omega

omit [XHost] in
/-- The first argument stands for something. -/
theorem args_first {Gd : Nat → ConLeche.Expr → Prop} {Lv : Store → Handle → ConLeche.Expr → ConLeche.Expr → Prop} {st : Store} {A : Area} {lo bt hi sb a : Nat}
    {S : List ConLeche.Expr} (h : ArgsR Gd Lv st A lo bt hi sb a S) (hne : a ≠ sb) : ∃ X, SlotR Gd Lv st A lo bt hi a X := by
  cases h with
  | nil => exact absurd rfl hne
  | cons _ h _ => exact ⟨_, h⟩

omit [XHost] in
theorem give_none {P : WmP} {s : MS} {σ : RState} (h : s.a = s.sb) : rGiveF2 P s σ = .ok (none, σ) := by
  unfold rGiveF2; rw [ite_eq_left h]; rfl

/-- One argument given back. -/
theorem give_run (hC : ForceInst C lr) {s : MS} {σ σ1 σ2 : RState} {x t' : Handle} {A1 : Area} (hne : s.a ≠ s.sb)
    (h1 : wmForceHF2 (lr y.fe) s.A s.a σ = .ok ((x, A1), σ1)) (h2 : M3c.mkAppHF2 s.t x σ1 = .ok (t', σ2)) :
    rGiveF2 (runP K C n y) s σ = .ok (some { s with A := A1, t := t', a := s.a + 1 }, σ2) := by
  unfold rGiveF2
  rw [ite_eq_right hne]
  show ((C y.fe y.e (K y.fe n y.e)).force s.A s.a >>= _) σ = _
  rw [hC.force, runBind h1]
  show (Red.mkAppF2 s.t x >>= _) σ1 = _
  rw [runBind (show Red.mkAppF2 s.t x σ1 = .ok (t', σ2) from h2)]
  rfl

set_option maxHeartbeats 8000000 in
theorem r_stopT {k : Nat} (hk : XInfixAt code_wm_run k) (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) (hend : EndsAt t R post)
    (hC : ForceInst C lr) (hlr : LrOK (LvS y.fe) (lr y.fe)) {ni : Nat} (hforce : (forceC GdS LvS lr (KView.withEnv W) wm ni).Meets 0 (Kraken.Labels.label! "wm_force"))
    (hni : ∀ r : BitVec 64, r.toNat ≤ ni) {nd : Nat} (hnd : nd + 48 ≤ cStackSlack)
    (happ : (mkAppQ (KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "st_mk_app")) (g : G W) :
    (cuts L hs K C wm n y R ra t b M).Region post (.lab .stopT g) := by
  xenter hk
  have h : Facts L hs K C wm n y t b M .stopT g s := hpre
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h.r14]; exact h.run.h14
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h.r15]; exact h.run.h15
  have hbp := h.rbp
  subst hbp
  have hW : WrOK s.regs.rbp.toBitVec 24880 := h.run.acc.1
  obtain ⟨hbx, h13, h12⟩ := id h.head
  obtain ⟨hclo, X, hargs⟩ := h.safe.at'
  have hl : LiveE g.σ.store g.s.t := live_of_clo hclo
  obtain ⟨-, h3, -, -, h32⟩ := live_facts h.rep.1 hl
  have hbn : s.regs.rbx.toBitVec.toNat = g.s.t := by rw [hbx, BitVec.toNat_ofNat]; omega
  obtain ⟨hal, hlo, harea⟩ := h.stk h.rsp (u := 0) (by decide)
  have hsb := h.hw.sb (by decide)
  simp only [Mem, HwC] at hmem ⊢
  have hstay : ∀ (l' : Lab), wmStepF2 L (runP K C n y) .stopT g.s g.σ = .ok ((l', g.s), g.σ) → l' ≠ .ldisp → NoteAt wm l' g.s g.w g.σ.store g.x.kept → (Lab.stopT.looseC → l'.looseC) →
      ∀ q : MachineData, q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → q.df = s.df →
        HeadRegs s.regs.rbp.toBitVec g.σ.store g.x.env (runP K C n y) l' g.s q → Did L K C wm n y t s.regs.rbp.toBitVec .stopT g l' g q := by
    intro l' hst hl' hnl hlc q e1 e2 e3 e4 e5 e6
    exact { step := hst, live := hl, paid := (by rintro (e | e) <;> cases e), round := (fun e => by cases e), rbp := (by rw [e1]),
            rsp := (by rw [e2]; exact h.rsp), df := (by rw [e5]; exact h.df), r14 := (by rw [e3]; exact h.r14), r15 := (by rw [e4]; exact h.r15), head := e6,
            hw := h.hw.relab (by decide) hlc (by decide) hl', note := hnl, rep := h.rep, geom := KGeom.refl _, ext := Store.Ext.refl _,
            fuel := Nat.le_refl _, pads := KPadsKept.refl _ _ }
  have hmo : (BitVec.ofNat 64 g.s.mode).toNat = g.s.mode := by
    rw [BitVec.toNat_ofNat]
    have := mode_lt h.safe.wf h.safe.fr; omega
  xrun hk
  rotate_left
  ·
    rename_i hne0
    have hne : g.s.a ≠ g.s.sb := by
      intro e; rw [h13, hsb, e] at hne0; simp at hne0
    obtain ⟨X0, hslot⟩ := args_first hargs hne
    refine wpS_callA (KView.withEnv W) (y := ⟨y.S, y.B, y.fe, g.x, g.σ, g.φ, y.e, y.lo, y.lim, ⟨g.s.a, s.regs.rbp.toBitVec, g.s.A, g.w.nt, 0⟩⟩)
      (F := HwR s.regs.rbp.toBitVec g.w ∗ (WFrame ra t ∗ R)) (by xtgt) hforce ?_ h14' h15' rfl ?_ h.rep (Nat.le_trans h.fuel h.run.top) h.run.slack hlo
      ⟨_, _, X0, hslot⟩ h.safe.wf ?_ h.note h.acc h.run.acc harea hal (by first | rfl | exact h.df) ?_ ?_
    · simp only [ArAt, HwR, h.rsp]
      xent
    · show s.regs.r13.toBitVec = s.regs.rbp.toBitVec + _
      rw [h13]; rfl
    · show s.regs.rsp.toBitVec.toNat ≤ _
      have := hni s.regs.rsp.toBitVec; omega
    · intro s' x A1 nt1 σ1 x1 φ1 hrun hres hrep1 hgeo1 hext1 hφ1 hpk1 hnt1
      replace hrun : wmForceHF2 (lr y.fe) g.s.A g.s.a g.σ = .ok ((x, A1), σ1) := hrun
      obtain ⟨hbt, hv, -, -⟩ := (all_specF2 (relOK_safe y.fe) hlr).1 _ _ _ _ _ hrun _ _ h.rep.1.wf h.safe.wf hslot
      have hlx : LiveE σ1.store x := live_of_dec (by rw [hv]; rfl)
      obtain ⟨-, k3, -, -, k32⟩ := live_facts hrep1.1 hlx
      have hrax : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = x := hres
      have hlt1 : LiveE σ1.store g.s.t := hl.ext hext1
      simp only [ArAt]
      xrun hk
      refine wpS_callQ (KView.withEnv W) (F := ?F2) (by xtgt) happ (⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim, ⟨g.s.t, x⟩⟩ : KArgs (KView.withEnv W) ConLecheX86.Prove.F7.HH)
        ?hmem ?h14 ?h15 ?hregs trivial ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
      case hmem => simp only [KAt]; xent
      case h14 => exact h14'
      case h15 => exact h15'
      case hregs =>
        refine ⟨?_, ?_, hlt1, hlx⟩
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = g.s.t
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hbn]; omega
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat = x
          rw [BitVec.toNat_setWidth, hrax]; omega
      case hrep => exact hrep1
      case hn => exact Nat.le_trans (Nat.le_trans hφ1 h.fuel) h.run.top
      case htop => exact Nat.le_trans (Nat.le_trans hφ1 h.fuel) h.run.top
      case hlo => exact h.run.slack
      case hneed => exact (h.stk h.rsp hnd).2.1
      case hacc => exact KAcc.of_geom h.acc hgeo1
      case hxacc => trivial
      case harea => exact harea
      case hal => exact hal
      case hdf => first | rfl | exact h.df
      case hend =>
        intro ra' a' s1 hg' hm'
        exact Runs.done (Or.inl (hend _ _ (ConLecheX86.Prove.Exit.GiveUpAt.trans hg' h.r14 h.r15 Kept.intro) (end_any hm' (by xent))))
      case hret =>
        intro s1 v σ2 x2 φ2 hrun2 hres2 hrep2 hgeo2 hext2 hφ2 hpk2 hkp
        obtain ⟨hr2, hlv2⟩ : s1.regs.rax.toBitVec.toNat = v ∧ LiveE σ2.store v := hres2
        obtain ⟨-, j3, -, -, j32⟩ := live_facts hrep2.1 hlv2
        let g1 : G W := { s := { g.s with A := A1, t := v, a := g.s.a + 1 }, σ := σ2, x := x2, φ := φ2, w := { g.w with nt := nt1 } }
        have hd1 : ∀ q : MachineData, q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → q.df = false →
            q.regs.rbx.toBitVec = BitVec.ofNat 64 v → q.regs.r13.toBitVec = s.regs.r13.toBitVec + 4#64 → q.regs.r12 = s.regs.r12 →
            Did L K C wm n y t s.regs.rbp.toBitVec .stopT g .stopT g1 q := by
          intro q e1 e2 e3 e4 e5 e6 e7 e8
          exact { step := (by
                    show (rGiveF2 (runP K C n y) g.s >>= _) g.σ = _
                    rw [runBind (give_run hC hne hrun hrun2)]; rfl),
                  live := hlv2, paid := (by rintro (e | e) <;> cases e), round := (fun e => by cases e), rbp := (by rw [e1]),
                  rsp := (by rw [e2]; exact h.rsp), df := e5, r14 := (by rw [e3]; exact h.r14), r15 := (by rw [e4]; exact h.r15),
                  head := ⟨e6, by rw [e7, h13]; exact slotAt_succ_end _ _, by rw [e8]; exact h12⟩,
                  hw := { h.hw.relab (l' := .stopT) (by decide) (fun e => e) (by decide) (by decide) with
                          nx := fun _ => (h.hw.nx (by decide)).trans (by rw [show g1.s.A.nx = g.s.A.nx from hbt.nx]) },
                  note := hnt1.step (fun _ _ _ => rfl) (congrArg wm.gen hkp) (congrArg wm.walk hkp) hrep1.1.wf2 hrep2.1.wf2 hext2,
                  rep := hrep2, geom := KGeom.trans hgeo1 hgeo2, ext := hext1.trans hext2, fuel := Nat.le_trans hφ2 hφ1, pads := KPadsKept.trans hext1 hext2 hpk1 hpk2 }
        simp only [KAt]
        xrun hk
        xcut (.lab .stopT g1)
        case pre =>
          refine (Did.out keeps falls h (hd1 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)).1
          all_goals first | rfl | exact h.df | skip
          apply BitVec.eq_of_toNat_eq
          show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = _
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hr2, BitVec.toNat_ofNat]; omega
        case mem =>
          simp only [Mem, HwC, ← h.rsp]
          simp only [HwR] at hm
          xsep hm
        case meas =>
          exact Nat.lt_of_succ_lt (Did.out keeps falls h (hd1 { s with df := false, regs := { s.regs with rbx := ⟨BitVec.ofNat 64 v⟩, r13 := ⟨s.regs.r13.toBitVec + 4#64⟩ } }
            rfl rfl rfl rfl rfl rfl rfl rfl)).2
    · intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (hend _ _ (ConLecheX86.Prove.Exit.GiveUpAt.trans hg' h.r14 h.r15 Kept.intro) (end_any hm' (by xent))))
  rotate_right
  ·
    rename_i he hmd
    have ha := slotAt_eq (Nat.le_trans h.safe.a h.safe.sb) h.safe.sb (h13.symm.trans (he.trans hsb))
    have hm1 : 1 < g.s.mode := by
      rw [h.hw.mode, BitVec.ult] at hmd
      have := of_decide_eq_true hmd; rw [hmo] at this; exact this
    have hd := hstay .frStop (by
      show (rGiveF2 (runP K C n y) g.s >>= _) g.σ = _
      rw [runBind (give_none (P := runP K C n y) ha)]
      show (if 1 < g.s.mode then pure (Lab.frStop, g.s) else pure (Lab.ret false, g.s) : RM Next) g.σ = _
      rw [ite_eq_left hm1]; rfl) (by decide) trivial (fun e => e.elim)
    xcut (.lab .frStop g)
    case pre => exact (Did.out keeps falls h (hd _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by exact ⟨hbx, h12⟩))).1
    case mem => simp only [Mem, HwC]; xsep hm
    case meas => exact Nat.lt_of_succ_lt (Did.out keeps falls h (hd s rfl rfl rfl rfl rfl ⟨hbx, h12⟩)).2
  ·
    rename_i he hmd _
    have ha := slotAt_eq (Nat.le_trans h.safe.a h.safe.sb) h.safe.sb (h13.symm.trans (he.trans hsb))
    have hm1 : ¬ 1 < g.s.mode := by
      intro hlt
      rw [h.hw.mode, BitVec.ult] at hmd
      have := of_decide_eq_false hmd; rw [hmo] at this; exact this hlt
    have hd := hstay (.ret false) (by
      show (rGiveF2 (runP K C n y) g.s >>= _) g.σ = _
      rw [runBind (give_none (P := runP K C n y) ha)]
      show (if 1 < g.s.mode then pure (Lab.frStop, g.s) else pure (Lab.ret false, g.s) : RM Next) g.σ = _
      rw [ite_eq_right hm1]; rfl) (by decide) trivial (fun _ => trivial)
    have hax : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec) = BitVec.ofNat 64 g.s.t := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hbn, BitVec.toNat_ofNat]; omega
    xcut (.lab (.ret false) g)
    case pre => exact (Did.out keeps falls h (hd _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by exact ⟨hax, rfl⟩))).1
    case mem => simp only [Mem, HwC]; xsep hm
    case meas =>
      exact Nat.lt_of_succ_lt (Did.out keeps falls h (hd { s with regs := { s.regs with rax := ⟨BitVec.ofNat 64 g.s.t⟩, rdx := ⟨0#64⟩ } } rfl rfl rfl rfl rfl ⟨rfl, rfl⟩)).2

set_option maxHeartbeats 8000000 in
theorem r_handT {k : Nat} (hk : XInfixAt code_wm_run k) (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) (hend : EndsAt t R post)
    (hC : ForceInst C lr) (hlr : LrOK (LvS y.fe) (lr y.fe)) {ni : Nat} (hforce : (forceC GdS LvS lr (KView.withEnv W) wm ni).Meets 0 (Kraken.Labels.label! "wm_force"))
    (hni : ∀ r : BitVec 64, r.toNat ≤ ni) {nd : Nat} (hnd : nd + 48 ≤ cStackSlack)
    (happ : (mkAppQ (KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hwc : (whnfCoreC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf_core")) (g : G W) :
    (cuts L hs K C wm n y R ra t b M).Region post (.lab .handT g) := by
  xenter hk
  have h : Facts L hs K C wm n y t b M .handT g s := hpre
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h.r14]; exact h.run.h14
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h.r15]; exact h.run.h15
  have hbp := h.rbp
  subst hbp
  have hW : WrOK s.regs.rbp.toBitVec 24880 := h.run.acc.1
  obtain ⟨hbx, h13, h12⟩ := id h.head
  obtain ⟨hdec, X, hargs⟩ := h.safe.at'
  have hl : LiveE g.σ.store g.s.t := live_of_dec hdec
  obtain ⟨-, h3, -, -, h32⟩ := live_facts h.rep.1 hl
  have hbn : s.regs.rbx.toBitVec.toNat = g.s.t := by rw [hbx, BitVec.toNat_ofNat]; omega
  obtain ⟨hal, hlo, harea⟩ := h.stk h.rsp (u := 0) (by decide)
  have hsb := h.hw.sb (by decide)
  simp only [Mem, HwC] at hmem ⊢
  have hstay : ∀ (l' : Lab), wmStepF2 L (runP K C n y) .handT g.s g.σ = .ok ((l', g.s), g.σ) → l' ≠ .ldisp → NoteAt wm l' g.s g.w g.σ.store g.x.kept → (Lab.handT.looseC → l'.looseC) →
      ∀ q : MachineData, q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → q.df = s.df →
        HeadRegs s.regs.rbp.toBitVec g.σ.store g.x.env (runP K C n y) l' g.s q → Did L K C wm n y t s.regs.rbp.toBitVec .handT g l' g q := by
    intro l' hst hl' hnl hlc q e1 e2 e3 e4 e5 e6
    exact { step := hst, live := hl, paid := (by rintro (e | e) <;> cases e), round := (fun e => by cases e), rbp := (by rw [e1]),
            rsp := (by rw [e2]; exact h.rsp), df := (by rw [e5]; exact h.df), r14 := (by rw [e3]; exact h.r14), r15 := (by rw [e4]; exact h.r15), head := e6,
            hw := h.hw.relab (by decide) hlc (by decide) hl', note := hnl, rep := h.rep, geom := KGeom.refl _, ext := Store.Ext.refl _,
            fuel := Nat.le_refl _, pads := KPadsKept.refl _ _ }
  have hmo : (BitVec.ofNat 64 g.s.mode).toNat = g.s.mode := by
    rw [BitVec.toNat_ofNat]
    have := mode_lt h.safe.wf h.safe.fr; omega
  xrun hk
  ·
    rename_i he hm0 hmd
    have ha := slotAt_eq (Nat.le_trans h.safe.a h.safe.sb) h.safe.sb (h13.symm.trans (he.trans hsb))
    have hm1 : 1 < g.s.mode := by
      rw [h.hw.mode, BitVec.ult] at hmd
      have := of_decide_eq_true hmd; rw [hmo] at this; exact this
    have hd := hstay .frHand (by
      show (rGiveF2 (runP K C n y) g.s >>= _) g.σ = _
      rw [runBind (give_none (P := runP K C n y) ha)]
      dsimp only
      rw [ite_eq_right (show ¬ g.s.mode = 1 by omega), ite_eq_right (show ¬ g.s.mode = 0 by omega)]; rfl) (by decide) trivial (fun _ => trivial)
    xcut (.lab .frHand g)
    case pre => exact (Did.out keeps falls h (hd _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by exact ⟨hbx, h12⟩))).1
    case mem => simp only [Mem, HwC]; xsep hm
    case meas => exact Nat.lt_of_succ_lt (Did.out keeps falls h (hd s rfl rfl rfl rfl rfl ⟨hbx, h12⟩)).2
  ·
    rename_i he hm0 hmd
    have ha := slotAt_eq (Nat.le_trans h.safe.a h.safe.sb) h.safe.sb (h13.symm.trans (he.trans hsb))
    have hm1 : g.s.mode = 0 := by
      have k1 : ¬ 1 < g.s.mode := by
        intro hlt
        rw [h.hw.mode, BitVec.ult] at hmd
        have := of_decide_eq_false hmd; rw [hmo] at this; exact this hlt
      have k2 : g.s.mode ≠ 1 := by
        intro e; rw [h.hw.mode, e] at hm0; simp at hm0
      omega
    have hd := hstay .old (by
      show (rGiveF2 (runP K C n y) g.s >>= _) g.σ = _
      rw [runBind (give_none (P := runP K C n y) ha)]
      dsimp only
      rw [ite_eq_right (show ¬ g.s.mode = 1 by omega), ite_eq_left hm1]; rfl) (by decide) trivial (fun _ => trivial)
    xcut (.lab .old g)
    case pre => exact (Did.out keeps falls h (hd _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by exact hbx))).1
    case mem => simp only [Mem, HwC]; xsep hm
    case meas => exact Nat.lt_of_succ_lt (Did.out keeps falls h (hd s rfl rfl rfl rfl rfl hbx)).2

  ·
    rename_i hne0
    have hne : g.s.a ≠ g.s.sb := by
      intro e; rw [h13, hsb, e] at hne0; simp at hne0
    obtain ⟨X0, hslot⟩ := args_first hargs hne
    refine wpS_callA (KView.withEnv W) (y := ⟨y.S, y.B, y.fe, g.x, g.σ, g.φ, y.e, y.lo, y.lim, ⟨g.s.a, s.regs.rbp.toBitVec, g.s.A, g.w.nt, 0⟩⟩)
      (F := HwR s.regs.rbp.toBitVec g.w ∗ (WFrame ra t ∗ R)) (by xtgt) hforce ?_ h14' h15' rfl ?_ h.rep (Nat.le_trans h.fuel h.run.top) h.run.slack hlo
      ⟨_, _, X0, hslot⟩ h.safe.wf ?_ h.note h.acc h.run.acc harea hal (by first | rfl | exact h.df) ?_ ?_
    · simp only [ArAt, HwR, h.rsp]
      xent
    · show s.regs.r13.toBitVec = s.regs.rbp.toBitVec + _
      rw [h13]; rfl
    · show s.regs.rsp.toBitVec.toNat ≤ _
      have := hni s.regs.rsp.toBitVec; omega
    · intro s' x A1 nt1 σ1 x1 φ1 hrun hres hrep1 hgeo1 hext1 hφ1 hpk1 hnt1
      replace hrun : wmForceHF2 (lr y.fe) g.s.A g.s.a g.σ = .ok ((x, A1), σ1) := hrun
      obtain ⟨hbt, hv, -, -⟩ := (all_specF2 (relOK_safe y.fe) hlr).1 _ _ _ _ _ hrun _ _ h.rep.1.wf h.safe.wf hslot
      have hlx : LiveE σ1.store x := live_of_dec (by rw [hv]; rfl)
      obtain ⟨-, k3, -, -, k32⟩ := live_facts hrep1.1 hlx
      have hrax : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = x := hres
      have hlt1 : LiveE σ1.store g.s.t := hl.ext hext1
      simp only [ArAt]
      xrun hk
      refine wpS_callQ (KView.withEnv W) (F := ?F2) (by xtgt) happ (⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim, ⟨g.s.t, x⟩⟩ : KArgs (KView.withEnv W) ConLecheX86.Prove.F7.HH)
        ?hmem ?h14 ?h15 ?hregs trivial ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
      case hmem => simp only [KAt]; xent
      case h14 => exact h14'
      case h15 => exact h15'
      case hregs =>
        refine ⟨?_, ?_, hlt1, hlx⟩
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = g.s.t
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hbn]; omega
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat = x
          rw [BitVec.toNat_setWidth, hrax]; omega
      case hrep => exact hrep1
      case hn => exact Nat.le_trans (Nat.le_trans hφ1 h.fuel) h.run.top
      case htop => exact Nat.le_trans (Nat.le_trans hφ1 h.fuel) h.run.top
      case hlo => exact h.run.slack
      case hneed => exact (h.stk h.rsp hnd).2.1
      case hacc => exact KAcc.of_geom h.acc hgeo1
      case hxacc => trivial
      case harea => exact harea
      case hal => exact hal
      case hdf => first | rfl | exact h.df
      case hend =>
        intro ra' a' s1 hg' hm'
        exact Runs.done (Or.inl (hend _ _ (ConLecheX86.Prove.Exit.GiveUpAt.trans hg' h.r14 h.r15 Kept.intro) (end_any hm' (by xent))))
      case hret =>
        intro s1 v σ2 x2 φ2 hrun2 hres2 hrep2 hgeo2 hext2 hφ2 hpk2 hkp
        obtain ⟨hr2, hlv2⟩ : s1.regs.rax.toBitVec.toNat = v ∧ LiveE σ2.store v := hres2
        obtain ⟨-, j3, -, -, j32⟩ := live_facts hrep2.1 hlv2
        let g1 : G W := { s := { g.s with A := A1, t := v, a := g.s.a + 1 }, σ := σ2, x := x2, φ := φ2, w := { g.w with nt := nt1 } }
        have hd1 : ∀ q : MachineData, q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → q.df = false →
            q.regs.rbx.toBitVec = BitVec.ofNat 64 v → q.regs.r13.toBitVec = s.regs.r13.toBitVec + 4#64 → q.regs.r12 = s.regs.r12 →
            Did L K C wm n y t s.regs.rbp.toBitVec .handT g .handT g1 q := by
          intro q e1 e2 e3 e4 e5 e6 e7 e8
          exact { step := (by
                    show (rGiveF2 (runP K C n y) g.s >>= _) g.σ = _
                    rw [runBind (give_run hC hne hrun hrun2)]; rfl),
                  live := hlv2, paid := (by rintro (e | e) <;> cases e), round := (fun e => by cases e), rbp := (by rw [e1]),
                  rsp := (by rw [e2]; exact h.rsp), df := e5, r14 := (by rw [e3]; exact h.r14), r15 := (by rw [e4]; exact h.r15),
                  head := ⟨e6, by rw [e7, h13]; exact slotAt_succ_end _ _, by rw [e8]; exact h12⟩,
                  hw := { h.hw.relab (l' := .handT) (by decide) (fun e => e) (by decide) (by decide) with
                          nx := fun _ => (h.hw.nx (by decide)).trans (by rw [show g1.s.A.nx = g.s.A.nx from hbt.nx]) },
                  note := hnt1.step (fun _ _ _ => rfl) (congrArg wm.gen hkp) (congrArg wm.walk hkp) hrep1.1.wf2 hrep2.1.wf2 hext2,
                  rep := hrep2, geom := KGeom.trans hgeo1 hgeo2, ext := hext1.trans hext2, fuel := Nat.le_trans hφ2 hφ1, pads := KPadsKept.trans hext1 hext2 hpk1 hpk2 }
        simp only [KAt]
        xrun hk
        xcut (.lab .handT g1)
        case pre =>
          refine (Did.out keeps falls h (hd1 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)).1
          all_goals first | rfl | exact h.df | skip
          apply BitVec.eq_of_toNat_eq
          show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = _
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hr2, BitVec.toNat_ofNat]; omega
        case mem =>
          simp only [Mem, HwC, ← h.rsp]
          simp only [HwR] at hm
          xsep hm
        case meas =>
          exact Nat.lt_of_succ_lt (Did.out keeps falls h (hd1 { s with df := false, regs := { s.regs with rbx := ⟨BitVec.ofNat 64 v⟩, r13 := ⟨s.regs.r13.toBitVec + 4#64⟩ } }
            rfl rfl rfl rfl rfl rfl rfl rfl)).2
    · intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (hend _ _ (ConLecheX86.Prove.Exit.GiveUpAt.trans hg' h.r14 h.r15 Kept.intro) (end_any hm' (by xent))))
  ·
    rename_i he hmd
    have ha := slotAt_eq (Nat.le_trans h.safe.a h.safe.sb) h.safe.sb (h13.symm.trans (he.trans hsb))
    have hm1 : g.s.mode = 1 := by
      rw [h.hw.mode] at hmd
      have := congrArg BitVec.toNat hmd; rw [hmo] at this; exact this
    xcallK hwc with (⟨y.S, y.B, y.fe, g.x, g.σ, g.φ, y.e, y.lo, y.lim, ⟨g.s.t, true, y.a.d⟩⟩ : KArgs (KView.withEnv W) ConLecheX86.Prove.F7.HFD) (frame := F3)
    case hmem => simp only [KAt, ← h.rsp]; xent
    case h14 => exact h14'
    case h15 => exact h15'
    case hregs =>
      refine ⟨?_, rfl, ?_, hl⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = g.s.t
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hbn]; omega
      · show g.w.d.toNat = y.a.d
        rw [h.hw.d, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h.run.d
    case hrep => exact h.rep
    case hn => exact h.le_n (by decide)
    case htop => exact Nat.le_trans h.fuel h.run.top
    case hlo => exact h.run.slack
    case hneed => exact hlo
    case hacc => exact h.acc
    case hxacc => trivial
    case harea => exact harea
    case hal => exact hal
    case hdf => first | rfl | exact h.df
    case hend =>
      intro ra' a' s1 hg' hm'
      exact Runs.done (Or.inl (hend _ _ (ConLecheX86.Prove.Exit.GiveUpAt.trans hg' h.r14 h.r15 Kept.intro) (end_any hm' (by xent))))
    case hret =>
      intro s1 v σ2 x2 φ2 hrun2 hres2 hrep2 hgeo2 hext2 hφ2 hpk2
      obtain ⟨hr2, hlv2⟩ : s1.regs.rax.toBitVec.toNat = v ∧ LiveE σ2.store v := hres2
      obtain ⟨-, j3, -, -, j32⟩ := live_facts hrep2.1 hlv2
      let g1 : G W := { s := { g.s with t := v }, σ := σ2, x := x2, φ := φ2, w := g.w }
      have hd1 : ∀ q : MachineData, q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → q.df = false →
          q.regs.rax.toBitVec = BitVec.ofNat 64 v → q.regs.rdx.toBitVec = 0#64 → Did L K C wm n y t s.regs.rbp.toBitVec .handT g (.ret false) g1 q := by
        intro q e1 e2 e3 e4 e5 e6 e7
        exact { step := (by
                  show (rGiveF2 (runP K C n y) g.s >>= _) g.σ = _
                  rw [runBind (give_none (P := runP K C n y) ha)]
                  dsimp only
                  rw [ite_eq_left hm1]
                  show ((K y.fe n y.e).whnfCore true y.a.d g.s.t >>= _) g.σ = _
                  rw [runBind hrun2]; rfl),
                live := hlv2, paid := (by rintro (e | e) <;> cases e), round := (fun e => by cases e), rbp := (by rw [e1]),
                rsp := (by rw [e2]; exact h.rsp), df := e5, r14 := (by rw [e3]; exact h.r14), r15 := (by rw [e4]; exact h.r15),
                head := ⟨e6, e7⟩,
                hw := { h.hw.relab (l' := .ret false) (by decide) (fun e => e) (by decide) (by decide) with },
                note := trivial, rep := hrep2, geom := hgeo2, ext := hext2, fuel := hφ2, pads := hpk2 }
      simp only [KAt]
      xrun hk
      have hr3 : s1.regs.rax.toBitVec.toNat = v := hr2
      xcut (.lab (.ret false) g1)
      case pre =>
        refine (Did.out keeps falls h (hd1 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)).1
        all_goals first | rfl | exact h.df | skip
        apply BitVec.eq_of_toNat_eq
        dsimp only
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, afterCall, hr3]
        omega
      case mem =>
        simp only [Mem, HwC, ← h.rsp]
        xsep hm
      case meas =>
        exact Nat.lt_of_succ_lt (Did.out keeps falls h (hd1 { s with df := false, regs := { s.regs with rax := ⟨BitVec.ofNat 64 v⟩, rdx := ⟨0#64⟩ } }
          rfl rfl rfl rfl rfl rfl rfl)).2

end

end ConLecheX86.F2.Prove.Head
