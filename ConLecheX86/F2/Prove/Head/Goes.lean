import ConLecheX86.F2.Prove.Head.RPkAns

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

variable [XHost] (L : Lim2) {W : KView} (hs : W.Stk) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns) (wm : WMem (KView.withEnv W))

def Goes (n : Nat) (y : KArgs (KView.withEnv W) RunA) (M : Except Stop ((Handle × Bool) × RState)) (g : G W) (n₀ : Nat)
    (stp : Except Stop (Next × RState)) : Prop :=
  ∀ {l' : Lab} {s' : MS} {σ' : RState} {φ' : Nat}, stp = .ok ((l', s'), σ') → g.σ.store.Ext σ'.store → σ'.store.WF → LiveE σ'.store s'.t → φ' ≤ g.φ →
    RunIs L (runP K C n y) M l' s' σ' ∧ Safe (runP K C n y) σ'.store l' s' ∧ φ' ≤ 2 * s'.n ∧ g.φ ≤ y.a.m ∧ wmMeas σ'.store φ' l' s' < n₀

/-- `Way` for any step. -/
structure WayG (y : KArgs (KView.withEnv W) RunA) (t : MachineData) (b : BitVec 64) (stp : Except Stop (Next × RState)) (g : G W)
    (run : RM Next) (g' : G W) (q : MachineData) : Prop where
  step : stp = run g'.σ
  rbp : q.regs.rbp.toBitVec = b
  rsp : q.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64
  df : q.df = false
  r14 : q.regs.r14 = t.regs.r14
  r15 : q.regs.r15 = t.regs.r15
  rep : KRep (KView.withEnv W) y.fe g'.x g'.σ
  geom : KGeom (KView.withEnv W) g.x g'.x
  ext : g.σ.store.Ext g'.σ.store
  fuel : g'.φ ≤ g.φ
  pads : KPadsKept g.σ.store g'.σ.store g.x.img g'.x.img

/-- `Did` for any step. -/
structure DidG (n : Nat) (y : KArgs (KView.withEnv W) RunA) (t : MachineData) (b : BitVec 64) (stp : Except Stop (Next × RState)) (g : G W) (l' : Lab)
    (g' : G W) (q : MachineData) : Prop where
  step : stp = .ok ((l', g'.s), g'.σ)
  live : LiveE g'.σ.store g'.s.t
  rbp : q.regs.rbp.toBitVec = b
  rsp : q.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64
  df : q.df = false
  r14 : q.regs.r14 = t.regs.r14
  r15 : q.regs.r15 = t.regs.r15
  head : HeadRegs b g'.σ.store g'.x.env (runP K C n y) l' g'.s q
  hw : HwOK (runP K C n y) b l' g'.s g'.w
  note : NoteAt wm l' g'.s g'.w g'.σ.store g'.x.kept
  rep : KRep (KView.withEnv W) y.fe g'.x g'.σ
  geom : KGeom (KView.withEnv W) g.x g'.x
  ext : g.σ.store.Ext g'.σ.store
  fuel : g'.φ ≤ g.φ
  pads : KPadsKept g.σ.store g'.σ.store g.x.img g'.x.img

variable {L hs K C wm}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

/-- The step of `wmStep` pays what a step owes. -/
theorem Facts.goes (hkp : StepKeeps L (runP K C n y)) (hf : StepFalls L (runP K C n y)) {l : Lab} {g : G W} {q₀ : MachineData}
    (h : Facts L hs K C wm n y t b M l g q₀) {n₀ : Nat} (hm : wmMeas g.σ.store g.φ l g.s ≤ n₀ + 1) (hl : l ≠ .round ∧ l ≠ .old) :
    Goes L K C n y M g n₀ (wmStepF2 L (runP K C n y) l g.s g.σ) := by
  intro l' s' σ' φ' h1 h2 h3 h4 h5
  have h6 := hf h.safe h.rep.1.wf (tabOK_of_rep h.rep) h1 h2 h3 h4 h5 (fun e => e.elim (fun e => absurd e hl.1) (fun e => absurd e hl.2))
  have h7 := units_stepF2 L h1
  have h8 := h.units
  refine ⟨h.eq.step hkp h.safe h.rep.1.wf (tabOK_of_rep h.rep) h1 h2 h3 h4,
    hkp.safe h.safe h.rep.1.wf (tabOK_of_rep h.rep) h1 h2 h3 h4, ?_, h.le_m hl.1, by omega⟩
  have : l.cost = 0 := by cases l <;> first | rfl | exact absurd rfl hl.1 | exact absurd rfl hl.2
  omega

theorem FWay.g {l : Lab} {g g' : G W} {run : RM Next} {q : MachineData} (h : FWay L K C n y t b l g run g' q) :
    WayG y t b (wmStepF2 L (runP K C n y) l g.s g.σ) g run g' q := ⟨h.step, h.rbp, h.rsp, h.df, h.r14, h.r15, h.rep, h.geom, h.ext, h.fuel, h.pads⟩

theorem WayG.regs {l : Lab} {g g' : G W} {q₀ q : MachineData} {run : RM Next} {stp : Except Stop (Next × RState)} (h : Facts L hs K C wm n y t b M l g q₀)
    (hw : WayG y t b stp g run g' q) :
    q.regs.r14.toBitVec = y.S ∧ q.regs.r15.toBitVec = y.B ∧ RdOK q.regs.r15.toBitVec (4 * g'.x.img.us.length) ∧ WrOK q.regs.r14.toBitVec 4096 ∧
      WrOK q.regs.rbp.toBitVec 24880 ∧ q.regs.rbp.toBitVec.toNat + 24880 < 2 ^ 64 := by
  have h14 : q.regs.r14.toBitVec = y.S := by rw [hw.r14]; exact h.run.h14
  have h15 : q.regs.r15.toBitVec = y.B := by rw [hw.r15]; exact h.run.h15
  have hacc := KAcc.of_geom h.acc hw.geom
  refine ⟨h14, h15, h15 ▸ hacc.1.2.1, h14 ▸ hacc.1.1, ?_, ?_⟩
  · rw [hw.rbp]; exact h.run.acc.1
  · rw [hw.rbp]; exact h.run.acc.2

theorem WayG.did {stp : Except Stop (Next × RState)} {g g' : G W} {run : RM Next} {q q' : MachineData} (h : WayG y t b stp g run g' q) {l' : Lab} {s' : MS} {w' : HW}
    (hrun : run g'.σ = .ok ((l', s'), g'.σ)) (hlive : LiveE g'.σ.store s'.t)
    (hbp : q'.regs.rbp = q.regs.rbp) (hsp : q'.regs.rsp = q.regs.rsp) (hdf : q'.df = false) (h14 : q'.regs.r14 = q.regs.r14) (h15 : q'.regs.r15 = q.regs.r15)
    (hhead : HeadRegs b g'.σ.store g'.x.env (runP K C n y) l' s' q') (hhw : HwOK (runP K C n y) b l' s' w')
    (hnote : NoteAt wm l' s' w' g'.σ.store g'.x.kept) :
    DidG K C wm n y t b stp g l' { g' with s := s', w := w' } q' :=
  ⟨h.step.trans hrun, hlive, by rw [hbp]; exact h.rbp, by rw [hsp]; exact h.rsp, hdf, by rw [h14]; exact h.r14, by rw [h15]; exact h.r15, hhead, hhw, hnote,
    h.rep, h.geom, h.ext, h.fuel, h.pads⟩

theorem WayG.next {stp : Except Stop (Next × RState)} {g g' : G W} {run run' : RM Next} {q q' : MachineData} (h : WayG y t b stp g run g' q) {s' : MS} {w' : HW}
    (hrun : run g'.σ = run' g'.σ) (hr : q'.regs.rbp = q.regs.rbp ∧ q'.regs.rsp = q.regs.rsp ∧ q'.df = false ∧ q'.regs.r14 = q.regs.r14 ∧
      q'.regs.r15 = q.regs.r15) : WayG y t b stp g run' { g' with s := s', w := w' } q' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  exact ⟨h.step.trans hrun, by rw [h1]; exact h.rbp, by rw [h2]; exact h.rsp, h3, by rw [h4]; exact h.r14, by rw [h5]; exact h.r15, h.rep, h.geom, h.ext, h.fuel, h.pads⟩

/-- Behind a callee. -/
theorem WayG.after {α : Type} {stp : Except Stop (Next × RState)} {g g' : G W} {x : RM α} {f : α → RM Next} {q q' : MachineData}
    (h : WayG y t b stp g (x >>= f) g' q) {v : α}
    {σ' : RState} {x' : KImg (KView.withEnv W)} {φ' : Nat} (hx : x g'.σ = .ok (v, σ')) (hrep : KRep (KView.withEnv W) y.fe x' σ')
    (hgeo : KGeom (KView.withEnv W) g'.x x') (hext : g'.σ.store.Ext σ'.store) (hφ : φ' ≤ g'.φ) (hpads : KPadsKept g'.σ.store σ'.store g'.x.img x'.img)
    (s' : MS) (w' : HW) (hr : q'.regs.rbp = q.regs.rbp ∧ q'.regs.rsp = q.regs.rsp ∧ q'.df = false ∧ q'.regs.r14 = q.regs.r14 ∧ q'.regs.r15 = q.regs.r15) :
    WayG y t b stp g (f v) ⟨s', σ', x', φ', w'⟩ q' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  exact ⟨h.step.trans (runBind hx), by rw [h1]; exact h.rbp, by rw [h2]; exact h.rsp, h3, by rw [h4]; exact h.r14, by rw [h5]; exact h.r15, hrep,
    KGeom.trans h.geom hgeo, h.ext.trans hext, Nat.le_trans hφ h.fuel, KPadsKept.trans h.ext hext h.pads hpads⟩

/-- **An exit to a label**, for any step. -/
theorem exit_go {post : MachineState → Prop} {n₀ : Nat} {l : Lab} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀)
    {stp : Except Stop (Next × RState)} (hgo : Goes L K C n y M g n₀ stp) (l' : Lab) {lb : String} (hl : labS l' = lb) {q : MachineData} {A : DataMem → Prop}
    (hd : ∀ m, A m → ∃ g', DidG K C wm n y t b stp g l' g' { q with dmem := m } ∧ SepProp.Satisfies (Mem y R ra t b g') m) :
    ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) (Kraken.Labels.label! lb) q A := by
  intro m hmm
  obtain ⟨g', h1, h2⟩ := hd m hmm
  obtain ⟨e1, e2, e3, e4, e5⟩ := hgo h1.step h1.ext h1.rep.1.wf h1.live h1.fuel
  have hF : Facts L hs K C wm n y t b M l' g' { q with dmem := m } :=
    { run := h.run, rbp := h1.rbp, rsp := h1.rsp, df := h1.df, kept := Kept.intro, r14 := h1.r14, r15 := h1.r15, head := h1.head, hw := h1.hw, rep := h1.rep
      geom := KGeom.trans h.geom h1.geom, ext := h.ext.trans h1.ext, fuel := Nat.le_trans h1.fuel h.fuel
      rank := by have := Nat.le_trans h1.fuel e4; split <;> omega
      mn := h.mn, units := e3, pads := KPadsKept.trans h.ext h1.ext h.pads h1.pads, acc := KAcc.of_geom h.acc h1.geom, safe := e2, note := h1.note, eq := e1 }
  exact Runs.done (Or.inr ⟨.lab l' g', by simp only [Cuts.addr, cuts_lab, hl], ⟨hF, mem_lab L hs K C wm l' e2.wf.hp e2.wf.rc h2⟩, e5⟩)

set_option maxHeartbeats 3200000 in
/-- **`wm_run__enter`**, for any step. -/
theorem enter_go {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {post : MachineState → Prop} {l : Lab} {g : G W} {q₀ : MachineData}
    (h : Facts L hs K C wm n y t b M l g q₀) {n₀ : Nat} {stp : Except Stop (Next × RState)} (hgo : Goes L K C n y M g n₀ stp) (g' : G W) (q : MachineData)
    (hw : WayG y t b stp g (rEnter g'.s) g' q) (hv : LiveE g'.σ.store g'.s.t) (hhd : HdR b g'.s q)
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
    refine exit_go h hgo .disp rfl (fun m hm' => ⟨g', ?_, ?_⟩)
    · refine hw.did (s' := g'.s) (w' := g'.w) ?_ hv rfl rfl hw.df rfl rfl ⟨hbx, h13, h12, trivial⟩
        (hhw.to (by simp) (by simp [Lab.looseC]) (by simp) (by simp) ⟨rfl, rfl, rfl, rfl, rfl⟩) (noteAt_zero hnt)
      show (lbrM _ >>= _) _ = _
      rw [runBind (lbrM_ok _ _), ite_eq_left hz']; rfl
    · simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC]
      rw [← h15]; exact hm'
  case h.hf =>
    rename_i hz
    have hz' : g'.σ.store.lbr g'.s.t ≠ 0 := lbr_ne_zero16 hw.rep.1 hvv (by rw [← hbn]; exact hz)
    refine exit_go h hgo .handT rfl (fun m hm' => ⟨g', ?_, ?_⟩)
    · refine hw.did (s' := g'.s) (w' := g'.w) ?_ hv rfl rfl hw.df rfl rfl ⟨hbx, h13, h12⟩
        (hhw.to (by simp) (by simp [Lab.looseC]) (by simp) (by simp) ⟨rfl, rfl, rfl, rfl, rfl⟩) (noteAt_zero hnt)
      show (lbrM _ >>= _) _ = _
      rw [runBind (lbrM_ok _ _), ite_eq_right hz']; rfl
    · simp only [Mem, ConLecheX86.F2.Prove.F7.Infer.Body.App.KCells_eq, HwC]
      rw [← h15]; exact hm'

end

end ConLecheX86.F2.Prove.Head
