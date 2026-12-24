import ConLecheX86.F2.Prove.Head.Cuts
import ConLecheX86.F2.Prove.Head.WmCode
import ConLecheX86.Hand.Prove.F7.Infer.LoopTests
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.AsksK
import ConLecheX86.F2.Prove.F7.KOut
import X86WP.Loop.Tactic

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

variable [XHost] (L : Lim2) {W : KView} (hs : W.Stk) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns)
  (wm : WMem (KView.withEnv W))

/-- **On the way**: from the label `l` with the ghost `g`, a part of the step is done: `run` is left, at the state `g'`. The head is the constant `c`. -/
structure Mid (n : Nat) (y : KArgs (KView.withEnv W) RunA) (t : MachineData) (b : BitVec 64) (l : Lab) (g : G W) (run : RM Next) (g' : G W)
    (q : MachineData) : Prop where
  step : wmStepF2 L (runP K C n y) l g.s g.σ = run g'.σ
  nr : l ≠ .round ∧ l ≠ .old
  rbp : q.regs.rbp.toBitVec = b
  rsp : q.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64
  df : q.df = false
  r14 : q.regs.r14 = t.regs.r14
  r15 : q.regs.r15 = t.regs.r15
  rbx : q.regs.rbx.toBitVec = BitVec.ofNat 64 g'.s.t
  r13 : q.regs.r13.toBitVec = slotAt b g'.s.a
  r12 : q.regs.r12.toBitVec = slotAt b g'.s.e
  cst : ∃ n us, g'.σ.store.viewE? g'.s.t = some (.const n us)
  hw : HwOK (runP K C n y) b .clink g'.s g'.w
  note : NoteOK wm g'.s.sb g'.w.nt g'.s.A g'.σ.store g'.x.kept
  rep : KRep (KView.withEnv W) y.fe g'.x g'.σ
  geom : KGeom (KView.withEnv W) g.x g'.x
  ext : g.σ.store.Ext g'.σ.store
  fuel : g'.φ ≤ g.φ
  pads : KPadsKept g.σ.store g'.σ.store g.x.img g'.x.img

variable {L hs K C wm}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}

/-- The note at any label, from the note at `sb`. -/
theorem noteAt_of {l : Lab} {s : MS} {w : HW} {st : Store} {k : W.Kept} (h : NoteOK wm s.sb w.nt s.A st k) : NoteAt wm l s w st k := by
  cases l <;> first | trivial | exact h | exact h.mono (Nat.zero_le _)

/-- **What is left is a step to a label.** -/
theorem Mid.did {l : Lab} {g g' : G W} {run : RM Next} {q q' : MachineData} (h : Mid L K C wm n y t b l g run g' q) {l' : Lab} {s' : MS} {w' : HW}
    (hrun : run g'.σ = .ok ((l', s'), g'.σ)) (hlive : LiveE g'.σ.store s'.t)
    (hbp : q'.regs.rbp = q.regs.rbp) (hsp : q'.regs.rsp = q.regs.rsp) (hdf : q'.df = false) (h14 : q'.regs.r14 = q.regs.r14) (h15 : q'.regs.r15 = q.regs.r15)
    (hhead : HeadRegs b g'.σ.store g'.x.env (runP K C n y) l' s' q') (hhw : HwOK (runP K C n y) b l' s' w')
    (hn : s'.sb = g'.s.sb ∧ s'.A = g'.s.A ∧ w'.nt = g'.w.nt := by exact ⟨rfl, rfl, rfl⟩) :
    Did L K C wm n y t b l g l' { g' with s := s', w := w' } q' where
  step := h.step.trans hrun
  live := hlive
  paid := fun hl => hl.elim (fun e => absurd e h.nr.1) (fun e => absurd e h.nr.2)
  round := fun hl => absurd hl h.nr.1
  rbp := by rw [hbp]; exact h.rbp
  rsp := by rw [hsp]; exact h.rsp
  df := hdf
  r14 := by rw [h14]; exact h.r14
  r15 := by rw [h15]; exact h.r15
  head := hhead
  hw := hhw
  note := noteAt_of (by rw [hn.1, hn.2.1, hn.2.2]; exact h.note)
  rep := h.rep
  geom := h.geom
  ext := h.ext
  fuel := h.fuel
  pads := h.pads

variable {M : Except Stop ((Handle × Bool) × RState)}

/-- **The way begins** at a label with a constant at the head. -/
theorem Facts.mid {l : Lab} {g : G W} {q₀ q' : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) (nr : l ≠ .round ∧ l ≠ .old)
    (hbx : q₀.regs.rbx.toBitVec = BitVec.ofNat 64 g.s.t) (h13 : q₀.regs.r13.toBitVec = slotAt b g.s.a)
    (h12 : q₀.regs.r12.toBitVec = slotAt b g.s.e) (hcst : ∃ n us, g.σ.store.viewE? g.s.t = some (.const n us))
    {w' : HW} (hw : HwOK (runP K C n y) b .clink g.s w') (hnote : NoteOK wm g.s.sb w'.nt g.s.A g.σ.store g.x.kept)
    (hr : q'.regs.rbp = q₀.regs.rbp ∧ q'.regs.rsp = q₀.regs.rsp ∧ q'.df = false ∧ q'.regs.r14 = q₀.regs.r14 ∧
      q'.regs.r15 = q₀.regs.r15 ∧ q'.regs.rbx = q₀.regs.rbx ∧ q'.regs.r13 = q₀.regs.r13 ∧ q'.regs.r12 = q₀.regs.r12) :
    Mid L K C wm n y t b l g (wmStepF2 L (runP K C n y) l g.s) { g with w := w' } q' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hr
  exact
    { step := rfl
      nr := nr
      rbp := by rw [h1]; exact h.rbp
      rsp := by rw [h2]; exact h.rsp
      df := h3
      r14 := by rw [h4]; exact h.r14
      r15 := by rw [h5]; exact h.r15
      rbx := by rw [h6]; exact hbx
      r13 := by rw [h7]; exact h13
      r12 := by rw [h8]; exact h12
      cst := hcst
      hw := hw
      note := hnote
      rep := h.rep
      geom := KGeom.refl _
      ext := Store.Ext.refl _
      fuel := Nat.le_refl _
      pads := KPadsKept.of_eq _ _ _ }

/-- A step of what is left that keeps the state. -/
theorem Mid.next {l : Lab} {g g' : G W} {run run' : RM Next} {q q' : MachineData} (h : Mid L K C wm n y t b l g run g' q)
    (hrun : run g'.σ = run' g'.σ) (hr : q'.regs.rbp = q.regs.rbp ∧ q'.regs.rsp = q.regs.rsp ∧ q'.df = false ∧ q'.regs.r14 = q.regs.r14 ∧
      q'.regs.r15 = q.regs.r15 ∧ q'.regs.rbx = q.regs.rbx ∧ q'.regs.r13 = q.regs.r13 ∧ q'.regs.r12 = q.regs.r12) :
    Mid L K C wm n y t b l g run' g' q' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hr
  exact { h with
    step := h.step.trans hrun
    rbp := by rw [h1]; exact h.rbp
    rsp := by rw [h2]; exact h.rsp
    df := h3
    r14 := by rw [h4]; exact h.r14
    r15 := by rw [h5]; exact h.r15
    rbx := by rw [h6]; exact h.rbx
    r13 := by rw [h7]; exact h.r13
    r12 := by rw [h8]; exact h.r12 }

/-- A step of what is left that counts: the head and its slots stay. -/
theorem Mid.count {l : Lab} {g g' : G W} {run run' : RM Next} {q q' : MachineData} (h : Mid L K C wm n y t b l g run g' q) {s' : MS} {w' : HW}
    (hrun : run g'.σ = run' g'.σ) (ht : s'.t = g'.s.t) (ha : s'.a = g'.s.a) (he : s'.e = g'.s.e) (hw : HwOK (runP K C n y) b .clink s' w')
    (hn : s'.sb = g'.s.sb ∧ s'.A = g'.s.A ∧ w'.nt = g'.w.nt)
    (hr : q'.regs.rbp = q.regs.rbp ∧ q'.regs.rsp = q.regs.rsp ∧ q'.df = false ∧ q'.regs.r14 = q.regs.r14 ∧
      q'.regs.r15 = q.regs.r15 ∧ q'.regs.rbx = q.regs.rbx ∧ q'.regs.r13 = q.regs.r13 ∧ q'.regs.r12 = q.regs.r12) :
    Mid L K C wm n y t b l g run' { g' with s := s', w := w' } q' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hr
  exact
    { step := h.step.trans hrun
      nr := h.nr
      rbp := by rw [h1]; exact h.rbp
      rsp := by rw [h2]; exact h.rsp
      df := h3
      r14 := by rw [h4]; exact h.r14
      r15 := by rw [h5]; exact h.r15
      rbx := by rw [h6, ht]; exact h.rbx
      r13 := by rw [h7, ha]; exact h.r13
      r12 := by rw [h8, he]; exact h.r12
      cst := by rw [ht]; exact h.cst
      hw := hw
      note := by rw [hn.1, hn.2.1, hn.2.2]; exact h.note
      rep := h.rep
      geom := h.geom
      ext := h.ext
      fuel := h.fuel
      pads := h.pads }

/-- A label with the head's registers, from the way (no counter below 0, no levels to come). -/
theorem Mid.hw' {l : Lab} {g g' : G W} {run : RM Next} {q : MachineData} (h : Mid L K C wm n y t b l g run g' q) {l' : Lab} (hl : l' ≠ .ldisp) {t' : Handle} :
    HwOK (runP K C n y) b l' { g'.s with t := t' } g'.w where
  d := h.hw.d
  want := h.hw.want
  sn := h.hw.sn
  i := h.hw.i
  mode := h.hw.mode
  rk := h.hw.rk
  sb := fun _ => h.hw.sb (by simp)
  nx := fun _ => h.hw.nx (by simp)
  c := fun _ => (h.hw.c (by simp)).elim .inl fun h => absurd h.1 (by simp [Lab.looseC])
  u := fun _ => (h.hw.u (by simp)).elim .inl fun h => absurd h.1 (by simp)
  l := fun h => absurd h hl

/-! ## The memory opened -/

/-- The parts of a cut's memory that the code of a definition reads: the arena, the environment's cells, the header. -/
theorem mem_eq (g : G W) : Mem y R ra t b g =
    (KCells (KView.withEnv W) y.S y.B g.x ∗ KnotWords y.S y.lim g.φ y.e ∗ memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗
      (HwC b g.w ∗ AreaC b g.s.A) ∗ (WFrame ra t ∗ R)) := rfl

/-! ## `wm_run__defn_v` -/

/-- The blocks from `wm_run__c_link` to `wm_run__c_rk`. -/
def codeD : Program :=
  WmCode.r17 ++ WmCode.r18 ++ WmCode.r19 ++ WmCode.r20 ++ WmCode.r21 ++ WmCode.r22 ++ WmCode.r23 ++ WmCode.r24 ++ WmCode.r25 ++ WmCode.r26 ++ WmCode.r27

/-- `wm_run__c_rk`: a definition met without an unfolding left, its rank to be compared. -/
noncomputable def rLimRk (P : WmP) (s : MS) (us : Handle) (cv : CValH) (x : Handle) (hint : ConLeche.ReducibilityHint) : RM Next := do
  if rankOf hint ≤ P.rank then pure (.stop, s)
  else if (← Red.lsLen us) ≠ cv.lps.length then pure (.stop, s)
  else if s.c = 0 then pure (.hand, s)
  else
    let s := { s with c := s.c - 1 }
    match ← keptVal s.t with
    | some v => rDefnV s v
    | none => rDefnXF2 P s x

inductive DCut (W : KView)
  | v (g' : G W) (v : Handle)
  | c (g' : G W)
  | x (g' : G W) (cv : CValH) (x : Handle) (hint : ConLeche.ReducibilityHint)
  | d (g' : G W) (us : Handle) (cv : CValH) (x : Handle) (hint : ConLeche.ReducibilityHint)
  | k (g' : G W) (us : Handle) (cv : CValH) (x : Handle) (hint : ConLeche.ReducibilityHint)

variable (L K C wm) in
/-- The table of the inside, for a region that began at `l`, `g`. -/
def dcuts (n : Nat) (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (l : Lab) (g : G W) : Cuts (DCut W) where
  lab
    | .v .. => "wm_run__defn_v"
    | .c _ => "wm_run__defn_c"
    | .x .. => "wm_run__defn_x"
    | .d .. => "wm_run__defn"
    | .k .. => "wm_run__c_rk"
  pre
    | .v g' v => fun q => Mid L K C wm n y t b l g (rDefnV g'.s v) g' q ∧ q.regs.rax.toBitVec = BitVec.ofNat 64 v ∧ LiveE g'.σ.store v
    | .c g' => fun q => Mid L K C wm n y t b l g (do let v ← asks (M3c.constValHF2 y.fe g'.s.t); rDefnV g'.s v) g' q
    | .x g' cv x hint => fun q => Mid L K C wm n y t b l g (rDefnXF2 (runP K C n y) g'.s x) g' q ∧ LiveE g'.σ.store x ∧
        RecAt g'.x.env (.defnInfo cv x hint) q.regs.r9.toBitVec q.regs.r8.toBitVec
    | .d g' us cv x hint => fun q => Mid L K C wm n y t b l g (rDefnF2 (runP K C n y) g'.s us cv x) g' q ∧ LiveE g'.σ.store x ∧
        RecAt g'.x.env (.defnInfo cv x hint) q.regs.r9.toBitVec q.regs.r8.toBitVec ∧ g'.s.u ≤ 4096 ∧ ∃ nm, g'.σ.store.viewE? g'.s.t = some (.const nm us)
    | .k g' us cv x hint => fun q => Mid L K C wm n y t b l g (rLimRk (runP K C n y) g'.s us cv x hint) g' q ∧ LiveE g'.σ.store x ∧
        RecAt g'.x.env (.defnInfo cv x hint) q.regs.r9.toBitVec q.regs.r8.toBitVec ∧ g'.s.c ≤ 4096 ∧ (∃ nm, g'.σ.store.viewE? g'.s.t = some (.const nm us)) ∧
        q.regs.rcx.toBitVec = BitVec.ofNat 64 (rankOf hint) ∧ g'.w.rk = BitVec.ofNat 64 y.a.rank ∧ y.a.rank < 2 ^ 64
  mem
    | .v g' _ => fun _ => SepProp.Satisfies (Mem y R ra t b g')
    | .c g' => fun _ => SepProp.Satisfies (Mem y R ra t b g')
    | .x g' .. => fun _ => SepProp.Satisfies (Mem y R ra t b g')
    | .d g' .. => fun _ => SepProp.Satisfies (Mem y R ra t b g')
    | .k g' .. => fun _ => SepProp.Satisfies (Mem y R ra t b g')
  meas
    | .v .. => fun _ => 0
    | .c _ => fun _ => 1
    | .x .. => fun _ => 2
    | .d .. => fun _ => 3
    | .k .. => fun _ => 3

/-- An exit of the outer region, from the inside. -/
theorem exit_in {T : MachineState → Prop} {ι : Type} {D : Cuts ι} {n₁ : Nat} {a : Int64} {q : MachineData} {A : DataMem → Prop}
    (h : ExitS (fun a s' => Runs a s' T) a q A) : ExitS (fun a s' => Runs a s' (D.Tgt T n₁)) a q A :=
  fun m hm => (h m hm).mono fun _ => Or.inl

set_option maxHeartbeats 4000000 in
theorem r_dv {k : Nat} (hk : XInfixAt codeD k) (hK : StepKeeps L (runP K C n y)) (hF : StepFalls L (runP K C n y)) {post : MachineState → Prop} {n₀ : Nat}
    {l : Lab} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) (hm : wmMeas g.σ.store g.φ l g.s ≤ n₀ + 1) (g' : G W) (v : Handle) :
    (dcuts L K C wm n y R ra t b l g).Region ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) (.v g' v) := by
  xenter hk
  obtain ⟨hmid, hax, hlive⟩ := hpre
  obtain ⟨vv, hvv⟩ := Option.isSome_iff_exists.mp hlive
  have hok := hmid.rep.1
  obtain ⟨-, -, -, hend, hv32⟩ := live_facts2 hok hvv
  have hacc := KAcc.of_geom h.acc hmid.geom
  have h15 : s.regs.r15.toBitVec = y.B := by rw [hmid.r15]; exact h.run.h15
  have hB : RdOK s.regs.r15.toBitVec (4 * g'.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
  have haxN : s.regs.rax.toBitVec.toNat = v := by rw [hax, BitVec.toNat_ofNat]; lia
  have hu := Node.units_pos (.e vv)
  have hvl : s.regs.rax.toBitVec.toNat < g'.x.img.us.length := by rw [haxN]; lia
  simp only [Mem, KCells, StoreCells2] at hmem ⊢
  rw [← h15] at hmem ⊢
  xrun hk
  ·
    have h0 : g'.σ.store.lbr v ≠ 0 := by
      refine ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_ne_zero16 hok hvv ?_
      rw [← haxN]; assumption
    refine exit_in (exit_lab hK hF h hm .hand rfl fun m' hm' => ⟨{ g' with s := g'.s, w := g'.w }, hmid.did (l' := .hand) (s' := g'.s) (w' := g'.w) ?_ ?_
      rfl rfl hmid.df rfl rfl ⟨hmid.rbx, hmid.r13, hmid.r12, trivial⟩ (hmid.hw' (by simp)), ?_⟩)
    · rw [rDefnV, runBind (σ' := g'.σ) (v := g'.σ.store.lbr v) rfl, ite_eq_left h0]; rfl
    · obtain ⟨nn, us, hc⟩ := hmid.cst
      exact Option.isSome_iff_exists.mpr ⟨_, hc⟩
    · simp only [Mem, KCells, StoreCells2]; rw [← h15]; exact hm'
  ·
    have h0 : g'.σ.store.lbr v = 0 := by
      refine ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_zero16 hok hvv ?_
      rw [← haxN]; assumption
    refine exit_in (exit_lab hK hF h hm .disp rfl fun m' hm' => ⟨{ g' with s := { g'.s with t := v }, w := g'.w },
      hmid.did (l' := .disp) (s' := { g'.s with t := v }) (w' := g'.w) ?_ hlive rfl rfl hmid.df rfl rfl ⟨?_, hmid.r13, hmid.r12, trivial⟩
      (hmid.hw' (by simp)), ?_⟩)
    · rw [rDefnV, runBind (σ' := g'.σ) (v := g'.σ.store.lbr v) rfl, ite_eq_right (by simp [h0])]; rfl
    · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec) = _
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, haxN, BitVec.toNat_ofNat]; lia
    · simp only [Mem, KCells, StoreCells2]; rw [← h15]; exact hm'

set_option maxHeartbeats 4000000 in
theorem r_dc {k : Nat} (hk : XInfixAt codeD k)
    (hc : (ConLecheX86.F2.Prove.F7.asksConstValK (KView.withEnv W)).Meets 0 (Kraken.Labels.label! "asks_const_val")) {post : MachineState → Prop} {n₀ : Nat}
    (hpost : EndsAt t R post)
    {l : Lab} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) (g' : G W) :
    (dcuts L K C wm n y R ra t b l g).Region ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) (.c g') := by
  xenter hk
  have hmid : Mid L K C wm n y t b l g _ g' s := hpre
  have hacc := KAcc.of_geom h.acc hmid.geom
  have h15 : s.regs.r15.toBitVec = y.B := by rw [hmid.r15]; exact h.run.h15
  have h14 : s.regs.r14.toBitVec = y.S := by rw [hmid.r14]; exact h.run.h14
  have hbp := hmid.rbp
  subst hbp
  have hW : WrOK s.regs.rbp.toBitVec 24880 := h.run.acc.1
  obtain ⟨hal, hlo, harea⟩ := h.stk hmid.rsp (u := 80) (by decide)
  obtain ⟨nn, us, hcst⟩ := hmid.cst
  obtain ⟨-, -, -, -, ht32⟩ := live_facts2 hmid.rep.1 hcst
  simp only [Mem, HwC] at hmem ⊢
  xrun hk
  refine wpS_callK (KView.withEnv W) (by xtgt) hc { y with x := g'.x, σ := g'.σ, φ := g'.φ, a := { k := g'.s.t } } ?_ h14 h15 ⟨?_, nn, us, hcst⟩ hmid.rep
    (Nat.le_trans (Nat.le_trans hmid.fuel h.fuel) h.run.top) (Nat.le_trans (Nat.le_trans hmid.fuel h.fuel) h.run.top) h.run.slack hlo hacc trivial harea hal hmid.df
    ?_ ?_ (F := (HwC s.regs.rbp.toBitVec { g'.w with nt := 0#64 } ∗ AreaC s.regs.rbp.toBitVec g'.s.A) ∗ (WFrame ra t ∗ R))
  · simp only [KAt, HwC]
    rw [hmid.rsp]
    xent
  · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = g'.s.t
    rw [hmid.rbx]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  · intro s' v σ' x' φ' h1 h2 h3 h4 h5 h6 h7
    xrun hk
    have hcst' := viewE_grow h5 hcst
    obtain ⟨hax, hlv⟩ := h2
    have hv64 : v < 2 ^ 64 := by rw [← hax]; exact BitVec.isLt _
    refine exit_cut (DCut.v ⟨g'.s, σ', x', φ', { g'.w with nt := 0#64 }⟩ v) rfl ?_
    intro m' hm'
    refine ⟨⟨?_, ?_, hlv⟩, ?_, Nat.zero_lt_one⟩
    · exact
        { step := hmid.step.trans (runBind h1)
          nr := hmid.nr
          rbp := rfl
          rsp := hmid.rsp
          df := rfl
          r14 := hmid.r14
          r15 := hmid.r15
          rbx := hmid.rbx
          r13 := hmid.r13
          r12 := hmid.r12
          cst := ⟨nn, us, hcst'⟩
          hw := ⟨hmid.hw.d, hmid.hw.want, hmid.hw.sn, hmid.hw.i, hmid.hw.mode, hmid.hw.rk, hmid.hw.sb, hmid.hw.nx, hmid.hw.c, hmid.hw.u, hmid.hw.l⟩
          note := NoteOK.zero
          rep := h3
          geom := KGeom.trans hmid.geom h4
          ext := hmid.ext.trans h5
          fuel := Nat.le_trans h6 hmid.fuel
          pads := KPadsKept.trans hmid.ext h5 hmid.pads h7 }
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64]; exact hax
    · refine Satisfies.mono ?_ hm'
      simp only [Mem, HwC, KAt]
      rw [hmid.rsp]
      xent
  · intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (Or.inl (hpost a' s' (ConLecheX86.Prove.Exit.GiveUpAt.trans hg hmid.r14 hmid.r15 Kept.intro) (any_absorb (any_absorb hm')))))

end

end ConLecheX86.F2.Prove.Head
