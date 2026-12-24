import ConLecheX86.F2.Prove.Head.Cuts
import ConLecheX86.F2.Prove.Head.KnotC
import ConLecheX86.F2.Prove.Head.WmCode
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.Infer.AppMem
import ConLecheX86.M3a.RedLink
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

variable [XHost] (L : Lim2) {W : KView} (hs : W.Stk) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns) (wm : WMem (KView.withEnv W))

/-- **On the way**: from the label `l` with the ghost `g`, a part of the step is done: `run` is left, at the state `g'`. -/
structure FWay (n : Nat) (y : KArgs (KView.withEnv W) RunA) (t : MachineData) (b : BitVec 64) (l : Lab) (g : G W) (run : RM Next) (g' : G W)
    (q : MachineData) : Prop where
  step : wmStepF2 L (runP K C n y) l g.s g.σ = run g'.σ
  nr : l ≠ .round ∧ l ≠ .old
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

variable {L hs K C wm}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

omit [XHost] in
/-- A note of 0 is true at every label. -/
theorem noteAt_zero {V : KView} {wm : WMem V} {l : Lab} {s : MS} {w : HW} {st : Store} {k : V.Kept} (h : w.nt = 0#64) : NoteAt wm l s w st k := by
  cases l <;> first | trivial | (show NoteOK wm _ w.nt _ _ _; rw [h]; exact NoteOK.zero)

/-- The start of a way: nothing is done. -/
theorem Facts.fway {l : Lab} {g : G W} {q : MachineData} (h : Facts L hs K C wm n y t b M l g q) (hl : l ≠ .round ∧ l ≠ .old) :
    FWay L K C n y t b l g (wmStepF2 L (runP K C n y) l g.s) g q where
  step := rfl
  nr := hl
  rbp := h.rbp
  rsp := h.rsp
  df := h.df
  r14 := h.r14
  r15 := h.r15
  rep := h.rep
  geom := KGeom.refl _
  ext := Store.Ext.refl _
  fuel := Nat.le_refl _
  pads := KPadsKept.refl _ _

/-- **What is left is a step to a label.** -/
theorem FWay.did {l : Lab} {g g' : G W} {run : RM Next} {q q' : MachineData} (h : FWay L K C n y t b l g run g' q) {l' : Lab} {s' : MS} {w' : HW}
    (hrun : run g'.σ = .ok ((l', s'), g'.σ)) (hlive : LiveE g'.σ.store s'.t)
    (hbp : q'.regs.rbp = q.regs.rbp) (hsp : q'.regs.rsp = q.regs.rsp) (hdf : q'.df = false) (h14 : q'.regs.r14 = q.regs.r14) (h15 : q'.regs.r15 = q.regs.r15)
    (hhead : HeadRegs b g'.σ.store g'.x.env (runP K C n y) l' s' q') (hhw : HwOK (runP K C n y) b l' s' w')
    (hnote : NoteAt wm l' s' w' g'.σ.store g'.x.kept) :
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
  note := hnote
  rep := h.rep
  geom := h.geom
  ext := h.ext
  fuel := h.fuel
  pads := h.pads

/-- The facts look at the registers and the direction flag alone. -/
theorem Facts.same {l : Lab} {g : G W} {q q' : MachineData} (h : Facts L hs K C wm n y t b M l g q) (hr : q'.regs = q.regs) (hd : q'.df = q.df) :
    Facts L hs K C wm n y t b M l g q' where
  run := h.run
  rbp := by rw [hr]; exact h.rbp
  rsp := by rw [hr]; exact h.rsp
  df := by rw [hd]; exact h.df
  kept := Kept.intro
  r14 := by rw [hr]; exact h.r14
  r15 := by rw [hr]; exact h.r15
  head := by have := h.head; unfold HeadRegs at this ⊢; rw [hr]; exact this
  hw := h.hw
  rep := h.rep
  geom := h.geom
  ext := h.ext
  fuel := h.fuel
  rank := h.rank
  mn := h.mn
  pads := h.pads
  acc := h.acc
  safe := h.safe
  note := h.note
  eq := h.eq
  units := h.units

theorem FWay.next {l : Lab} {g g' : G W} {run run' : RM Next} {q q' : MachineData} (h : FWay L K C n y t b l g run g' q) {s' : MS} {w' : HW}
    (hrun : run g'.σ = run' g'.σ) (hr : q'.regs.rbp = q.regs.rbp ∧ q'.regs.rsp = q.regs.rsp ∧ q'.df = false ∧ q'.regs.r14 = q.regs.r14 ∧
      q'.regs.r15 = q.regs.r15) : FWay L K C n y t b l g run' { g' with s := s', w := w' } q' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  exact { h with
    step := h.step.trans hrun
    rbp := by rw [h1]; exact h.rbp
    rsp := by rw [h2]; exact h.rsp
    df := h3
    r14 := by rw [h4]; exact h.r14
    r15 := by rw [h5]; exact h.r15 }

omit [XHost] in
/-- The same header at a label that asks for no more of it. -/
theorem HwOK.to {P : WmP} {l l' : Lab} {s s' : MS} {w : HW} (h : HwOK P b l s w) (hl : l ≠ .round) (hc : l.looseC → l'.looseC) (hu : l ≠ .lim)
    (hld : l' ≠ .ldisp) (hs' : s'.sb = s.sb ∧ s'.A.nx = s.A.nx ∧ s'.c = s.c ∧ s'.u = s.u ∧ s'.mode = s.mode)
    (he0 : s'.e0 = s.e0 := by rfl) : HwOK P b l' s' w where
  d := h.d
  want := h.want
  sn := h.sn
  i := h.i
  mode := by rw [hs'.2.2.2.2]; exact h.mode
  rk := by rw [hs'.2.2.2.2, he0]; exact h.rk
  sb := fun _ => by rw [hs'.1]; exact h.sb hl
  nx := fun _ => by rw [hs'.2.1]; exact h.nx hl
  c := fun _ => by rw [hs'.2.2.1]; exact (h.c hl).elim .inl fun e => .inr ⟨hc e.1, e.2⟩
  u := fun _ => by rw [hs'.2.2.2.1]; exact (h.u hl).elim .inl fun e => absurd e.1 hu
  l := fun e => absurd e hld

omit [XHost] in
theorem _root_.ConLecheX86.Link.Head.Safe.mode_lt {P : WmP} {st : Store} {l : Lab} {s : MS} (h : Safe P st l s) : s.mode < 2 ^ 32 := by
  rcases h.fr with h1 | ⟨_, h2, _⟩
  · omega
  · have h3 := h2.hi; have h4 := h.wf.hi; simp only [Area.recHi] at h4; omega

/-- **The registers of a cut**: the arena's base and its access, the state area's, the area's. -/
theorem Facts.rgs {l : Lab} {g : G W} {q : MachineData} (h : Facts L hs K C wm n y t b M l g q) :
    q.regs.r14.toBitVec = y.S ∧ q.regs.r15.toBitVec = y.B ∧ RdOK q.regs.r15.toBitVec (4 * g.x.img.us.length) ∧ WrOK q.regs.r14.toBitVec 4096 ∧
      WrOK q.regs.rbp.toBitVec 24880 ∧ q.regs.rbp.toBitVec.toNat + 24880 < 2 ^ 64 := by
  have h14 : q.regs.r14.toBitVec = y.S := by rw [h.r14]; exact h.run.h14
  have h15 : q.regs.r15.toBitVec = y.B := by rw [h.r15]; exact h.run.h15
  refine ⟨h14, h15, h15 ▸ h.acc.1.2.1, h14 ▸ h.acc.1.1, ?_, ?_⟩
  · rw [h.rbp]; exact h.run.acc.1
  · rw [h.rbp]; exact h.run.acc.2

omit [XHost] in
theorem lbrM_ok (h : Handle) (σ : RState) : lbrM h σ = .ok (σ.store.lbr h, σ) := rfl

/-- The frame word of the header is the state's. -/
theorem Facts.mode_eq {l : Lab} {g : G W} {q : MachineData} (h : Facts L hs K C wm n y t b M l g q) {k : Nat} (he : g.w.mode = BitVec.ofNat 64 k) (hk : k < 2 ^ 32) :
    g.s.mode = k := by
  have h1 := h.hw.mode
  have h2 := h.safe.mode_lt
  rw [he] at h1
  have h3 := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_ofNat] at h3
  omega

/-- An exit under a memory that gives more. -/
theorem ExitS_mono {E : Int64 → MachineData → Prop} {a : Int64} {s : MachineData} {A A' : DataMem → Prop} (hA : ∀ m, A m → A' m) (h : ExitS E a s A') :
    ExitS E a s A := fun m hm => h m (hA m hm)

omit [XHost] in
/-- The range field as `cmpw $0` reads it. -/
theorem rng16 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE} (hv : st.viewE? h = some v) :
    (BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16)).toNat = st.lbr h := by
  have h1 := ConLecheX86.F2.Prove.F7.Infer.Body.App.rng_lbr hok hv
  have h2 := (BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16)).isLt
  rw [BitVec.toNat_setWidth] at h1; omega

omit [XHost] in
theorem lbr_zero16 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE} (hv : st.viewE? h = some v)
    (hz : BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16) = 0#16) : st.lbr h = 0 := by
  rw [← rng16 hok hv, hz]; rfl

omit [XHost] in
theorem lbr_ne_zero16 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE} (hv : st.viewE? h = some v)
    (hz : (BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16) == 0#16) = false) : st.lbr h ≠ 0 := by
  intro h0
  have h1 : BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16) = 0#16 := BitVec.eq_of_toNat_eq (by rw [rng16 hok hv, h0]; rfl)
  rw [h1] at hz; exact absurd hz (by decide)

omit [XHost] in
/-- The dispatch's step at a projection. -/
theorem step_proj {P : WmP} {s : MS} {σ : RState} {S x : Handle} {i : Nat} (hv : σ.store.viewE? s.t = some (.proj S i x)) :
    wmStepF2 L P .disp s σ = (if s.mode = 1 then pure (.hand, s) else if σ.store.lbr s.t = 0 then pure (.pk, s) else rProjOpenF2 P s S i x : RM Next) σ := by
  rw [wmStepF2]
  rw [runBind (ConLecheX86.Link.Red.view_ok.2 ⟨hv, rfl⟩)]
  dsimp only
  split
  · rfl
  · rw [runBind (lbrM_ok _ _)]

end

end ConLecheX86.F2.Prove.Head
