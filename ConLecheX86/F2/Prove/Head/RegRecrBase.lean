import ConLecheX86.F2.Prove.Head.Way
import ConLecheX86.F2.Prove.Head.RecMoves
import ConLecheX86.F2.Prove.Head.RegConstVal
import ConLecheX86.Hand.Prove.F7.ProjLazyLemmas

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

structure RcA where
  c : Handle
  us : Handle
  cv : CValH
  mI : Nat
  rP : Nat
  isK : Bool
  rules : List RecRuleH
  Rr : BitVec 64
  Rb : BitVec 64

/-- Its record. -/
def RcA.ci (r : RcA) : CInfoH := .recInfo r.cv r.mI r.rP r.isK r.rules

/-! ## The model's step at a recursor -/

section Model

variable {P : WmP} {s : MS} {σ : RState} {r : RcA}

/-- What is left behind the building of the major `x`. -/
def rcIota (P : WmP) (s : MS) (r : RcA) (x : Handle) : RM Next := do
  match ← P.C.iota P.d r.c s.t r.ci x with
  | .no => pure (.stop, s)
  | .ask => rRecOld P s r.c r.us r.ci (r.mI + 1)
  | .fire body major nf => do
    if (← lbrM major) ≠ 0 then rRecOld P s r.c r.us r.ci (r.mI + 1) else rFire s (r.mI + 1) (min r.rP (r.mI + 1)) body major nf

/-- What is left where no kept head form is used: the major is built first. -/
def rcBack (P : WmP) (s : MS) (r : RcA) : RM Next := rRecY P s r.c r.us r.cv r.mI r.rP r.isK r.rules

def rcHit (P : WmP) (s : MS) (r : RcA) (p : Handle) : RM Next := do
  match ← rHotHit P s (r.mI + 1) p with
  | some x => pure x
  | none => rcBack P s r

/-- The kept form `Q` is the next head, a step, and the chain goes on from it. -/
def rcTake (P : WmP) (s : MS) (r : RcA) (Q : Handle) : RM Next := rChain P s.c { s with t := Q, a := s.a + (r.mI + 1) }

/-- What is left where the kept form `Q` has more than one lambda in front: it is taken if as many arguments wait. -/
def rcLams (P : WmP) (s : MS) (r : RcA) (Q : Handle) : RM Next := do
  if lamsLe (← get).store (s.sb - (s.a + (r.mI + 1))) Q = true then rcTake P s r Q else rcBack P s r

def rcMake (P : WmP) (s : MS) (r : RcA) (i : Nat) : RM Next := do
  rHotMake P s (r.mI + 1) i
  rcBack P s r

/-- What is left behind the two counts: a kept head form is looked for. -/
def rcHot (P : WmP) (s : MS) (r : RcA) : RM Next := do
  match ← rHot P s r.mI with
  | some x => pure x
  | none => rcBack P s r

/-- What is left behind the building of all the arguments, `args`. -/
def rcRec (P : WmP) (s : MS) (r : RcA) (args : List Handle) : RM Next := do
  match ← P.C.iotaRec P.d r.c r.us r.ci args with
  | none => pure (.stop, { s with e := s.a + (r.mI + 1) })
  | some v =>
    if s.c = 0 then pure (.handT, { s with t := v, e := s.a + (r.mI + 1), a := s.a + (r.mI + 1), c := s.c - 1 })
    else rEnter { s with t := v, e := s.a + (r.mI + 1), a := s.a + (r.mI + 1), c := s.c - 1 }

theorem rc_view (hv : σ.store.viewE? s.t = some (.const r.c r.us)) (hf : P.fe.base.findH σ.store r.c = some r.ci) :
    rRecr P s σ = rRec P s r.c r.us r.cv r.mI r.rP r.isK r.rules σ := by
  unfold rRecr
  rw [runBind (cv_view hv)]
  dsimp only
  rw [runBind (show linkC P.fe r.c σ = .ok (P.fe.base.findH σ.store r.c, σ) from rfl), hf]
  rfl

theorem rc_lsLen {us m : Nat} (hu : σ.store.lsLen? us = some m) : Red.lsLen us σ = .ok (m, σ) := by
  unfold Red.lsLen Red.readS
  rw [runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl)]
  simp only [hu]; rfl

theorem rc_len {m : Nat} (hl : σ.store.lsLen? r.us = some m) (h : m ≠ r.cv.lps.length) :
    rRec P s r.c r.us r.cv r.mI r.rP r.isK r.rules σ = .ok ((.stop, s), σ) := by
  unfold rRec
  rw [runBind (rc_lsLen hl), ite_eq_left h]; rfl

theorem rc_few (hl : σ.store.lsLen? r.us = some r.cv.lps.length) (h : s.sb - s.a < r.mI + 1) :
    rRec P s r.c r.us r.cv r.mI r.rP r.isK r.rules σ = .ok ((.stop, s), σ) := by
  unfold rRec
  rw [runBind (rc_lsLen hl), ite_eq_right (by simp), ite_eq_left h]; rfl

theorem rc_hot (hl : σ.store.lsLen? r.us = some r.cv.lps.length) (h : r.mI + 1 ≤ s.sb - s.a) :
    rRec P s r.c r.us r.cv r.mI r.rP r.isK r.rules σ = rcHot P s r σ := by
  unfold rRec
  rw [runBind (rc_lsLen hl), ite_eq_right (by simp), ite_eq_right (by omega)]
  rfl

theorem rcHot_none {σ1 : RState} (h : rHot P s r.mI σ = .ok (none, σ1)) : rcHot P s r σ = rcBack P s r σ1 := by
  unfold rcHot
  rw [runBind h]

theorem rHot_few {m : Nat} (h : s.sb - s.a ≤ m + 1) : rHot P s m σ = .ok (none, σ) := by
  unfold rHot
  rw [ite_eq_left (.inl h)]
  rfl

theorem rcBack_force {σ1 : RState} {x : Handle} {A1 : Area} (hf : P.C.force s.A (s.a + r.mI) σ = .ok ((x, A1), σ1)) :
    rcBack P s r σ = rcIota P { s with A := A1 } r x σ1 := by
  unfold rcBack rRecY
  dsimp only
  rw [runBind hf]
  rfl

theorem rc_old {σ1 : RState} {xs : List Handle} {A1 : Area} (hf : forceAll P s.A s.a (r.mI + 1) σ = .ok ((xs, A1), σ1)) :
    rRecOld P s r.c r.us r.ci (r.mI + 1) σ = rcRec P { s with A := A1 } r xs σ1 := by
  unfold rRecOld
  rw [runBind hf]
  rfl

theorem forceAll_succ {A A1 A2 : Area} {i n : Nat} {x : Handle} {xs : List Handle} {σ1 σ2 : RState} (h1 : P.C.force A i σ = .ok ((x, A1), σ1))
    (h2 : forceAll P A1 (i + 1) n σ1 = .ok ((xs, A2), σ2)) : forceAll P A i (n + 1) σ = .ok ((x :: xs, A2), σ2) := by
  unfold forceAll
  rw [runBind h1]
  dsimp only
  rw [runBind h2]
  rfl

end Model

theorem zx32_nat {v : Nat} (h : v < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 v) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem zx32_eax {w : BitVec 64} {v : Nat} (h : (BitVec.setWidth 32 w).toNat = v) : BitVec.setWidth 64 (BitVec.setWidth 32 w) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  have := (BitVec.setWidth 32 w).isLt
  rw [BitVec.toNat_setWidth, h, BitVec.toNat_ofNat]; try omega

/-! ## The words of a level list -/

/-- A level list's count and place. -/
theorem lev_word {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Nat} {l : List Handle} (hl : st.viewLs? us = some l) :
    u64At img.us (us + 2) = BitVec.ofNat 64 l.length ∧ us + 4 ≤ img.us.length ∧ us < 2 ^ 32 ∧ l.length < 2 ^ 34 := by
  have hn := ConLecheX86.Link.node?_of_viewLs hl
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  obtain ⟨-, hF⟩ := hok.arena.node us ent hent
  have h1 := hok.wf2.span us ent hent
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  have h5 := hok.arena.len
  rw [hev] at hF h1
  simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at h1
  refine ⟨hF.1, ?_, ?_, ?_⟩ <;> simp only [Handle] at h1 ⊢ <;> omega

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {lr : EnvV → Handle → Handle → Array Handle → RM Handle} {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

/-- **What the region has read at its start.** -/
structure RcFix (y : KArgs (KView.withEnv W) RunA) (g : G W) (r : RcA) : Prop where
  view : g.σ.store.viewE? g.s.t = some (.const r.c r.us)
  find : y.fe.base.findH g.σ.store r.c = some r.ci
  len : g.σ.store.lsLen? r.us = some r.cv.lps.length
  args : r.mI + 1 ≤ g.s.sb - g.s.a
  crec : RecAt g.x.env r.ci r.Rr r.Rb

variable (K C) in
/-- **What holds at every place inside.** -/
structure RcS (wm : WMem (KView.withEnv W)) (n : Nat) (y : KArgs (KView.withEnv W) RunA) (t : MachineData) (b : BitVec 64) (g : G W) (r : RcA) (g' : G W)
    (q : MachineData) : Prop where
  way : Way wm y t b g g' q
  s : g'.s = { g.s with A := g'.s.A }
  awf : g'.s.A.Wf
  nx : g'.s.A.nx = g.s.A.nx
  hw : HwOK (runP K C n y) b .recr g'.s g'.w
  w64 : g'.w.l = r.Rr
  w72 : g'.w.w72 = r.Rb
  w80 : g'.w.w80 = BitVec.ofNat 64 r.us
  w88 : g'.w.w88 = BitVec.ofNat 64 (4 * (r.mI + 1))
  w96 : g'.w.w96 = BitVec.ofNat 64 g.s.t
  r13 : q.regs.r13.toBitVec = slotAt b g.s.a
  /-- every argument's slot still stands for something -/
  slots : ∀ i, g.s.a ≤ i → i < g.s.sb → ∃ X, SlotR GdS (LvS y.fe) g'.σ.store g'.s.A g.s.sb 0 g.s.A.nx i X

/-- The places inside. -/
inductive RcCut (W : KView)
  /-- `wm_run__rec_x`: arguments wait behind the major -/
  | x (g' : G W)
  /-- `wm_run__rec_xg`: the place names the node `N`; what is left of its spine, `p`, against the first `i` arguments -/
  | xg (g' : G W) (N p : Handle) (i : Nat)
  /-- `wm_run__rec_xt`: the kept form `Q` is taken -/
  | xt (g' : G W) (Q : Handle)
  /-- `wm_run__rec_xl`: the kept form `Q` has two lambdas in front: do so many arguments wait? -/
  | xl (g' : G W) (Q : Handle)
  | xi (g' : G W) (Q q : Handle) (m : Nat)
  /-- `wm_run__rec_xm`: the sixteenth meeting, `i` the place -/
  | xm (g' : G W) (i : Nat)
  /-- `wm_run__rec_y`: no kept head form is used -/
  | y (g' : G W)
  | m (g' : G W) (x : Handle)
  | old (g' : G W)
  | l (g' : G W) (i : Nat) (vs : List Handle)
  | n (g' : G W) (i : Nat) (vs : List Handle)
  | full (g' : G W)

variable (L K C) in
/-- The table of the inside. -/
def rcuts (wm : WMem (KView.withEnv W)) (n : Nat) (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g : G W)
    (r : RcA) : Cuts (RcCut W) where
  lab
    | .x .. => "wm_run__rec_x"
    | .xg .. => "wm_run__rec_xg"
    | .xt .. => "wm_run__rec_xt"
    | .xl .. => "wm_run__rec_xl"
    | .xi .. => "wm_run__rec_xi"
    | .xm .. => "wm_run__rec_xm"
    | .y .. => "wm_run__rec_y"
    | .m .. => "wm_run__rec_m"
    | .old .. => "wm_run__rec_old"
    | .l .. => "wm_run__rec_l"
    | .n .. => "wm_run__rec_n"
    | .full .. => "wm_run__rec_full"
  pre
    | .x g' => fun q => RcS K C wm n y t b g r g' q ∧ q.regs.r12.toBitVec = slotAt b g.s.e ∧ q.regs.rax.toBitVec = BitVec.ofNat 64 (4 * (r.mI + 1)) ∧
        q.regs.rbx.toBitVec = BitVec.ofNat 64 g.s.t ∧ r.mI + 1 < g.s.sb - g.s.a ∧ wmStepF2 L (runP K C n y) .recr g.s g.σ = rcHot (runP K C n y) g'.s r g'.σ
    | .xg g' N p i => fun q => RcS K C wm n y t b g r g' q ∧ q.regs.r12.toBitVec = slotAt b g.s.e ∧ q.regs.rax.toBitVec = BitVec.ofNat 64 (4 * (r.mI + 1)) ∧
        q.regs.rbx.toBitVec = BitVec.ofNat 64 g.s.t ∧ r.mI + 1 < g.s.sb - g.s.a ∧ g.s.mode ≠ 1 ∧ q.regs.rdi.toBitVec = BitVec.ofNat 64 N ∧
        q.regs.rdx.toBitVec = BitVec.ofNat 64 p ∧ q.regs.rsi.toBitVec = BitVec.ofNat 64 (4 * i) ∧ 1 ≤ i ∧ i ≤ r.mI + 1 ∧ LiveE g'.σ.store N ∧ LiveE g'.σ.store p ∧
        spineIs g'.σ.store g'.s.A g.s.t g.s.a (r.mI + 1) N = spineIs g'.σ.store g'.s.A g.s.t g.s.a i p ∧
        wmStepF2 L (runP K C n y) .recr g.s g.σ = rcHit (runP K C n y) g'.s r N g'.σ
    | .xt g' Q => fun q => RcS K C wm n y t b g r g' q ∧ q.regs.r12.toBitVec = slotAt b g.s.e ∧ q.regs.rax.toBitVec = BitVec.ofNat 64 Q ∧
        r.mI + 1 < g.s.sb - g.s.a ∧ g.s.mode ≠ 1 ∧ (∃ ty bd, g'.σ.store.viewE? Q = some (.lam ty bd)) ∧ g'.σ.store.lbr Q = 0 ∧
        wmStepF2 L (runP K C n y) .recr g.s g.σ = rcTake (runP K C n y) g'.s r Q g'.σ
    | .xl g' Q => fun q => RcS K C wm n y t b g r g' q ∧ q.regs.r12.toBitVec = slotAt b g.s.e ∧ q.regs.rax.toBitVec = BitVec.ofNat 64 Q ∧
        r.mI + 1 < g.s.sb - g.s.a ∧ g.s.mode ≠ 1 ∧ (∃ ty bd, g'.σ.store.viewE? Q = some (.lam ty bd)) ∧ g'.σ.store.lbr Q = 0 ∧
        wmStepF2 L (runP K C n y) .recr g.s g.σ = rcLams (runP K C n y) g'.s r Q g'.σ
    | .xi g' Q p m => fun q => RcS K C wm n y t b g r g' q ∧ q.regs.r12.toBitVec = slotAt b g.s.e ∧ q.regs.rax.toBitVec = BitVec.ofNat 64 Q ∧
        r.mI + 1 < g.s.sb - g.s.a ∧ g.s.mode ≠ 1 ∧ (∃ ty bd, g'.σ.store.viewE? Q = some (.lam ty bd)) ∧ g'.σ.store.lbr Q = 0 ∧
        q.regs.rcx.toBitVec = BitVec.ofNat 64 p ∧ LiveE g'.σ.store p ∧ q.regs.rdx.toBitVec = BitVec.ofNat 64 (4 * m) ∧ m ≤ 1024 ∧
        lamsLe g'.σ.store (g'.s.sb - (g'.s.a + (r.mI + 1))) Q = lamsLe g'.σ.store m p ∧
        wmStepF2 L (runP K C n y) .recr g.s g.σ = rcLams (runP K C n y) g'.s r Q g'.σ
    | .xm g' i => fun q => RcS K C wm n y t b g r g' q ∧ q.regs.r12.toBitVec = slotAt b g.s.e ∧ q.regs.rax.toBitVec = BitVec.ofNat 64 (4 * (r.mI + 1)) ∧
        q.regs.rbx.toBitVec = BitVec.ofNat 64 g.s.t ∧ q.regs.rcx.toBitVec = y.S + BitVec.ofNat 64 (8 * i) ∧ i < 4096 ∧ r.mI + 1 < g.s.sb - g.s.a ∧
        wmStepF2 L (runP K C n y) .recr g.s g.σ = rcMake (runP K C n y) g'.s r i g'.σ
    | .y g' => fun q => RcS K C wm n y t b g r g' q ∧ q.regs.r12.toBitVec = slotAt b g.s.e ∧ q.regs.rax.toBitVec = BitVec.ofNat 64 (4 * (r.mI + 1)) ∧
        wmStepF2 L (runP K C n y) .recr g.s g.σ = rcBack (runP K C n y) g'.s r g'.σ
    | .m g' x => fun q => RcS K C wm n y t b g r g' q ∧ q.regs.r12.toBitVec = slotAt b g.s.e ∧ q.regs.rcx.toBitVec = BitVec.ofNat 64 x ∧ LiveE g'.σ.store x ∧
        wmStepF2 L (runP K C n y) .recr g.s g.σ = rcIota (runP K C n y) g'.s r x g'.σ
    | .old g' => fun q => RcS K C wm n y t b g r g' q ∧
        wmStepF2 L (runP K C n y) .recr g.s g.σ = rRecOld (runP K C n y) g'.s r.c r.us r.ci (r.mI + 1) g'.σ
    | .l g' i vs => fun q => RcS K C wm n y t b g r g' q ∧ i < r.mI + 1 ∧ vs.length = i ∧
        (∀ j (hj : j < vs.length), g'.s.A.h (g.s.a + j) = vs[j] ∧ LiveE g'.σ.store vs[j]) ∧
        q.regs.rbx.toBitVec = slotAt b (g.s.a + i) ∧ q.regs.r12.toBitVec = slotAt b (g.s.a + (r.mI + 1)) ∧
        ∀ xs A2 σ2, forceAll (runP K C n y) g'.s.A (g.s.a + i) (r.mI + 1 - i) g'.σ = .ok ((xs, A2), σ2) →
          wmStepF2 L (runP K C n y) .recr g.s g.σ = rcRec (runP K C n y) { g.s with A := A2 } r (vs ++ xs) σ2
    | .n g' i vs => fun q => RcS K C wm n y t b g r g' q ∧ i < r.mI + 1 ∧ vs.length = i + 1 ∧
        (∀ j (hj : j < vs.length), g'.s.A.h (g.s.a + j) = vs[j] ∧ LiveE g'.σ.store vs[j]) ∧
        q.regs.rbx.toBitVec = slotAt b (g.s.a + i) ∧ q.regs.r12.toBitVec = slotAt b (g.s.a + (r.mI + 1)) ∧
        ∀ xs A2 σ2, forceAll (runP K C n y) g'.s.A (g.s.a + i + 1) (r.mI + 1 - (i + 1)) g'.σ = .ok ((xs, A2), σ2) →
          wmStepF2 L (runP K C n y) .recr g.s g.σ = rcRec (runP K C n y) { g.s with A := A2 } r (vs ++ xs) σ2
    | .full g' => fun q => RcS K C wm n y t b g r g' q ∧ q.regs.r12.toBitVec = slotAt b g.s.e ∧
        wmStepF2 L (runP K C n y) .recr g.s g.σ = .ok ((.hand, g'.s), g'.σ)
  mem
    | .x g' => fun _ => SepProp.Satisfies (Mem y R ra t b g')
    | .xg g' _ _ _ => fun _ => SepProp.Satisfies (Mem y R ra t b g')
    | .xt g' _ => fun _ => SepProp.Satisfies (Mem y R ra t b g')
    | .xl g' _ => fun _ => SepProp.Satisfies (Mem y R ra t b g')
    | .xi g' _ _ _ => fun _ => SepProp.Satisfies (Mem y R ra t b g')
    | .xm g' _ => fun _ => SepProp.Satisfies (Mem y R ra t b g')
    | .y g' => fun _ => SepProp.Satisfies (Mem y R ra t b g')
    | .m g' _ => fun _ => SepProp.Satisfies (Mem y R ra t b g')
    | .old g' => fun _ => SepProp.Satisfies (Mem y R ra t b g')
    | .l g' .. => fun _ => SepProp.Satisfies (Mem y R ra t b g')
    | .n g' .. => fun _ => SepProp.Satisfies (Mem y R ra t b g')
    | .full g' => fun q m => ∃ w' : HW, w'.w96 = BitVec.ofNat 64 g.s.t ∧ HwOK (runP K C n y) b .hand g'.s w' ∧ NoteOK wm g.s.sb w'.nt g'.s.A g'.σ.store g'.x.kept ∧
        m ⊨ Mem y R ra t b { g' with w := w' }
  meas
    | .x .. => fun _ => 14000
    | .xg _ _ _ i => fun _ => 12000 + i
    | .xt .. => fun _ => 9700
    | .xl .. => fun _ => 11800
    | .xi _ _ _ m => fun _ => 9800 + m
    | .xm .. => fun _ => 9600
    | .y .. => fun _ => 9500
    | .m .. => fun _ => 9000
    | .old .. => fun _ => 8000
    | .l _ i _ => fun _ => 2 * (r.mI + 1 - i) + 2
    | .n _ i _ => fun _ => 2 * (r.mI + 1 - i) + 1
    | .full .. => fun _ => 0

/-- An exit into the outer table, from the inside. -/
theorem rc_exit {T : MachineState → Prop} {ι : Type} {D : Cuts ι} {n₁ : Nat} {a : Int64} {q : MachineData} {A : DataMem → Prop}
    (h : ExitS (fun a s' => Runs a s' T) a q A) : ExitS (fun a s' => Runs a s' (D.Tgt T n₁)) a q A :=
  fun m hm => (h m hm).mono fun _ => Or.inl

/-- **At another place behind `wm_force`**: the state keeps. -/
theorem RcS.force {g g' : G W} {r : RcA} {q q' : MachineData} (h : RcS K C wm n y t b g r g' q) {A' : Area} {nt' : BitVec 64} {σ' : RState}
    {x' : KImg (KView.withEnv W)} {φ' : Nat} {bt : Nat} (hB : Built GdS (LvS y.fe) bt g'.s.A g'.σ A' σ')
    (hw : Way wm y t b g { s := { g'.s with A := A' }, σ := σ', x := x', φ := φ', w := { g'.w with nt := nt' } } q') (h13 : q'.regs.r13 = q.regs.r13) :
    RcS K C wm n y t b g r { s := { g'.s with A := A' }, σ := σ', x := x', φ := φ', w := { g'.w with nt := nt' } } q' where
  way := hw
  s := by show { g'.s with A := A' } = { g.s with A := A' }; rw [h.s]
  awf := hB.awf
  nx := hB.nx.trans h.nx
  hw := h.hw.area hB.nx nt'
  w64 := h.w64
  w72 := h.w72
  w80 := h.w80
  w88 := h.w88
  w96 := h.w96
  r13 := by rw [h13]; exact h.r13
  slots := fun i h1 h2 => by
    obtain ⟨X, hX⟩ := h.slots i h1 h2
    have hR := relOK_safe y.fe
    exact ⟨X, hX.keep hR.inst hR.ext (hB.keep _) (.inr trivial)⟩

/-- **Behind a routine in the knot form.** -/
theorem RcS.knot {g g' : G W} {r : RcA} {q q' : MachineData} (h : RcS K C wm n y t b g r g' q) {σ' : RState} {x' : KImg (KView.withEnv W)} {φ' : Nat}
    {nt' : BitVec 64} (hx : g'.σ.store.Ext σ'.store) (hw : Way wm y t b g { g' with σ := σ', x := x', φ := φ', w := { g'.w with nt := nt' } } q')
    (h13 : q'.regs.r13 = q.regs.r13) : RcS K C wm n y t b g r { g' with σ := σ', x := x', φ := φ', w := { g'.w with nt := nt' } } q' where
  way := hw
  s := h.s
  awf := h.awf
  nx := h.nx
  hw := h.hw.area rfl nt'
  w64 := h.w64
  w72 := h.w72
  w80 := h.w80
  w88 := h.w88
  w96 := h.w96
  r13 := by rw [h13]; exact h.r13
  slots := fun i h1 h2 => by
    obtain ⟨X, hX⟩ := h.slots i h1 h2
    have hR := relOK_safe y.fe
    exact ⟨X, hX.keep hR.inst hR.ext (Keep.ofExt hx (fun _ => True)) (.inr trivial)⟩

/-- The same place, other registers. -/
theorem RcS.regs {g g' : G W} {r : RcA} {q q' : MachineData} (h : RcS K C wm n y t b g r g' q) (h1 : q'.regs.rbp = q.regs.rbp) (h2 : q'.regs.rsp = q.regs.rsp)
    (h3 : q'.df = q.df) (h4 : q'.regs.r14 = q.regs.r14) (h5 : q'.regs.r15 = q.regs.r15) (h6 : q'.regs.r13 = q.regs.r13) : RcS K C wm n y t b g r g' q' :=
  { h with way := h.way.upd g'.s g'.w h1 h2 h3 h4 h5 h.way.note, r13 := by rw [h6]; exact h.r13 }

end

end ConLecheX86.F2.Prove.Head
