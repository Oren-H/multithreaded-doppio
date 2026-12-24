import ConLecheX86.F2.Prove.Head.RegRecrBase
import ConLecheX86.F2.Prove.Head.ArmCuts
import ConLecheX86.F2.Prove.Head.AskGet
import ConLecheX86.F2.Prove.Head.ArmSteps
import ConLecheX86.F2.Models.Head.AskOut

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

/-! ## The model's rounds -/

section Model

variable {P : WmP} {s s' : MS} {σ : RState} {c : Nat} {q x : Handle}

theorem rChain_zero : rChain P 0 s σ = .ok ((.handT, { s with c := 0 }), σ) := by rw [rChain]; rfl

/-- Not one argument, no free slot, or no room for a record. -/
theorem rChain_lone (h : s.sb - s.a ≠ 1 ∨ s.a ≤ 1 ∨ s.A.room = false) : rChain P (c + 1) s σ = .ok ((.disp, { s with c := c }), σ) := by
  rw [rChain, ite_eq_left h]; rfl

/-- The form's body is no kept head form's application. -/
theorem rChain_none (h : chainNext P s.t σ = .ok (none, σ)) : rChain P (c + 1) s σ = .ok ((.disp, { s with c := c }), σ) := by
  rw [rChain]
  split
  · rfl
  · rw [runBind h]; rfl

/-- One more link. -/
theorem rChain_link (h1 : s.sb - s.a = 1) (h2 : 1 < s.a) (h3 : s.A.room = true) (h : chainNext P s.t σ = .ok (some (q, x), σ))
    (hp : chainPush s q x σ = .ok (s', σ)) : rChain P (c + 1) s σ = rChain P c s' σ := by
  rw [rChain, ite_eq_right (by rw [h3]; simp; omega), runBind h]
  dsimp only
  rw [runBind hp]

section Next

variable {Q ty b H f y' : Handle}

theorem chainNext_noApp {v : NodeE} (hv : σ.store.viewE? Q = some (.lam ty b)) (hb : σ.store.viewE? b = some v) (hn : ∀ f x, v ≠ .app f x) :
    chainNext P Q σ = .ok (none, σ) := by
  unfold chainNext
  rw [runBind (view_run hv)]; dsimp only
  rw [runBind (view_run hb)]
  cases v <;> first | rfl | exact absurd rfl (hn _ _)

theorem chainNext_open (hv : σ.store.viewE? Q = some (.lam ty b)) (hb : σ.store.viewE? b = some (.app H x)) (h0 : σ.store.lbr H ≠ 0) :
    chainNext P Q σ = .ok (none, σ) := by
  unfold chainNext
  rw [runBind (view_run hv)]; dsimp only
  rw [runBind (view_run hb)]; dsimp only
  rw [runBind (lbrM_run H), ite_eq_left h0]; rfl

theorem chainNext_noHead {v : NodeE} (hv : σ.store.viewE? Q = some (.lam ty b)) (hb : σ.store.viewE? b = some (.app H x)) (h0 : σ.store.lbr H = 0)
    (hH : σ.store.viewE? H = some v) (hn : ∀ f x, v ≠ .app f x) : chainNext P Q σ = .ok (none, σ) := by
  unfold chainNext
  rw [runBind (view_run hv)]; dsimp only
  rw [runBind (view_run hb)]; dsimp only
  rw [runBind (lbrM_run H), ite_eq_right (not_not_intro h0), runBind (view_run hH)]
  cases v <;> first | rfl | exact absurd rfl (hn _ _)

theorem chainNext_none (hv : σ.store.viewE? Q = some (.lam ty b)) (hb : σ.store.viewE? b = some (.app H x)) (h0 : σ.store.lbr H = 0)
    (hH : σ.store.viewE? H = some (.app f y')) (hg : wantGetH P.eager P.fe H σ = .ok (none, σ)) : chainNext P Q σ = .ok (none, σ) := by
  unfold chainNext
  rw [runBind (view_run hv)]; dsimp only
  rw [runBind (view_run hb)]; dsimp only
  rw [runBind (lbrM_run H), ite_eq_right (not_not_intro h0), runBind (view_run hH)]; dsimp only
  rw [runBind hg]; rfl

/-- The next form asks for more than one argument. -/
theorem chainNext_long {ty' b' t2 b2 : Handle} (hv : σ.store.viewE? Q = some (.lam ty b)) (hb : σ.store.viewE? b = some (.app H x)) (h0 : σ.store.lbr H = 0)
    (hH : σ.store.viewE? H = some (.app f y')) (hg : wantGetH P.eager P.fe H σ = .ok (some q, σ)) (hq : σ.store.viewE? q = some (.lam ty' b'))
    (hb' : σ.store.viewE? b' = some (.lam t2 b2)) : chainNext P Q σ = .ok (none, σ) := by
  unfold chainNext
  rw [runBind (view_run hv)]; dsimp only
  rw [runBind (view_run hb)]; dsimp only
  rw [runBind (lbrM_run H), ite_eq_right (not_not_intro h0), runBind (view_run hH)]; dsimp only
  rw [runBind hg]; dsimp only
  rw [runBind (view_run hq)]; dsimp only
  rw [runBind (view_run hb')]; rfl

theorem chainNext_some {ty' b' : Handle} {v : NodeE} (hv : σ.store.viewE? Q = some (.lam ty b)) (hb : σ.store.viewE? b = some (.app H x)) (h0 : σ.store.lbr H = 0)
    (hH : σ.store.viewE? H = some (.app f y')) (hg : wantGetH P.eager P.fe H σ = .ok (some q, σ)) (hq : σ.store.viewE? q = some (.lam ty' b'))
    (hb' : σ.store.viewE? b' = some v) (hn : ∀ t2 b2, v ≠ .lam t2 b2) (hq0 : σ.store.lbr q = 0) : chainNext P Q σ = .ok (some (q, x), σ) := by
  unfold chainNext
  rw [runBind (view_run hv)]; dsimp only
  rw [runBind (view_run hb)]; dsimp only
  rw [runBind (lbrM_run H), ite_eq_right (not_not_intro h0), runBind (view_run hH)]; dsimp only
  rw [runBind hg]; dsimp only
  rw [runBind (view_run hq)]; dsimp only
  rw [runBind (view_run hb')]
  cases v <;> first | (dsimp only; rw [runBind (lbrM_run q), ite_eq_left hq0]; rfl) | exact absurd rfl (hn _ _)

end Next

theorem chainPush_closed (h : σ.store.lbr x = 0) :
    chainPush s q x σ = .ok ({ s with t := q, e := s.a + 1, sb := s.a, a := s.a - 1, A := s.A.setH (s.a - 1) x }, σ) := by
  unfold chainPush; dsimp only
  rw [runBind (lbrM_run x), ite_eq_left h]; rfl

theorem chainPush_bvar {j : Nat} (h : σ.store.lbr x ≠ 0) (hv : σ.store.viewE? x = some (.bvar j)) :
    chainPush s q x σ = .ok ({ s with t := q, e := s.a + 1, sb := s.a, a := s.a - 1, A := s.A.copy (s.a - 1) s.a }, σ) := by
  unfold chainPush; dsimp only
  rw [runBind (lbrM_run x), ite_eq_right h, runBind (view_run hv)]; rfl

theorem chainPush_rec {v : NodeE} (h : σ.store.lbr x ≠ 0) (hv : σ.store.viewE? x = some v) (hn : ∀ j, v ≠ .bvar j) :
    chainPush s q x σ = .ok ({ s with t := q, e := s.a + 1, sb := s.a, a := s.a - 1, A := (s.A.newRec x (s.a + 1) 0).setRec (s.a - 1) s.A.nx }, σ) := by
  unfold chainPush; dsimp only
  rw [runBind (lbrM_run x), ite_eq_right h, runBind (view_run hv)]
  cases v <;> first | rfl | exact absurd rfl (hn _)

end Model

section

variable [XHost]

variable {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {lr : EnvV → Handle → Handle → Array Handle → RM Handle} {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

variable (K C) in
/-- **What holds at every place of the chain**: the machine's state is `g'.s` with `c` steps left. -/
structure ChS (wm : WMem (KView.withEnv W)) (n : Nat) (y : KArgs (KView.withEnv W) RunA) (t : MachineData) (b : BitVec 64) (g g' : G W) (c : Nat)
    (q : MachineData) : Prop where
  way : Way wm y t b g g' q
  awf : g'.s.A.Wf
  hw : HwOK (runP K C n y) b .disp { g'.s with c := c } g'.w
  /-- the head is a lambda -/
  lam : ∃ ty bd, g'.σ.store.viewE? g'.s.t = some (.lam ty bd)
  ab : g'.s.a ≤ g'.s.sb
  sb : g'.s.sb ≤ 1024
  c : c ≤ 4096
  rax : q.regs.rax.toBitVec = BitVec.ofNat 64 g'.s.t
  r13 : q.regs.r13.toBitVec = slotAt b g'.s.a
  r12 : q.regs.r12.toBitVec = slotAt b g'.s.e

/-- The places of the chain. -/
inductive ChCut (W : KView)
  | xs (g' : G W) (c : Nat)
  | xv (g' : G W) (c : Nat) (x : Handle)
  | x0 (g' : G W) (c : Nat)

variable (L K C) in
/-- **The chain's table**, behind the step of the recursor's label with the ghost `g`. At `xv` and `x0` the state is the next round's but for the slot of its argument. -/
def chT (wm : WMem (KView.withEnv W)) (n : Nat) (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g : G W) :
    Cuts (ChCut W) where
  lab
    | .xs .. => "wm_run__rec_xs"
    | .xv .. => "wm_run__rec_xv"
    | .x0 .. => "wm_run__rec_x0"
  pre
    | .xs g' c => fun q => ChS K C wm n y t b g g' c q ∧ wmStepF2 L (runP K C n y) .recr g.s g.σ = rChain (runP K C n y) c g'.s g'.σ
    | .xv g' c x => fun q => ChS K C wm n y t b g g' c q ∧ g'.s.a < g'.s.sb ∧ q.regs.rcx.toBitVec = BitVec.ofNat 64 x ∧ x < 2 ^ 32 ∧
        wmStepF2 L (runP K C n y) .recr g.s g.σ = rChain (runP K C n y) c { g'.s with A := g'.s.A.setH g'.s.a x } g'.σ
    | .x0 g' c => fun q => ChS K C wm n y t b g g' c q ∧ g'.s.a + 1 = g'.s.sb ∧ g'.s.e = g'.s.sb + 1 ∧ g'.s.sb < 1024 ∧
        wmStepF2 L (runP K C n y) .recr g.s g.σ = rChain (runP K C n y) c { g'.s with A := g'.s.A.copy g'.s.a g'.s.sb } g'.σ
  mem
    | .xs g' _ => fun _ => SepProp.Satisfies (Mem y R ra t b g')
    | .xv g' _ _ => fun _ => SepProp.Satisfies (Mem y R ra t b g')
    | .x0 g' _ => fun _ => SepProp.Satisfies (Mem y R ra t b g')
  meas
    | .xs _ c => fun _ => 2 * c + 1
    | .xv _ c _ => fun _ => 2 * c + 2
    | .x0 _ c => fun _ => 2 * c + 2

end

end ConLecheX86.F2.Prove.Head
