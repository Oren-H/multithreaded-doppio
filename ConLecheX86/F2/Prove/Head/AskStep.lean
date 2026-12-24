import ConLecheX86.F2.Prove.Head.Way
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

/-! ## The hash leaves the records, the marks and every node -/

theorem fillNode_rc (A : Area) (i : Nat) : (A.fillNode i).rc = A.rc := by unfold Area.fillNode; split <;> rfl

theorem fillNode_nx (A : Area) (i : Nat) : (A.fillNode i).nx = A.nx := by unfold Area.fillNode; split <;> rfl

theorem fillNode_wf {A : Area} (h : A.Wf) (i : Nat) : (A.fillNode i).Wf := by unfold Area.fillNode; split <;> first | exact h.setH _ _ | exact h

theorem fillNode_h {A : Area} (hA : A.Wf) {i j : Nat} (hi : i < Area.nSlots) (hj : A.h j ≠ 0) : (A.fillNode i).h j = A.h j := by
  unfold Area.fillNode
  split
  · rename_i h0
    rw [Area.h_setH hA hi (by unfold Area.rh Area.r; exact BitVec.isLt _), ite_eq_right (fun (h : i = j) => hj (by rw [← h]; exact h0))]
  · rfl

/-- What the hash of a state leaves of the area. -/
theorem askHash_area (st : Store) (a : Nat) : ∀ (k : Nat) {A : Area} (x : BitVec 64), A.Wf → a + k ≤ Area.nSlots →
    (askHash st A a k x).1.Wf ∧ (askHash st A a k x).1.rc = A.rc ∧ (askHash st A a k x).1.nx = A.nx ∧ ∀ j, A.h j ≠ 0 → (askHash st A a k x).1.h j = A.h j
  | 0, _, _, hA, _ => ⟨hA, rfl, rfl, fun _ _ => rfl⟩
  | k + 1, A, x, hA, hk => by
    unfold askHash
    have w := fillNode_wf hA (a + k)
    split
    · exact ⟨hA, rfl, rfl, fun _ _ => rfl⟩
    · split
      · obtain ⟨h1, h2, h3, h4⟩ := askHash_area st a k ((x + BitVec.ofNat 64 (A.nodeOf (a + k))) * askMul) w (by lia)
        refine ⟨h1, h2.trans (fillNode_rc _ _), h3.trans (fillNode_nx _ _), fun j hj => ?_⟩
        have e := fillNode_h hA (i := a + k) (by lia) hj
        rw [h4 j (by rw [e]; exact hj), e]
      · exact ⟨w, fillNode_rc _ _, fillNode_nx _ _, fun j hj => fillNode_h hA (by lia) hj⟩

/-- The term under way is read in the records and the state's own words. -/
theorem askTerm_area {s : MS} {A' : Area} (h : A'.rc = s.A.rc) (σ : RState) : askTerm { s with A := A' } σ = askTerm s σ := by
  unfold askTerm frameK
  have e : A'.fK s.mode = s.A.fK s.mode := by simp only [Area.fK, Area.r, h]
  dsimp only
  rw [e]

/-! ## The model's step -/

/-- The kept value goes on, one unfolding paid; none left: the lazy unfolding's limit. -/
theorem rKept_eq (s : MS) (v : Handle) (σ : RState) :
    rKept s v σ = .ok (if s.u = 0 then (.lim, s) else (.disp, { s with t := v, u := s.u - 1 }), σ) := by unfold rKept; split <;> rfl

/-- **The step at a constant with a kept value `v`.** -/
theorem cval_kept {P : WmP} {s : MS} {σ : RState} {c v : Handle} (h0 : σ.constVal.get? s.t = some v) :
    rCval P s c σ = (if (P.fe.base.findH σ.store c).isNone then .ok ((.hand, s), σ) else if σ.store.lbr v ≠ 0 then .ok ((.hand, s), σ)
      else if askOn P s then rAsk P s v σ else rKept s v σ) := by
  unfold rCval
  rw [runBind (show keptVal s.t σ = .ok (some v, σ) from by unfold keptVal; rw [show probeConstVal s.t σ = .ok (σ.constVal.get? s.t, σ) from rfl, h0])]
  dsimp only
  rw [runBind (show linkC P.fe c σ = .ok (P.fe.base.findH σ.store c, σ) from rfl)]
  by_cases h1 : (P.fe.base.findH σ.store c).isNone
  · rw [ite_eq_left h1, ite_eq_left h1]; rfl
  · rw [ite_eq_right h1, ite_eq_right h1, runBind (show lbrM v σ = .ok (σ.store.lbr v, σ) from rfl)]
    by_cases h2 : σ.store.lbr v ≠ 0
    · rw [ite_eq_left h2, ite_eq_left h2]; rfl
    · rw [ite_eq_right h2, ite_eq_right h2]
      split <;> rfl

/-- **The state at the constant `s.t` is asked about**; `v` its kept value. -/
structure AskAt (P : WmP) (s : MS) (σ : RState) (c us v : Handle) : Prop where
  view : σ.store.viewE? s.t = some (.const c us)
  num : P.C.num c ≤ 8
  val : σ.constVal.get? s.t = some v
  link : ¬ (P.fe.base.findH σ.store c).isNone = true
  lbr : σ.store.lbr v = 0
  on : askOn P s = true

section

variable {L : Lim2} {P : WmP} {s : MS} {σ : RState} {c us v e : Handle} {A' : Area}

theorem AskAt.step (h : AskAt P s σ c us v) : wmStepF2 L P .disp s σ = rAsk P s v σ := by
  have e1 : wmStepF2 L P .disp s σ = rConstF2 P s c σ := by
    unfold wmStepF2
    show ((Red.view s.t : RM NodeE) >>= _) σ = _
    rw [runBind (view_run h.view)]
  have e2 : rConstF2 P s c σ = rCval P s c σ := by
    unfold rConstF2
    show (if P.C.num c ≤ 8 then rCval P s c else if P.C.num c > 24 then pure (Lab.clink, s) else rNatF2 P s (P.C.num c)) σ = _
    rw [ite_eq_left h.num]
  rw [e1, e2, cval_kept h.val, ite_eq_right h.link, ite_eq_right (fun hn => hn h.lbr), ite_eq_left h.on]

/-- **No question is put**: an argument is no node or may not resolve, the state is left out, the term under way is not known or may not resolve. -/
theorem rAsk_no {o : Option (BitVec 64)} (hh : askHash σ.store s.A s.a (s.sb - s.a) (BitVec.ofNat 64 s.t) = (A', o)) (ht : askTerm { s with A := A' } σ = .ok (e, σ))
    (ho : o = none ∨ ∃ x, o = some x ∧ (askFar x s.c = true ∨ e = 0 ∨ σ.store.resBit e = false)) : rAsk P s v σ = rKept { s with A := A' } v σ := by
  unfold rAsk
  rw [runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl)]
  dsimp only
  rw [hh]
  rcases ho with rfl | ⟨x, rfl, ho⟩
  · rfl
  · dsimp only
    by_cases hf : askFar x s.c = true
    · rw [ite_eq_left hf]
    · rw [ite_eq_right hf, runBind ht]
      by_cases h0 : e = 0
      · rw [ite_eq_left h0]
      · rw [ite_eq_right h0, ite_eq_left]
        rcases ho with ho | ho | ho
        · exact absurd ho hf
        · exact absurd ho h0
        · rw [ho]; rfl

/-- **The question is put** at the place of the state. -/
theorem rAsk_ask {x : BitVec 64} (hh : askHash σ.store s.A s.a (s.sb - s.a) (BitVec.ofNat 64 s.t) = (A', some x)) (ht : askTerm { s with A := A' } σ = .ok (e, σ))
    (hf : askFar x s.c = false) (h0 : e ≠ 0) (hr : σ.store.resBit e = true) :
    rAsk P s v σ = (match σ.hm.ask.get? (askPlace x) with
      | none => rKept { s with A := A' } v (withAsk σ (σ.hm.ask.insert (askPlace x) ⟨s.t, e, A'.nodesUp s.a (s.sb - s.a)⟩))
      | some q' =>
        if q'.c = s.t ∧ q'.args = A'.nodesUp s.a (s.sb - s.a) then
          if q'.e = e then rKept { s with A := A' } v σ else
          (askGot (probeU P.fe P.eager .whnf q'.e) >>= fun
            | some w => pure (.stopT, { s with A := A', t := w, a := s.sb })
            | none => putAsk (askPlace x) ⟨s.t, e, A'.nodesUp s.a (s.sb - s.a)⟩ >>= fun _ => rKept { s with A := A' } v) σ
        else rKept { s with A := A' } v (withAsk σ (σ.hm.ask.insert (askPlace x) ⟨s.t, e, A'.nodesUp s.a (s.sb - s.a)⟩))) := by
  unfold rAsk
  rw [runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl)]
  dsimp only
  rw [hh]
  dsimp only
  rw [ite_eq_right (by rw [hf]; decide), runBind ht, ite_eq_right h0, ite_eq_right (by rw [hr]; decide)]
  unfold rAskAt
  rw [runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl)]
  dsimp only
  cases σ.hm.ask.get? (askPlace x) with
  | none => rfl
  | some q' =>
    dsimp only
    split
    · split <;> rfl
    · rfl

/-- **The place holds the state from the same term**: the kept value goes on. -/
theorem rAsk_self {x : BitVec 64} (hh : askHash σ.store s.A s.a (s.sb - s.a) (BitVec.ofNat 64 s.t) = (A', some x)) (ht : askTerm { s with A := A' } σ = .ok (e, σ))
    (hf : askFar x s.c = false) (h0 : e ≠ 0) (hr : σ.store.resBit e = true) (hg : σ.hm.ask.get? (askPlace x) = some ⟨s.t, e, A'.nodesUp s.a (s.sb - s.a)⟩) :
    rAsk P s v σ = rKept { s with A := A' } v σ := by
  rw [rAsk_ask hh ht hf h0 hr, hg]
  dsimp only
  rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl]

/-- **A HIT**: the place holds the state from the term `e₀`, whose kept answer is `r`. -/
theorem rAsk_hit {x : BitVec 64} {e₀ r : Handle} (hh : askHash σ.store s.A s.a (s.sb - s.a) (BitVec.ofNat 64 s.t) = (A', some x))
    (ht : askTerm { s with A := A' } σ = .ok (e, σ)) (hf : askFar x s.c = false) (h0 : e ≠ 0) (hr : σ.store.resBit e = true)
    (hg : σ.hm.ask.get? (askPlace x) = some ⟨s.t, e₀, A'.nodesUp s.a (s.sb - s.a)⟩) (hne : e₀ ≠ e) (hp : probeU P.fe P.eager .whnf e₀ σ = .ok (some r, σ)) :
    rAsk P s v σ = .ok ((.stopT, { s with A := A', t := r, a := s.sb }), σ.asked) := by
  rw [rAsk_ask hh ht hf h0 hr, hg]
  dsimp only
  rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right hne, runBind (askGot_some hp)]
  rfl

/-- **The state is written at its place, and the kept value goes on**: the place holds no record of this state, or one from another term without an answer. -/
theorem rAsk_new {x : BitVec 64} (hh : askHash σ.store s.A s.a (s.sb - s.a) (BitVec.ofNat 64 s.t) = (A', some x)) (ht : askTerm { s with A := A' } σ = .ok (e, σ))
    (hf : askFar x s.c = false) (h0 : e ≠ 0) (hr : σ.store.resBit e = true)
    (hg : ∀ e₀, σ.hm.ask.get? (askPlace x) = some ⟨s.t, e₀, A'.nodesUp s.a (s.sb - s.a)⟩ → e₀ ≠ e ∧ probeU P.fe P.eager .whnf e₀ σ = .ok (none, σ)) :
    rAsk P s v σ = rKept { s with A := A' } v (withAsk σ (σ.hm.ask.insert (askPlace x) ⟨s.t, e, A'.nodesUp s.a (s.sb - s.a)⟩)) := by
  rw [rAsk_ask hh ht hf h0 hr]
  cases hq : σ.hm.ask.get? (askPlace x) with
  | none => rfl
  | some q' =>
    obtain ⟨c', e', as'⟩ := q'
    dsimp only
    by_cases hs : c' = s.t ∧ as' = A'.nodesUp s.a (s.sb - s.a)
    · obtain ⟨rfl, rfl⟩ := hs
      obtain ⟨g1, g2⟩ := hg e' hq
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right g1, runBind (askGot_none g2)]
      rfl
    · rw [ite_eq_right hs]

end

/-! ## The ends, at the machine -/

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {t : MachineData} {b : BitVec 64} {M : Except Stop ((Handle × Bool) × RState)}

/-- **The way behind the hash**: the slots filled, the store as it was, the walk's table untouched. -/
theorem ask_way {g : G W} {q₀ q : MachineData} (h : Facts L hs K C wm n y t b M .disp g q₀) {A' : Area} {o : Option (BitVec 64)}
    (hh : askHash g.σ.store g.s.A g.s.a (g.s.sb - g.s.a) (BitVec.ofNat 64 g.s.t) = (A', o)) {σ' : RState} {x' : KImg (KView.withEnv W)} {φ' : Nat}
    (hst : σ'.store = g.σ.store) (h1 : q.regs.rbp.toBitVec = b) (h2 : q.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64) (h3 : q.df = false)
    (h4 : q.regs.r14 = t.regs.r14) (h5 : q.regs.r15 = t.regs.r15) (hrep : KRep (KView.withEnv W) y.fe x' σ') (hgeo : KGeom (KView.withEnv W) g.x x')
    (hφ : φ' ≤ g.φ) (hpads : KPadsKept g.σ.store g.σ.store g.x.img x'.img) (hgen : wm.gen x'.kept = wm.gen g.x.kept) (hwalk : wm.walk x'.kept = wm.walk g.x.kept) :
    Way wm y t b g { s := { g.s with A := A' }, σ := σ', x := x', φ := φ', w := g.w } q := by
  have hs := h.safe
  have ha := (askHash_area g.σ.store g.s.a (g.s.sb - g.s.a) (BitVec.ofNat 64 g.s.t) hs.wf (by have := hs.a; have := hs.sb; lia)).2.2.2
  rw [hh] at ha
  have hn : NoteOK wm g.s.sb g.w.nt g.s.A g.σ.store g.x.kept := h.note
  exact ⟨h1, h2, h3, h4, h5, hrep, hgeo, by rw [hst]; exact Store.Ext.refl _, hφ, by rw [hst]; exact hpads,
    by rw [hst]; exact hn.step (fun i _ hi => ha i hi) hgen hwalk h.rep.1.wf2 h.rep.1.wf2 (Store.Ext.refl _)⟩

omit [XHost] in
/-- The header at `wm_run__stop_t` behind the hash: no word has been written. -/
theorem hw_stopT {P : WmP} {s : MS} {w : HW} (h : HwOK P b .disp s w) {A' : Area} (hnx : A'.nx = s.A.nx) (r : Handle) :
    HwOK P b .stopT { s with A := A', t := r, a := s.sb } w where
  d := h.d
  want := h.want
  sn := h.sn
  i := h.i
  mode := h.mode
  rk := h.rk
  sb := fun _ => h.sb (by decide)
  nx := fun _ => by show w.nx = _; rw [h.nx (by decide), hnx]
  c := fun _ => .inl ((h.c (by decide)).resolve_right fun x => x.1)
  u := fun _ => .inl ((h.u (by decide)).resolve_right fun x => absurd x.1 (by decide))
  l := fun h' => nomatch h'

/-- **A HIT, WHOLE**: what the text has done when it stands at `wm_run__stop_t` with the kept answer `r` of the term from which the state was met. -/
theorem hit_did {g : G W} {q₀ q : MachineData} (h : Facts L hs K C wm n y t b M .disp g q₀) {c us v e e₀ r : Handle} (ha : AskAt (runP K C n y) g.s g.σ c us v)
    {A' : Area} {x : BitVec 64} (hh : askHash g.σ.store g.s.A g.s.a (g.s.sb - g.s.a) (BitVec.ofNat 64 g.s.t) = (A', some x))
    (ht : askTerm { g.s with A := A' } g.σ = .ok (e, g.σ)) (hf : askFar x g.s.c = false) (he0 : e ≠ 0)
    (hr : g.σ.store.resBit e = true) (hg : g.σ.hm.ask.get? (askPlace x) = some ⟨g.s.t, e₀, A'.nodesUp g.s.a (g.s.sb - g.s.a)⟩) (hne : e₀ ≠ e)
    (hp : probeU y.fe y.e .whnf e₀ g.σ = .ok (some r, g.σ)) (hlive : LiveE g.σ.store r) {x' : KImg (KView.withEnv W)} {φ' : Nat}
    (hw : Way wm y t b g { s := { g.s with A := A' }, σ := g.σ.asked, x := x', φ := φ', w := g.w } q)
    (hbx : q.regs.rbx.toBitVec = BitVec.ofNat 64 r) (h13 : q.regs.r13.toBitVec = g.w.sb) (h12 : q.regs.r12.toBitVec = slotAt b g.s.e) :
    Did L K C wm n y t b .disp g .stopT { s := { g.s with A := A', t := r, a := g.s.sb }, σ := g.σ.asked, x := x', φ := φ', w := g.w } q := by
  have hsf := h.safe
  have hnx := (askHash_area g.σ.store g.s.a (g.s.sb - g.s.a) (BitVec.ofNat 64 g.s.t) hsf.wf (by have := hsf.a; have := hsf.sb; lia)).2.2.1
  rw [hh] at hnx
  have hstep : wmStepF2 L (runP K C n y) .disp g.s g.σ = .ok ((.stopT, { g.s with A := A', t := r, a := g.s.sb }), g.σ.asked) := by
    rw [ha.step]
    exact rAsk_hit hh ht hf he0 hr hg hne hp
  exact (hw.upd { g.s with A := A', t := r, a := g.s.sb } g.w rfl rfl rfl rfl rfl hw.note).did (by decide) (by decide) hstep hlive
    ⟨hbx, by rw [h13]; exact h.hw.sb (by decide), h12⟩ (hw_stopT h.hw hnx r)

end

end ConLecheX86.F2.Prove.Head
