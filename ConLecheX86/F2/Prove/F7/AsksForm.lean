import ConLecheX86.F2.Prove.F7.StkView
import ConLecheX86.F2.Prove.F7.KCallF
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.Head.KForm
import ConLecheX86.F2.Prove.Head.RangeK
import ConLecheX86.Prove.Kept.Tail
import ConLecheX86.M3a.Asks

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (KSig KnotWords)
open ConLecheX86.F2.Prove.Head (rmCQ)

namespace ConLecheX86.F2.Prove.F7.AsksForm

variable [XHost]

def CountJump (l X : Int64) : Prop :=
  ∀ (t : MachineData) (w : BitVec 64) (F : SepProp) (Q : MachineState → Prop), WrOK (t.regs.r14.toBitVec + 3768#64) 8 →
    t.dmem ⊨ ((t.regs.r14.toBitVec + 3768#64) ↦₆₄ w) ∗ F →
    (∀ s : MachineData, s.regs = t.regs → s.df = t.df → Kept t s → s.dmem ⊨ ((t.regs.r14.toBitVec + 3768#64) ↦₆₄ (w + 1#64)) ∗ F → Runs X s Q) → Runs l t Q

def up (w : HmWords) : HmWords := { w with deepSeen := w.deepSeen + 1#64 }

def HRest (S : BitVec 64) (w : HmWords) : SepProp :=
  ((S + 3744#64) ↦₃₂ w.mqPlace) ∗ ((S + 3748#64) ↦₃₂ (0#32 : BitVec 32)) ∗ ((S + 3760#64) ↦₆₄ w.deepOpen) ∗
    ((S + 3824#64) ↦₆₄ w.mqGate) ∗ ((S + 3832#64) ↦₆₄ w.mqCred) ∗ ((S + 3848#64) ↦₆₄ w.headOn) ∗ ((S + 3752#64) ↦₆₄ w.sumOff)

omit [XHost] in
theorem cells_cnt (S : BitVec 64) (w : HmWords) : ConLecheX86.Hand.Kept.HmW.cells S w = (((S + 3768#64) ↦₆₄ w.deepSeen) ∗ HRest S w) := by
  unfold ConLecheX86.Hand.Kept.HmW.cells HRest
  ac_rfl

variable {W : KView} (hs : W.Stk)

def cnt (x : KImg (KView.withEnv W)) : KImg (KView.withEnv W) := hs.setSws x (up (hs.sws x))

theorem krep_cnt {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} (h : KRep (KView.withEnv W) fe x σ) : KRep (KView.withEnv W) fe (cnt hs x) σ.asked := by
  have e : σ.asked = { σ with hm := { σ.hm with w := up (hs.sws x) } } := by
    rw [← hs.krep_sw h]; rfl
  rw [e]
  exact hs.krep_setSws _ h

theorem kcells_split (S B : BitVec 64) (x : KImg (KView.withEnv W)) :
    KCells (KView.withEnv W) S B x = (((S + 3768#64) ↦₆₄ (hs.sws x).deepSeen) ∗ (HRest S (hs.sws x) ∗ hs.kRestSw S B x)) := by
  rw [hs.kcells_sw, cells_cnt]; ac_rfl

theorem kcells_cnt (S B : BitVec 64) (x : KImg (KView.withEnv W)) :
    KCells (KView.withEnv W) S B (cnt hs x) = (((S + 3768#64) ↦₆₄ ((hs.sws x).deepSeen + 1#64)) ∗ (HRest S (hs.sws x) ∗ hs.kRestSw S B x)) := by
  rw [cnt, hs.kcells_setSws, cells_cnt]
  show hs.kRestSw S B x ∗ (((S + 3768#64) ↦₆₄ ((hs.sws x).deepSeen + 1#64)) ∗ HRest S (hs.sws x)) = _
  ac_rfl

theorem kgeom_cnt {x x' : KImg (KView.withEnv W)} (h : KGeom (KView.withEnv W) (cnt hs x) x') : KGeom (KView.withEnv W) x x' := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := h
  obtain ⟨-, -, -, -, l5⟩ := hs.kgeom_setSws (up (hs.sws x)) (KGeom.refl x)
  exact ⟨k1, k2, k3, k4, W.keptGeom_trans l5 k5⟩

def RegsStay {α β : Type} (sg : KSig α β) : Prop := ∀ (σ : RState) (a : α) (t t' : MachineData), t'.regs = t.regs → sg.regs σ a t → sg.regs σ.asked a t'

theorem ends_of {t s : MachineData} (hr : s.regs = t.regs) (hk : Kept t s) (a : Int64) (s' : MachineData) (h : ConLecheX86.Prove.Exit.GiveUpAt s.noMem a s') :
    ConLecheX86.Prove.Exit.GiveUpAt t.noMem a s' := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := h
  refine ⟨e1, ?_, ?_, e4, ⟨e5.1.trans hk.1, e5.2.1.trans hk.2.1, e5.2.2.1.trans hk.2.2.1, e5.2.2.2.trans hk.2.2.2⟩⟩
  · refine e2.trans ?_; show s.regs.r14 = t.regs.r14; rw [hr]
  · refine e3.trans ?_; show s.regs.r15 = t.regs.r15; rw [hr]

section Forms
variable {α β : Type} {sg : KSig α β} {m : α → EnvV → Bool → RM β} {n d : Nat} {l X : Int64}

theorem count_Q {pf pf' : EnvV → RState → KImg (KView.withEnv W) → α → Prop}
    {qf qf' : α → RState → KImg (KView.withEnv W) → Nat → β → RState → KImg (KView.withEnv W) → Nat → Prop}
    (hj : CountJump l X) (hsg : RegsStay sg) (hp : ∀ fe σ x a, pf' fe σ x a → pf fe σ.asked (cnt hs x) a)
    (hq : ∀ a σ x φ v σ' x' φ', qf a σ.asked (cnt hs x) φ v σ' x' φ' → qf' a σ x φ v σ' x' φ') (hd : d ≤ 2 ^ 64)
    (hT : (rmCQ (KView.withEnv W) sg pf qf m n).Meets d X) : (rmCQ (KView.withEnv W) sg pf' qf' (fun a fe e => asks (m a fe e)) n).Meets d l := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap hd hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9⟩ := hargs
  obtain ⟨ha, hxc, har⟩ := hacc
  have h1' : t.regs.r14.toBitVec = y.S := h1
  have hW : WrOK (t.regs.r14.toBitVec + 3768#64) 8 := by
    rw [h1']; exact WrOK.within ha.1.1 (by rw [show y.S + 3768#64 - y.S = 3768#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  refine hj t (hs.sws y.x).deepSeen ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗
    ((HRest y.S (hs.sws y.x) ∗ hs.kRestSw y.S y.B y.x) ∗ KnotWords y.S y.lim y.φ y.e ∗ sg.xcells y.a ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R) _ hW ?_
    fun s hr hdf' hk hm => ?_
  · rw [h1']
    refine Satisfies.mono (Entails.of_eq ?_) hmem
    show (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗
      ((KCells (KView.withEnv W) y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ sg.xcells y.a ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R) = _
    rw [kcells_split hs]; ac_rfl
  · have er : s.regs.rsp = t.regs.rsp := by rw [hr]
    have hsv : Kraken.X64.SysV.SavedRegs t s := by unfold Kraken.X64.SysV.SavedRegs; rw [hr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine hT.use (x := { y with x := cnt hs y.x, σ := y.σ.asked }) (R := R) (ra := ra) ?_ ?_ ?_ ?_ (fun st hst => Eventually.done _ ?_)
    · refine ConLecheX86.Prove.Kept.Tail.call_of_heap (by unfold Kraken.X64.Stack.EntryAligned at hal ⊢; rw [er]; exact hal) (hdf'.trans hdf) hd ?_
      rw [er]
      refine Satisfies.mono (Entails.of_eq ?_) hm
      show _ = (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗
        ((KCells (KView.withEnv W) y.S y.B (cnt hs y.x) ∗ KnotWords y.S y.lim y.φ y.e ∗ sg.xcells y.a ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)
      rw [er, h1', kcells_cnt hs]; ac_rfl
    · refine ⟨⟨?_, ?_, hsg _ _ t.noMem s.noMem hr h3, krep_cnt hs h4, h5, h6, h7, ?_⟩, hp _ _ _ _ h9⟩
      · show s.regs.r14.toBitVec = y.S; rw [hr]; exact h1
      · show s.regs.r15.toBitVec = y.B; rw [hr]; exact h2
      · show y.lo.toNat + sg.need ≤ s.regs.rsp.toBitVec.toNat; rw [er]; exact h8
    · exact ⟨hs.kacc_setSws _ ha, hxc, by show StackArea y.lo s.regs.rsp.toBitVec; rw [er]; exact har⟩
    · show StackAt d s.regs.rsp.toBitVec; rw [er]; exact hstk
    · refine ConLecheX86.Prove.Kept.Tail.outcome_tail (F := emp) (R := R) (by rw [emp_sepConj]; exact hst) er hsv hk ?_ (fun _ h => h) fun a s' he => ends_of hr hk a s' he
      intro s'
      rw [sepConj_emp]
      refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' => sepExists_elim fun φ' => pure_elim fun h => ?_
      obtain ⟨⟨g1, g2, g3, g4, g5, g6, g7⟩, g8⟩ := h
      refine Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x' (Entails.sepExists_right φ'
        (entails_trans (Entails.of_eq ?_) (pure_intro ⟨⟨g1, g2, g3, kgeom_cnt hs g4, g5, g6, g7⟩, hq _ _ _ _ _ _ _ _ g8⟩)))))
      show KCells (KView.withEnv W) y.S y.B x' ∗ KnotWords y.S y.lim φ' y.e ∗ sg.xcells y.a ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) = _
      rw [er]

theorem rmCQ_pre {V : KView} {pf : EnvV → RState → KImg V → α → Prop} {c : Contract (KArgs V α)}
    (hc : c = { rmC V sg m n with args := fun a t => (rmC V sg m n).args a t ∧ pf a.fe a.σ a.x a.a }) :
    (rmCQ V sg pf (fun _ _ _ _ _ _ _ _ => True) m n).Meets d l ↔ c.Meets d l := by
  subst hc
  constructor
  · intro h
    refine Contract.Meets.refine h fun y t _ R hg ha _ => ⟨y, emp, ?_, hg, ha, fun s => ?_, fun _ h => h, fun _ _ h => h⟩
    · rw [sepConj_emp]; exact entails_refl _
    · rw [sepConj_emp]
      refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' => sepExists_elim fun φ' => pure_elim fun h => ?_
      exact Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x' (Entails.sepExists_right φ' (pure_intro h.1))))
  · intro h
    refine Contract.Meets.refine h fun y t _ R hg ha _ => ⟨y, emp, ?_, hg, ha, fun s => ?_, fun _ h => h, fun _ _ h => h⟩
    · rw [sepConj_emp]; exact entails_refl _
    · rw [sepConj_emp]
      refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' => sepExists_elim fun φ' => pure_elim fun h => ?_
      exact Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x' (Entails.sepExists_right φ' (pure_intro ⟨h, trivial⟩))))

theorem count_P {pf pf' : EnvV → RState → KImg (KView.withEnv W) → α → Prop} (hj : CountJump l X) (hsg : RegsStay sg)
    (hp : ∀ fe σ x a, pf' fe σ x a → pf fe σ.asked (cnt hs x) a) (hd : d ≤ 2 ^ 64)
    (hT : Contract.Meets { rmC (KView.withEnv W) sg m n with args := fun a t => (rmC (KView.withEnv W) sg m n).args a t ∧ pf a.fe a.σ a.x a.a } d X) :
    Contract.Meets { rmC (KView.withEnv W) sg (fun a fe e => asks (m a fe e)) n with
      args := fun a t => (rmC (KView.withEnv W) sg (fun a fe e => asks (m a fe e)) n).args a t ∧ pf' a.fe a.σ a.x a.a } d l :=
  (rmCQ_pre rfl).mp (count_Q hs hj hsg hp (fun _ _ _ _ _ _ _ _ h => h) hd ((rmCQ_pre rfl).mpr hT))

include hs in
theorem count_F {xi : α → KImg (KView.withEnv W) → Prop} {xf : α → EnvV → RState → Prop} (hj : CountJump l X) (hsg : RegsStay sg)
    (hxi : ∀ a x, xi a x → xi a (cnt hs x)) (hxf : ∀ a fe σ, xf a fe σ → xf a fe σ.asked) (hd : d ≤ 2 ^ 64) (hT : (rmCF (KView.withEnv W) sg xi xf m n).Meets d X) :
    (rmCF (KView.withEnv W) sg xi xf (fun a fe e => asks (m a fe e)) n).Meets d l := by
  have h2 := count_P hs hj hsg (m := m) (n := n) (pf := fun fe σ x a => xi a x ∧ xf a fe σ) (pf' := fun fe σ x a => xi a x ∧ xf a fe σ)
    (fun fe σ x a h => ⟨hxi a x h.1, hxf a fe σ h.2⟩) hd (fun y R ra t hc hg ha hst => hT y R ra t hc ⟨⟨hg.1, hg.2.1⟩, hg.2.2⟩ ha hst)
  exact fun y R ra t hc hg ha hst => h2 y R ra t hc ⟨hg.1.1, hg.1.2, hg.2⟩ ha hst

end Forms

end ConLecheX86.F2.Prove.F7.AsksForm
