import ConLecheX86.F2.Prove.F7.AsksCode
import ConLecheX86.F2.Prove.F7.StkView
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.Prove.Kept.Tail
import ConLecheX86.M3a.Asks
import ConLecheX86.F2.Store.Height
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.Prove.Walk.LiftModel
import X86WP.Loop.Tactic
import X86WP.Heap.FldSimp
import ConLecheX86.F2.Store.WordsAt2
import AsmRead

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (KSig)

namespace ConLecheX86.F2.Prove.F7.Asks

variable [XHost]

def rmG {α β : Type} (V : KView) (sg : KSig α β) (xa : KArgs V α → Prop) (m : α → EnvV → Bool → RM β) (n : Nat) : Contract (KArgs V α) :=
  { rmC V sg m n with args := fun a t => (rmC V sg m n).args a t ∧ xa a }

theorem rmG_iff {α β : Type} {V : KView} {sg : KSig α β} {m : α → EnvV → Bool → RM β} {n d : Nat} {l : Int64} :
    (rmG V sg (fun _ => True) m n).Meets d l ↔ (rmC V sg m n).Meets d l :=
  ⟨fun h a R ra t hc hg ha hs => h a R ra t hc ⟨hg, trivial⟩ ha hs, fun h a R ra t hc hg ha hs => h a R ra t hc hg.1 ha hs⟩

variable {W : KView} (hs : W.Stk) {α β : Type}

def up (w : HmWords) : HmWords := { w with deepSeen := w.deepSeen + 1#64 }

omit [XHost] in
theorem cells_up (S : BitVec 64) (w : HmWords) : ConLecheX86.Hand.Kept.HmW.cells S (up w) =
    ((((S + 3744#64) ↦₃₂ w.mqPlace) ∗ ((S + 3748#64) ↦₃₂ (0#32 : BitVec 32))) ∗ ((S + 3760#64) ↦₆₄ w.deepOpen) ∗
      ((S + 3768#64) ↦₆₄ (w.deepSeen + 1#64)) ∗ ((S + 3824#64) ↦₆₄ w.mqGate) ∗ ((S + 3832#64) ↦₆₄ w.mqCred) ∗ ((S + 3848#64) ↦₆₄ w.headOn) ∗ ((S + 3752#64) ↦₆₄ w.sumOff)) := rfl

def counted (y : KArgs (KView.withEnv W) α) : KArgs (KView.withEnv W) α := { y with x := hs.setSws y.x (up (hs.sws y.x)), σ := y.σ.asked }

theorem krep_counted {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} (h : KRep (KView.withEnv W) fe x σ) :
    KRep (KView.withEnv W) fe (hs.setSws x (up (hs.sws x))) σ.asked := by
  have e : σ.asked = { σ with hm := { σ.hm with w := up (hs.sws x) } } := by
    rw [← hs.krep_sw h]; rfl
  rw [e]
  exact hs.krep_setSws _ h

def RegsStay (sg : KSig α β) : Prop := ∀ (σ : RState) (a : α) (t t' : MachineData), t'.regs = t.regs → sg.regs σ a t → sg.regs σ.asked a t'

def cuts (l : String) (sg : KSig α β) (xa : KArgs (KView.withEnv W) α → Prop) (m : α → EnvV → Bool → RM β) (n d : Nat) (y : KArgs (KView.withEnv W) α) (R : SepProp)
    (ra : Int64) (t : MachineData) : Cuts Unit where
  lab _ := l
  pre _ := fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ Kraken.X64.Stack.EntryAligned s ∧
    (rmG (KView.withEnv W) sg xa m n).args y s.noMem ∧ (rmG (KView.withEnv W) sg xa m n).acc y s.noMem ∧ StackOK d s
  mem _ := fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗
    ((hs.kRestSw s.regs.r14.toBitVec y.B y.x ∗ ConLecheX86.Hand.Kept.HmW.cells s.regs.r14.toBitVec (hs.sws y.x)) ∗
      ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗ sg.xcells y.a ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)
  meas _ := fun _ => 1

theorem jump_out {sg : KSig α β} {xa xa' : KArgs (KView.withEnv W) α → Prop} {m : α → EnvV → Bool → RM β} {n d : Nat} {X : Int64}
    (hT : (rmG (KView.withEnv W) sg xa m n).Meets d X) (hsg : RegsStay sg) (hxa : ∀ y, xa' y → xa (counted hs y)) (hd : d ≤ 2 ^ 64)
    {M : α → EnvV → Bool → RM β} {y : KArgs (KView.withEnv W) α} {R : SepProp} {ra : Int64} {t s0 s : MachineData}
    (hM : M y.a y.fe y.e y.σ = m y.a y.fe y.e y.σ.asked)
    (hrsp0 : s0.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s0) (hkept0 : Kept t s0) (hal : Kraken.X64.Stack.EntryAligned s0)
    (hargs : (rmG (KView.withEnv W) sg xa' M n).args y s0.noMem)
    (hacc : (rmG (KView.withEnv W) sg xa' M n).acc y s0.noMem) (hstk : StackOK d s0)
    (hregs : s.regs = s0.regs) (hdf : s.df = false) (hk : Kept s0 s)
    (hm : s.dmem ⊨ (s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s0.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗
      ((hs.kRestSw y.S y.B y.x ∗ ConLecheX86.Hand.Kept.HmW.cells y.S (up (hs.sws y.x))) ∗
        ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗ sg.xcells y.a ∗ memRegion y.lo (s0.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R) :
    Runs X s ((rmG (KView.withEnv W) sg xa' M n).Outcome d y R ra t) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9⟩ := hargs
  obtain ⟨ha, hxc, har⟩ := hacc
  have er : s.regs.rsp = s0.regs.rsp := by rw [hregs]
  refine hT.use (x := counted hs y) (R := R) (ra := ra) ?_ ?_ ?_ ?_ (fun st hst => Eventually.done _ ?_)
  · refine ConLecheX86.Prove.Kept.Tail.call_of_heap (by unfold Kraken.X64.Stack.EntryAligned at hal ⊢; rw [er]; exact hal) hdf hd ?_
    rw [er]
    show s.dmem ⊨ (s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s0.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗
      ((KCells (KView.withEnv W) y.S y.B (hs.setSws y.x (up (hs.sws y.x))) ∗ ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗ sg.xcells y.a ∗
        memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)
    rw [er, hs.kcells_setSws]
    exact hm
  · refine ⟨⟨?_, ?_, hsg _ _ s0.noMem s.noMem hregs h3, krep_counted hs h4, h5, h6, h7, ?_⟩, hxa y h9⟩
    · show s.regs.r14.toBitVec = y.S; rw [hregs]; exact h1
    · show s.regs.r15.toBitVec = y.B; rw [hregs]; exact h2
    · show y.lo.toNat + sg.need ≤ s.regs.rsp.toBitVec.toNat; rw [er]; exact h8
  · exact ⟨hs.kacc_setSws _ ha, hxc, by show StackArea y.lo s.regs.rsp.toBitVec; rw [er]; exact har⟩
  · show StackAt d s.regs.rsp.toBitVec; rw [er]; exact hstk
  · have hsv : Kraken.X64.SysV.SavedRegs t s := by
      unfold Kraken.X64.SysV.SavedRegs at hsaved ⊢; rw [hregs]; exact hsaved
    have hkt : Kept t s := ⟨hk.1.trans hkept0.1, hk.2.1.trans hkept0.2.1, hk.2.2.1.trans hkept0.2.2.1, hk.2.2.2.trans hkept0.2.2.2⟩
    refine ConLecheX86.Prove.Kept.Tail.outcome_tail (F := emp) (R := R) (by rw [emp_sepConj]; exact hst) (er.trans hrsp0) hsv hkt ?_ (fun _ h => h) ?_
    · intro s'
      rw [sepConj_emp]
      refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' => sepExists_elim fun φ' => pure_elim fun h => ?_
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
      refine fun h0 hh0 => ⟨v, σ', x', φ', (?_ : _ ⊢ _) h0 hh0⟩
      refine entails_trans ?_ (pure_intro ⟨hM.trans g1, g2, g3, ?_, g5, g6, g7⟩)
      rotate_left
      · obtain ⟨k1, k2, k3, k4, k5⟩ := g4
        obtain ⟨-, -, -, -, l5⟩ := hs.kgeom_setSws (up (hs.sws y.x)) (KGeom.refl y.x)
        exact ⟨k1, k2, k3, k4, W.keptGeom_trans l5 k5⟩
      · have : (s.noMem.regs.rsp.toBitVec.toNat) = t.noMem.regs.rsp.toBitVec.toNat := by
          show s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat; rw [er, hrsp0]
        rw [this]
        exact Entails.refl _
    · intro a s' he
      obtain ⟨e1, e2, e3, e4, e5⟩ := he
      refine ⟨e1, ?_, ?_, e4, ?_⟩
      · exact e2.trans hsv.2.2.2.2.1
      · exact e3.trans hsv.2.2.2.2.2
      · exact ⟨e5.1.trans hkt.1, e5.2.1.trans hkt.2.1, e5.2.2.1.trans hkt.2.2.1, e5.2.2.2.trans hkt.2.2.2⟩

theorem stay_out {sg : KSig α β} {xa xa' : KArgs (KView.withEnv W) α → Prop} {m M : α → EnvV → Bool → RM β} {n d : Nat} {X : Int64}
    (hT : (rmG (KView.withEnv W) sg xa m n).Meets d X) (hsg : ∀ (σ : RState) (a : α) (t t' : MachineData), t'.regs = t.regs → sg.regs σ a t → sg.regs σ a t')
    (hxa : ∀ y, xa' y → xa y) (hd : d ≤ 2 ^ 64)
    {y : KArgs (KView.withEnv W) α} {R : SepProp} {ra : Int64} {t s0 s : MachineData}
    (hM : M y.a y.fe y.e y.σ = m y.a y.fe y.e y.σ)
    (hrsp0 : s0.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s0) (hkept0 : Kept t s0) (hal : Kraken.X64.Stack.EntryAligned s0)
    (hargs : (rmG (KView.withEnv W) sg xa' M n).args y s0.noMem) (hacc : (rmG (KView.withEnv W) sg xa' M n).acc y s0.noMem) (hstk : StackOK d s0)
    (hregs : s.regs = s0.regs) (hdf : s.df = false) (hk : Kept s0 s)
    (hm : s.dmem ⊨ (s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s0.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗
      (KCells (KView.withEnv W) y.S y.B y.x ∗
        ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗ sg.xcells y.a ∗ memRegion y.lo (s0.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R) :
    Runs X s ((rmG (KView.withEnv W) sg xa' M n).Outcome d y R ra t) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9⟩ := hargs
  obtain ⟨ha, hxc, har⟩ := hacc
  have er : s.regs.rsp = s0.regs.rsp := by rw [hregs]
  refine hT.use (x := y) (R := R) (ra := ra) ?_ ?_ ?_ ?_ (fun st hst => Eventually.done _ ?_)
  · refine ConLecheX86.Prove.Kept.Tail.call_of_heap (by unfold Kraken.X64.Stack.EntryAligned at hal ⊢; rw [er]; exact hal) hdf hd ?_
    rw [er]
    show s.dmem ⊨ (s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s0.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗
      ((KCells (KView.withEnv W) y.S y.B y.x ∗ ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗ sg.xcells y.a ∗
        memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)
    rw [er]
    exact hm
  · refine ⟨⟨?_, ?_, hsg _ _ s0.noMem s.noMem hregs h3, h4, h5, h6, h7, ?_⟩, hxa y h9⟩
    · show s.regs.r14.toBitVec = y.S; rw [hregs]; exact h1
    · show s.regs.r15.toBitVec = y.B; rw [hregs]; exact h2
    · show y.lo.toNat + sg.need ≤ s.regs.rsp.toBitVec.toNat; rw [er]; exact h8
  · exact ⟨ha, hxc, by show StackArea y.lo s.regs.rsp.toBitVec; rw [er]; exact har⟩
  · show StackAt d s.regs.rsp.toBitVec; rw [er]; exact hstk
  · have hsv : Kraken.X64.SysV.SavedRegs t s := by
      unfold Kraken.X64.SysV.SavedRegs at hsaved ⊢; rw [hregs]; exact hsaved
    have hkt : Kept t s := ⟨hk.1.trans hkept0.1, hk.2.1.trans hkept0.2.1, hk.2.2.1.trans hkept0.2.2.1, hk.2.2.2.trans hkept0.2.2.2⟩
    refine ConLecheX86.Prove.Kept.Tail.outcome_tail (F := emp) (R := R) (by rw [emp_sepConj]; exact hst) (er.trans hrsp0) hsv hkt ?_ (fun _ h => h) ?_
    · intro s'
      rw [sepConj_emp]
      refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' => sepExists_elim fun φ' => pure_elim fun h => ?_
      obtain ⟨g1, g2⟩ := h
      refine fun h0 hh0 => ⟨v, σ', x', φ', (?_ : _ ⊢ _) h0 hh0⟩
      refine entails_trans ?_ (pure_intro ⟨hM.trans g1, g2⟩)
      have : (s.noMem.regs.rsp.toBitVec.toNat) = t.noMem.regs.rsp.toBitVec.toNat := by
        show s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat; rw [er, hrsp0]
      rw [this]
      exact Entails.refl _
    · intro a s' he
      obtain ⟨e1, e2, e3, e4, e5⟩ := he
      exact ⟨e1, e2.trans hsv.2.2.2.2.1, e3.trans hsv.2.2.2.2.2, e4,
        ⟨e5.1.trans hkt.1, e5.2.1.trans hkt.2.1, e5.2.2.1.trans hkt.2.2.1, e5.2.2.2.trans hkt.2.2.2⟩⟩

theorem meets_of_region {l : String} {sg : KSig α β} {xa : KArgs (KView.withEnv W) α → Prop} {m : α → EnvV → Bool → RM β} {n d : Nat} (hd : d ≤ 2 ^ 64)
    (h : ∀ y R ra t, (cuts hs l sg xa m n d y R ra t).Region ((rmG (KView.withEnv W) sg xa m n).Outcome d y R ra t) ()) :
    (rmG (KView.withEnv W) sg xa m n).Meets d (Kraken.Labels.label! l) := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap hd hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  refine (cuts hs l sg xa m n d y R ra t).runs_label (fun _ => h y R ra t) () rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ ?_
  show SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗
    ((hs.kRestSw t.regs.r14.toBitVec y.B y.x ∗ ConLecheX86.Hand.Kept.HmW.cells t.regs.r14.toBitVec (hs.sws y.x)) ∗
      ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗ sg.xcells y.a ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R) t.dmem
  rw [show t.regs.r14.toBitVec = y.S from hargs.1.1, ← hs.kcells_sw]
  exact hmem

section Jumps
variable {k n d : Nat} {sg : KSig α β} {xa xa' : KArgs (KView.withEnv W) α → Prop} {m : α → EnvV → Bool → RM β} (hsg : RegsStay sg)
  (hxa : ∀ y, xa' y → xa (counted hs y)) (hd : d ≤ 2 ^ 64)
include hsg hxa hd

theorem asks_inst_lr_of (hk : XInfixAt codeInstLr k) (hT : (rmG (KView.withEnv W) sg xa m n).Meets d (Kraken.Labels.label! "inst_lr")) :
    (rmG (KView.withEnv W) sg xa' (fun a fe e => asks (m a fe e)) n).Meets d (Kraken.Labels.label! "asks_inst_lr") :=
  meets_of_region hs hd fun y R ra t => by
    xenter hk
    obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hstk⟩ := hpre
    have h14 : s.regs.r14.toBitVec = y.S := hargs.1.1
    have hSw := hacc.1.1.1
    rw [← h14] at hSw
    have hSr := RdOK.of_wr hSw
    unfold ConLecheX86.Hand.Kept.HmW.cells
    xrun hk
    refine exit_runs fun m' hm => Runs.mono (jump_out hs hT hsg hxa hd rfl hsp hsaved hkept hal hargs hacc hstk rfl hdf ⟨rfl, rfl, rfl, rfl⟩ ?_) fun _ h => Or.inl h
    rw [h14] at hm
    rw [cells_up]
    xsep hm

theorem asks_const_val_of (hk : XInfixAt codeConstVal k) (hT : (rmG (KView.withEnv W) sg xa m n).Meets d (Kraken.Labels.label! "const_val_at")) :
    (rmG (KView.withEnv W) sg xa' (fun a fe e => asks (m a fe e)) n).Meets d (Kraken.Labels.label! "asks_const_val") :=
  meets_of_region hs hd fun y R ra t => by
    xenter hk
    obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hstk⟩ := hpre
    have h14 : s.regs.r14.toBitVec = y.S := hargs.1.1
    have hSw := hacc.1.1.1
    rw [← h14] at hSw
    have hSr := RdOK.of_wr hSw
    unfold ConLecheX86.Hand.Kept.HmW.cells
    xrun hk
    refine exit_runs fun m' hm => Runs.mono (jump_out hs hT hsg hxa hd rfl hsp hsaved hkept hal hargs hacc hstk rfl hdf ⟨rfl, rfl, rfl, rfl⟩ ?_) fun _ h => Or.inl h
    rw [h14] at hm
    rw [cells_up]
    xsep hm

theorem asks_const_inst_of (hk : XInfixAt codeConstInst k) (hT : (rmG (KView.withEnv W) sg xa m n).Meets d (Kraken.Labels.label! "const_inst_at")) :
    (rmG (KView.withEnv W) sg xa' (fun a fe e => asks (m a fe e)) n).Meets d (Kraken.Labels.label! "asks_const_inst") :=
  meets_of_region hs hd fun y R ra t => by
    xenter hk
    obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hstk⟩ := hpre
    have h14 : s.regs.r14.toBitVec = y.S := hargs.1.1
    have hSw := hacc.1.1.1
    rw [← h14] at hSw
    have hSr := RdOK.of_wr hSw
    unfold ConLecheX86.Hand.Kept.HmW.cells
    xrun hk
    refine exit_runs fun m' hm => Runs.mono (jump_out hs hT hsg hxa hd rfl hsp hsaved hkept hal hargs hacc hstk rfl hdf ⟨rfl, rfl, rfl, rfl⟩ ?_) fun _ h => Or.inl h
    rw [h14] at hm
    rw [cells_up]
    xsep hm

theorem asks_unfold_of (hk : XInfixAt codeUnfold k) (hT : (rmG (KView.withEnv W) sg xa m n).Meets d (Kraken.Labels.label! "unfold_def")) :
    (rmG (KView.withEnv W) sg xa' (fun a fe e => asks (m a fe e)) n).Meets d (Kraken.Labels.label! "asks_unfold") :=
  meets_of_region hs hd fun y R ra t => by
    xenter hk
    obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hstk⟩ := hpre
    have h14 : s.regs.r14.toBitVec = y.S := hargs.1.1
    have hSw := hacc.1.1.1
    rw [← h14] at hSw
    have hSr := RdOK.of_wr hSw
    unfold ConLecheX86.Hand.Kept.HmW.cells
    xrun hk
    refine exit_runs fun m' hm => Runs.mono (jump_out hs hT hsg hxa hd rfl hsp hsaved hkept hal hargs hacc hstk rfl hdf ⟨rfl, rfl, rfl, rfl⟩ ?_) fun _ h => Or.inl h
    rw [h14] at hm
    rw [cells_up]
    xsep hm

theorem asks_inst1_m_of (hk : XInfixAt codeInst1M k) (hT : (rmG (KView.withEnv W) sg xa m n).Meets d (Kraken.Labels.label! "inst1_m")) :
    (rmG (KView.withEnv W) sg xa' (fun a fe e => asks (m a fe e)) n).Meets d (Kraken.Labels.label! "asks_inst1_m") :=
  meets_of_region hs hd fun y R ra t => by
    xenter hk
    obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hstk⟩ := hpre
    have h14 : s.regs.r14.toBitVec = y.S := hargs.1.1
    have hSw := hacc.1.1.1
    rw [← h14] at hSw
    have hSr := RdOK.of_wr hSw
    unfold ConLecheX86.Hand.Kept.HmW.cells
    xrun hk
    refine exit_runs fun m' hm => Runs.mono (jump_out hs hT hsg hxa hd rfl hsp hsaved hkept hal hargs hacc hstk rfl hdf ⟨rfl, rfl, rfl, rfl⟩ ?_) fun _ h => Or.inl h
    rw [h14] at hm
    rw [cells_up]
    xsep hm

theorem asks_infer_of (hk : XInfixAt codeInfer k) (hT : (rmG (KView.withEnv W) sg xa m n).Meets d (Kraken.Labels.label! "infer")) :
    (rmG (KView.withEnv W) sg xa' (fun a fe e => asks (m a fe e)) n).Meets d (Kraken.Labels.label! "asks_infer") :=
  meets_of_region hs hd fun y R ra t => by
    xenter hk
    obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hstk⟩ := hpre
    have h14 : s.regs.r14.toBitVec = y.S := hargs.1.1
    have hSw := hacc.1.1.1
    rw [← h14] at hSw
    have hSr := RdOK.of_wr hSw
    unfold ConLecheX86.Hand.Kept.HmW.cells
    xrun hk
    refine exit_runs fun m' hm => Runs.mono (jump_out hs hT hsg hxa hd rfl hsp hsaved hkept hal hargs hacc hstk rfl hdf ⟨rfl, rfl, rfl, rfl⟩ ?_) fun _ h => Or.inl h
    rw [h14] at hm
    rw [cells_up]
    xsep hm

theorem asks_case_at_of (hk : XInfixAt codeCaseAt k) (hT : (rmG (KView.withEnv W) sg xa m n).Meets d (Kraken.Labels.label! "iota_case_at")) :
    (rmG (KView.withEnv W) sg xa' (fun a fe e => asks (m a fe e)) n).Meets d (Kraken.Labels.label! "asks_case_at") :=
  meets_of_region hs hd fun y R ra t => by
    xenter hk
    obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hstk⟩ := hpre
    have h14 : s.regs.r14.toBitVec = y.S := hargs.1.1
    have hSw := hacc.1.1.1
    rw [← h14] at hSw
    have hSr := RdOK.of_wr hSw
    unfold ConLecheX86.Hand.Kept.HmW.cells
    xrun hk
    refine exit_runs fun m' hm => Runs.mono (jump_out hs hT hsg hxa hd rfl hsp hsaved hkept hal hargs hacc hstk rfl hdf ⟨rfl, rfl, rfl, rfl⟩ ?_) fun _ h => Or.inl h
    rw [h14] at hm
    rw [cells_up]
    xsep hm

theorem asks_range_m_of (hk : XInfixAt codeRangeM k) (hT : (rmG (KView.withEnv W) sg xa m n).Meets d (Kraken.Labels.label! "inst_rev_range_m")) :
    (rmG (KView.withEnv W) sg xa' (fun a fe e => asks (m a fe e)) n).Meets d (Kraken.Labels.label! "asks_range_m") :=
  meets_of_region hs hd fun y R ra t => by
    xenter hk
    obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hstk⟩ := hpre
    have h14 : s.regs.r14.toBitVec = y.S := hargs.1.1
    have hSw := hacc.1.1.1
    rw [← h14] at hSw
    have hSr := RdOK.of_wr hSw
    unfold ConLecheX86.Hand.Kept.HmW.cells
    xrun hk
    refine exit_runs fun m' hm => Runs.mono (jump_out hs hT hsg hxa hd rfl hsp hsaved hkept hal hargs hacc hstk rfl hdf ⟨rfl, rfl, rfl, rfl⟩ ?_) fun _ h => Or.inl h
    rw [h14] at hm
    rw [cells_up]
    xsep hm

end Jumps

def aRest (S B : BitVec 64) (x : KImg (KView.withEnv W)) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗ HotCellsLam2 S x.img.tlam ∗ HotCellsPi2 S x.img.tpi ∗ W.T.cells S x.tv ∗ ConLecheX86.Prove.Env.EnvCells S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ hs.restSw S B x.kept

theorem rest_arena (S B : BitVec 64) (x : KImg (KView.withEnv W)) : hs.kRestSw S B x = (X86WP.Heap.pointsToWords32 B x.img.us ∗ aRest hs S B x) := by
  simp only [KView.Stk.kRestSw, StoreCells2, aRest, sepConj_assoc]

theorem asks_range_c_of {k n d : Nat} {sg : KSig α β} {xa xa' : KArgs (KView.withEnv W) α → Prop} {f : α → EnvV → Bool → RM β} {tm : α → Handle} (hsg : RegsStay sg)
    (hsg0 : ∀ (σ : RState) (a : α) (t t' : MachineData), t'.regs = t.regs → sg.regs σ a t → sg.regs σ a t')
    (htm : ∀ (σ : RState) (a : α) (t : MachineData), sg.regs σ a t → t.regs.rdi.toBitVec.toNat = tm a ∧ (σ.store.decodeE (tm a)).isSome)
    (hxa : ∀ y, xa' y → xa (counted hs y)) (hxa0 : ∀ y, xa' y → xa y) (hd : d ≤ 2 ^ 64) (hk : XInfixAt codeRangeC k)
    (hT : (rmG (KView.withEnv W) sg xa f n).Meets d (Kraken.Labels.label! "inst_rev_range_c")) :
    (rmG (KView.withEnv W) sg xa' (fun a fe e => do let st ← get; asksIf (deepT st.store (tm a)) (f a fe e)) n).Meets d (Kraken.Labels.label! "asks_range_c") :=
  meets_of_region hs hd fun y R ra t => by
    xenter hk
    obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hstk⟩ := hpre
    have h14 : s.regs.r14.toBitVec = y.S := hargs.1.1
    have h15 : s.regs.r15.toBitVec = y.B := hargs.1.2.1
    have hSw := hacc.1.1.1
    rw [← h14] at hSw
    have hSr := RdOK.of_wr hSw
    obtain ⟨hdi, hE⟩ := htm _ _ _ hargs.1.2.2.1
    have hok : StoreImgOK2 y.σ.store y.x.img := hargs.1.2.2.2.1.1
    obtain ⟨v, hv⟩ := ConLecheX86.Prove.Walk.view_of_isSome hE
    obtain ⟨-, -, h2, hu, h32⟩ := ConLecheX86.Prove.Store.live_facts2 hok hv
    have hRd : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15]; exact hacc.1.1.2.1
    have hdi' : s.regs.rdi.toBitVec.toNat = tm y.a := hdi
    have hcap : y.x.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
    have hlt : s.regs.rdi.toBitVec.toNat < y.x.img.us.length := by
      have := (Node.e v).units_pos
      lia
    have hb := ConLecheX86.Prove.Store.deepT_byte hok.wf hok.arena hE
    rw [rest_arena, ← h15]
    unfold ConLecheX86.Hand.Kept.HmW.cells
    xrun hk
    ·
      have hlow : deepT y.σ.store (tm y.a) = false := by
        have h1 : (BitVec.setWidth 8 (y.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 8)).ult 240#8 = true := by assumption
        rw [hdi'] at h1
        rw [hb]; simp only [BitVec.ult, decide_eq_true_eq] at h1
        exact decide_eq_false (by have : (240#8).toNat = 240 := rfl; lia)
      refine exit_runs fun m' hm => Runs.mono (stay_out hT hsg0 hxa0 hd (by show asksIf (deepT y.σ.store (tm y.a)) (f y.a y.fe y.e) y.σ = _; rw [hlow]; rfl) hsp hsaved
        hkept hal hargs hacc hstk rfl hdf ⟨rfl, rfl, rfl, rfl⟩ ?_) fun _ h => Or.inl h
      rw [h14, h15] at hm
      rw [hs.kcells_sw, rest_arena]
      unfold ConLecheX86.Hand.Kept.HmW.cells
      xsep hm
    ·
      have hhigh : deepT y.σ.store (tm y.a) = true := by
        have h1 : (BitVec.setWidth 8 (y.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 8)).ult 240#8 = false := by assumption
        rw [hdi'] at h1
        rw [hb]; simp only [BitVec.ult, decide_eq_false_iff_not] at h1
        exact decide_eq_true (by have : (240#8).toNat = 240 := rfl; lia)
      refine exit_runs fun m' hm => Runs.mono (jump_out hs hT hsg hxa hd (by show asksIf (deepT y.σ.store (tm y.a)) (f y.a y.fe y.e) y.σ = _; rw [hhigh]; rfl) hsp hsaved
        hkept hal hargs hacc hstk rfl hdf ⟨rfl, rfl, rfl, rfl⟩ ?_) fun _ h => Or.inl h
      rw [h14, h15] at hm
      rw [cells_up, rest_arena]
      xsep hm

theorem asks_range_mc_of {k n d : Nat} {sg : KSig α β} {xa xa' : KArgs (KView.withEnv W) α → Prop} {f : α → EnvV → Bool → RM β} {tm : α → Handle} (hsg : RegsStay sg)
    (hsg0 : ∀ (σ : RState) (a : α) (t t' : MachineData), t'.regs = t.regs → sg.regs σ a t → sg.regs σ a t')
    (htm : ∀ (σ : RState) (a : α) (t : MachineData), sg.regs σ a t → t.regs.rdi.toBitVec.toNat = tm a ∧ (σ.store.decodeE (tm a)).isSome)
    (hxa : ∀ y, xa' y → xa (counted hs y)) (hxa0 : ∀ y, xa' y → xa y) (hd : d ≤ 2 ^ 64) (hk : XInfixAt codeRangeMc k)
    (hT : (rmG (KView.withEnv W) sg xa f n).Meets d (Kraken.Labels.label! "inst_rev_range_m")) :
    (rmG (KView.withEnv W) sg xa' (fun a fe e => do let st ← get; asksIf (deepT st.store (tm a)) (f a fe e)) n).Meets d (Kraken.Labels.label! "asks_range_mc") :=
  meets_of_region hs hd fun y R ra t => by
    xenter hk
    obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hstk⟩ := hpre
    have h14 : s.regs.r14.toBitVec = y.S := hargs.1.1
    have h15 : s.regs.r15.toBitVec = y.B := hargs.1.2.1
    have hSw := hacc.1.1.1
    rw [← h14] at hSw
    have hSr := RdOK.of_wr hSw
    obtain ⟨hdi, hE⟩ := htm _ _ _ hargs.1.2.2.1
    have hok : StoreImgOK2 y.σ.store y.x.img := hargs.1.2.2.2.1.1
    obtain ⟨v, hv⟩ := ConLecheX86.Prove.Walk.view_of_isSome hE
    obtain ⟨-, -, h2, hu, h32⟩ := ConLecheX86.Prove.Store.live_facts2 hok hv
    have hRd : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15]; exact hacc.1.1.2.1
    have hdi' : s.regs.rdi.toBitVec.toNat = tm y.a := hdi
    have hcap : y.x.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
    have hlt : s.regs.rdi.toBitVec.toNat < y.x.img.us.length := by
      have := (Node.e v).units_pos
      lia
    have hb := ConLecheX86.Prove.Store.deepT_byte hok.wf hok.arena hE
    rw [rest_arena, ← h15]
    unfold ConLecheX86.Hand.Kept.HmW.cells
    xrun hk
    ·
      have hlow : deepT y.σ.store (tm y.a) = false := by
        have h1 : (BitVec.setWidth 8 (y.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 8)).ult 240#8 = true := by assumption
        rw [hdi'] at h1
        rw [hb]; simp only [BitVec.ult, decide_eq_true_eq] at h1
        exact decide_eq_false (by have : (240#8).toNat = 240 := rfl; lia)
      refine exit_runs fun m' hm => Runs.mono (stay_out hT hsg0 hxa0 hd (by show asksIf (deepT y.σ.store (tm y.a)) (f y.a y.fe y.e) y.σ = _; rw [hlow]; rfl) hsp hsaved
        hkept hal hargs hacc hstk rfl hdf ⟨rfl, rfl, rfl, rfl⟩ ?_) fun _ h => Or.inl h
      rw [h14, h15] at hm
      rw [hs.kcells_sw, rest_arena]
      unfold ConLecheX86.Hand.Kept.HmW.cells
      xsep hm
    ·
      have hhigh : deepT y.σ.store (tm y.a) = true := by
        have h1 : (BitVec.setWidth 8 (y.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 8)).ult 240#8 = false := by assumption
        rw [hdi'] at h1
        rw [hb]; simp only [BitVec.ult, decide_eq_false_iff_not] at h1
        exact decide_eq_true (by have : (240#8).toNat = 240 := rfl; lia)
      refine exit_runs fun m' hm => Runs.mono (jump_out hs hT hsg hxa hd (by show asksIf (deepT y.σ.store (tm y.a)) (f y.a y.fe y.e) y.σ = _; rw [hhigh]; rfl) hsp hsaved
        hkept hal hargs hacc hstk rfl hdf ⟨rfl, rfl, rfl, rfl⟩ ?_) fun _ h => Or.inl h
      rw [h14, h15] at hm
      rw [cells_up, rest_arena]
      xsep hm

end ConLecheX86.F2.Prove.F7.Asks
