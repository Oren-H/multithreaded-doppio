import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Models.Head.Safe
import ConLecheX86.F2.Models.Head.ZeroTwin
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.StkView
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.Head.AreaC
import ConLecheX86.F2.Prove.Head.AreaBytes
import ConLecheX86.F2.Prove.Head.Note
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

/-- What a run is asked: the bound of the free variables, whether a field is wanted and which, the rank above which a definition is unfolded in `whnf_core`'s mode. -/
structure RunA where
  d : Nat
  want : Bool
  sn : Handle
  i : Nat
  rank : Nat
  /-- a ghost: a bound of `S_FUEL` once the first round has been paid, at most the knot's index (`wm_proj` is called at it) -/
  m : Nat

/-- The sixteen words in front of the area. -/
structure HW where
  d : BitVec 64
  want : BitVec 64
  sn : BitVec 64
  i : BitVec 64
  sb : BitVec 64
  nx : BitVec 64
  c : BitVec 64
  nt : BitVec 64
  l : BitVec 64
  w72 : BitVec 64
  w80 : BitVec 64
  w88 : BitVec 64
  w96 : BitVec 64
  mode : BitVec 64
  u : BitVec 64
  rk : BitVec 64

/-- The header's cells. -/
def HwC (b : BitVec 64) (w : HW) : SepProp :=
  (b ↦₆₄ w.d) ∗ ((b + 8#64) ↦₆₄ w.want) ∗ ((b + 16#64) ↦₆₄ w.sn) ∗ ((b + 24#64) ↦₆₄ w.i) ∗ ((b + 32#64) ↦₆₄ w.sb) ∗ ((b + 40#64) ↦₆₄ w.nx) ∗
    ((b + 48#64) ↦₆₄ w.c) ∗ ((b + 56#64) ↦₆₄ w.nt) ∗ ((b + 64#64) ↦₆₄ w.l) ∗ ((b + 72#64) ↦₆₄ w.w72) ∗ ((b + 80#64) ↦₆₄ w.w80) ∗
    ((b + 88#64) ↦₆₄ w.w88) ∗ ((b + 96#64) ↦₆₄ w.w96) ∗ ((b + 104#64) ↦₆₄ w.mode) ∗ ((b + 112#64) ↦₆₄ w.u) ∗ ((b + 120#64) ↦₆₄ w.rk)

/-- The address of a slot. -/
def slotAt (b : BitVec 64) (i : Nat) : BitVec 64 := b + BitVec.ofNat 64 (Area.off i)

/-- A counter's word: the number; `loose`: or it has been taken below 0. -/
def cntOK (loose : Prop) (n : Nat) (w : BitVec 64) : Prop := w = BitVec.ofNat 64 n ∨ (loose ∧ n = 0 ∧ w = -1#64)

/-- The labels behind a failed `subq $1, 48(%rbp)`. -/
def _root_.ConLecheX86.Link.Head.Lab.looseC : Lab → Prop
  | .hand | .handT | .old | .again | .round | .frHand | .ret _ => True
  | _ => False

/-- The header's words are the state's numbers. Before a round only what the round does not write. -/
structure HwOK (P : WmP) (b : BitVec 64) (l : Lab) (s : MS) (w : HW) : Prop where
  d : w.d = BitVec.ofNat 64 P.d
  want : w.want = BitVec.ofNat 64 P.want.toNat
  sn : P.want = true → w.sn = BitVec.ofNat 64 P.sn ∧ P.sn < 2 ^ 32
  i : P.want = true → w.i = BitVec.ofNat 64 P.i ∧ P.i < 2 ^ 64
  mode : w.mode = BitVec.ofNat 64 s.mode
  rk : (s.mode = 1 → w.rk = BitVec.ofNat 64 P.rank ∧ P.rank < 2 ^ 64) ∧ (s.mode ≠ 1 → w.rk.setWidth 32 = BitVec.ofNat 32 s.e0)
  sb : l ≠ .round → w.sb = slotAt b s.sb
  nx : l ≠ .round → w.nx = BitVec.ofNat 64 s.A.nx
  c : l ≠ .round → cntOK l.looseC s.c w.c
  u : l ≠ .round → cntOK (l = .lim) s.u w.u
  /-- the low half: the text writes four bytes and reads four -/
  l : l = .ldisp → w.l.setWidth 32 = BitVec.ofNat 32 s.L

/-- **The record of a constant of the table** in the registers: `r9` its address, `r8` the table's base. -/
def RecAt (en : ConLecheX86.Prove.Env.EnvImg) (c : CInfoH) (r9 r8 : BitVec 64) : Prop :=
  ∃ o, r9 = en.eb + BitVec.ofNat 64 (8 * o) ∧ r8 = en.eb ∧ ConLecheX86.Prove.Env.CRecOK en.ews en.et o c

theorem RecAt.crec {en : ConLecheX86.Prove.Env.EnvImg} {c : CInfoH} {r9 r8 : BitVec 64} (h : RecAt en c r9 r8) :
    ConLecheX86.Prove.Env.CRecAt en c r9 r8 := by
  obtain ⟨o, h1, h2, h3⟩ := h
  exact ⟨o, .inl ⟨h1, h2, h3⟩⟩

theorem RecAt.base {en : ConLecheX86.Prove.Env.EnvImg} {c : CInfoH} {r9 r8 : BitVec 64} (h : RecAt en c r9 r8) : r8 = en.eb := by
  obtain ⟨o, h1, h2, h3⟩ := h
  exact h2

/-- **The registers that hold the state** at a label. -/
def HeadRegs (b : BitVec 64) (st : Store) (en : ConLecheX86.Prove.Env.EnvImg) (P : WmP) (l : Lab) (s : MS) (q : MachineData) : Prop :=
  match l with
  | .ret f => q.regs.rax.toBitVec = BitVec.ofNat 64 s.t ∧ q.regs.rdx.toBitVec = BitVec.ofNat 64 f.toNat
  | .round | .old | .again => q.regs.rbx.toBitVec = BitVec.ofNat 64 s.t
  | .frStop | .frHand => q.regs.rbx.toBitVec = BitVec.ofNat 64 s.t ∧ q.regs.r12.toBitVec = slotAt b s.e
  | .stopT | .handT => q.regs.rbx.toBitVec = BitVec.ofNat 64 s.t ∧ q.regs.r13.toBitVec = slotAt b s.a ∧ q.regs.r12.toBitVec = slotAt b s.e
  | l =>
    q.regs.rbx.toBitVec = BitVec.ofNat 64 s.t ∧ q.regs.r13.toBitVec = slotAt b s.a ∧ q.regs.r12.toBitVec = slotAt b s.e ∧
      match l with
      | .clink => ∃ n us, st.viewE? s.t = some (.const n us) ∧ q.regs.rdx.toBitVec = BitVec.ofNat 64 n
      | .recr => ∃ n us cv mI rP isK rules, st.viewE? s.t = some (.const n us) ∧ P.fe.base.findH st n = some (.recInfo cv mI rP isK rules) ∧
          RecAt en (.recInfo cv mI rP isK rules) q.regs.r9.toBitVec q.regs.r8.toBitVec
      | .ctor => ∃ n us cv nP nF T, st.viewE? s.t = some (.const n us) ∧ P.fe.base.findH st n = some (.ctorInfo cv nP nF T) ∧
          RecAt en (.ctorInfo cv nP nF T) q.regs.r9.toBitVec q.regs.r8.toBitVec ∧
          q.regs.rdx.toBitVec = BitVec.ofNat 64 n ∧ q.regs.rcx.toBitVec = BitVec.ofNat 64 (4 * (s.sb - s.a)) ∧ (1 < s.mode ∨ P.want = true)
      | _ => True

/-- **The walk's note at a label**: true for the environments at or above `sb`; at a run's end, where the head's environment may lie below, for all; at the
labels behind which no slot is built before the note is written anew, nothing. -/
def NoteAt {V : KView} (wm : WMem V) (l : Lab) (s : MS) (w : HW) (st : Store) (k : V.Kept) : Prop :=
  match l with
  | .disp | .ldisp | .clink | .lim | .recr | .ctor | .pk => NoteOK wm s.sb w.nt s.A st k
  | .stop | .stopT | .hand | .handT => NoteOK wm 0 w.nt s.A st k
  | _ => True

/-- The label in the text. -/
def labS : Lab → String
  | .round => "wm_run__round"
  | .disp => "wm_run__disp"
  | .ldisp => "wm_run__ldisp"
  | .clink => "wm_run__c_link"
  | .lim => "wm_run__c_lim"
  | .recr => "wm_run__rec"
  | .ctor => "wm_run__ctor"
  | .pk => "wm_run__pk"
  | .stop => "wm_run__stop"
  | .stopT => "wm_run__stop_t"
  | .hand => "wm_run__hand"
  | .handT => "wm_run__hand_t"
  | .old => "wm_run__old"
  | .again => "wm_run__again"
  | .frStop => "wm_run__fr_stop"
  | .frHand => "wm_run__fr_hand"
  | .ret _ => "wm_run__ret"

/-- The arm of a head's node behind the dispatch (`lv`: behind `wm_run__ldisp`). -/
def armS : Bool → NodeE → String
  | false, .app .. => "wm_run__app"
  | false, .const .. => "wm_run__const"
  | false, .lam .. => "wm_run__lam"
  | false, .proj .. => "wm_run__proj"
  | false, .bvar .. => "wm_run__bvar"
  | false, .letE .. => "wm_run__let"
  | false, _ => "wm_run__stop"
  | true, .app .. => "wm_run__lapp"
  | true, .lam .. => "wm_run__llam"
  | true, .bvar .. => "wm_run__bvar"
  | true, .letE .. => "wm_run__llet"
  | true, _ => "wm_run__lconv"

/-- The nodes that have an arm of their own; the others go to `wm_run__stop` at once. -/
def armed : Bool → NodeE → Bool
  | false, .app .. | false, .const .. | false, .lam .. | false, .proj .. | false, .bvar .. | false, .letE .. => true
  | false, _ => false
  | true, _ => true

section

variable [XHost]

/-- The ghost of a cut. -/
structure G (W : KView) where
  s : MS
  σ : RState
  x : KImg (KView.withEnv W)
  φ : Nat
  w : HW

/-- **The cuts.** -/
inductive Cut (W : KView)
  | lab (l : Lab) (g : G W)
  | arm (lv : Bool) (v : NodeE) (g : G W)

/-- The label that an arm belongs to. -/
def armL (lv : Bool) : Lab := if lv then .ldisp else .disp

variable (L : Lim2) {W : KView} (hs : W.Stk) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns)
  (wm : WMem (KView.withEnv W))

def runP (n : Nat) (y : KArgs (KView.withEnv W) RunA) : WmP :=
  { fe := y.fe, eager := y.e, k := K y.fe n y.e, C := C y.fe y.e (K y.fe n y.e), d := y.a.d, want := y.a.want, sn := y.a.sn, i := y.a.i, rank := y.a.rank }

structure RunOK (y : KArgs (KView.withEnv W) RunA) (t : MachineData) (b : BitVec 64) : Prop where
  h14 : t.regs.r14.toBitVec = y.S
  h15 : t.regs.r15.toBitVec = y.B
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  lim : y.lim.toNat ≤ t.regs.rsp.toBitVec.toNat
  area : StackArea y.lo t.regs.rsp.toBitVec
  slack : y.lo.toNat + cStackSlack ≤ y.lim.toNat
  top : y.φ ≤ fuelTop
  d : y.a.d < 2 ^ 64
  acc : AreaAcc b
  /-- the area does not stand at the least addresses -/
  low : 266240 ≤ b.toNat
  al8 : b.toNat % 8 = 0
  stk : (hs.stk y.x).top = b + 24880#64

def RunIs (P : WmP) (M : Except Stop ((Handle × Bool) × RState)) (l : Lab) (s : MS) (σ : RState) : Prop :=
  ∃ A₂, Twin σ.store l s A₂ ∧ M = wmLoopF2 L P l { s with A := A₂ } σ

/-- **The facts at a label.** `M`: the whole run. -/
structure Facts (n : Nat) (y : KArgs (KView.withEnv W) RunA) (t : MachineData) (b : BitVec 64) (M : Except Stop ((Handle × Bool) × RState))
    (l : Lab) (g : G W) (q : MachineData) : Prop where
  run : RunOK hs y t b
  rbp : q.regs.rbp.toBitVec = b
  rsp : q.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64
  df : q.df = false
  kept : Kept t q
  r14 : q.regs.r14 = t.regs.r14
  r15 : q.regs.r15 = t.regs.r15
  head : HeadRegs b g.σ.store g.x.env (runP K C n y) l g.s q
  hw : HwOK (runP K C n y) b l g.s g.w
  rep : KRep (KView.withEnv W) y.fe g.x g.σ
  geom : KGeom (KView.withEnv W) y.x g.x
  ext : y.σ.store.Ext g.σ.store
  fuel : g.φ ≤ y.φ
  /-- the round's units are paid behind its label -/
  rank : g.φ ≤ if l = .round then y.a.m + 1 else y.a.m
  mn : y.a.m ≤ n
  /-- twice the rounds that the model counts are no fewer: a round pays 262,144 units where the model counts 65,537 rounds, an old round 2 where it counts 1 -/
  units : g.φ ≤ 2 * g.s.n
  pads : KPadsKept y.σ.store g.σ.store y.x.img g.x.img
  acc : KAcc (KView.withEnv W) y.S y.B g.x
  safe : Safe (runP K C n y) g.σ.store l g.s
  note : NoteAt wm l g.s g.w g.σ.store g.x.kept
  /-- **THE EQUATION** -/
  eq : RunIs L (runP K C n y) M l g.s g.σ

/-- The frame of `wm_run` and of `wm_core`: the return address, the four registers saved, a free word. -/
def WFrame (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8

/-- **The memory at a cut**: the reduction state's cells (the explicit stack from above the area on is among them), the free stack, the header, the area, the
frame and the caller's. -/
def Mem (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g : G W) : SepProp :=
  KCells (KView.withEnv W) y.S y.B g.x ∗ KnotWords y.S y.lim g.φ y.e ∗ memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗
    (HwC b g.w ∗ AreaC b g.s.A) ∗ (WFrame ra t ∗ R)

/-- **The memory before a round**: the area's bytes behind the header are of any content. -/
def MemA (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g : G W) : SepProp :=
  KCells (KView.withEnv W) y.S y.B g.x ∗ KnotWords y.S y.lim g.φ y.e ∗ memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗
    (HwC b g.w ∗ AreaB b) ∗ (WFrame ra t ∗ R)

def MemD (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g : G W) : SepProp :=
  ∃∗ T : BitVec 64, (hs.kRest y.S y.B g.x ∗ ((y.S + 680#64) ↦₆₄ T) ∗ ((y.S + 688#64) ↦₆₄ (hs.stk g.x).lim) ∗
      memRegion (hs.stk g.x).top ((hs.stk g.x).lim.toNat - (hs.stk g.x).top.toNat)) ∗ KnotWords y.S y.lim g.φ y.e ∗
    memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗ (HwC b g.w ∗ AreaB b) ∗ (WFrame ra t ∗ R)

/-- **The cut table.** -/
def cuts (n : Nat) (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64)
    (M : Except Stop ((Handle × Bool) × RState)) : Cuts (Cut W) where
  lab
    | .lab .round _ => "wm_run__round"
    | .lab .disp _ => "wm_run__disp"
    | .lab .ldisp _ => "wm_run__ldisp"
    | .lab .clink _ => "wm_run__c_link"
    | .lab .lim _ => "wm_run__c_lim"
    | .lab .recr _ => "wm_run__rec"
    | .lab .ctor _ => "wm_run__ctor"
    | .lab .pk _ => "wm_run__pk"
    | .lab .stop _ => "wm_run__stop"
    | .lab .stopT _ => "wm_run__stop_t"
    | .lab .hand _ => "wm_run__hand"
    | .lab .handT _ => "wm_run__hand_t"
    | .lab .old _ => "wm_run__old"
    | .lab .again _ => "wm_run__again"
    | .lab .frStop _ => "wm_run__fr_stop"
    | .lab .frHand _ => "wm_run__fr_hand"
    | .lab (.ret _) _ => "wm_run__ret"
    | .arm false (.app ..) _ => "wm_run__app"
    | .arm false (.const ..) _ => "wm_run__const"
    | .arm false (.lam ..) _ => "wm_run__lam"
    | .arm false (.proj ..) _ => "wm_run__proj"
    | .arm false (.bvar ..) _ => "wm_run__bvar"
    | .arm false (.letE ..) _ => "wm_run__let"
    | .arm false _ _ => "wm_run__stop"
    | .arm true (.app ..) _ => "wm_run__lapp"
    | .arm true (.lam ..) _ => "wm_run__llam"
    | .arm true (.bvar ..) _ => "wm_run__bvar"
    | .arm true (.letE ..) _ => "wm_run__llet"
    | .arm true _ _ => "wm_run__lconv"
  pre
    | .lab l g => Facts L hs K C wm n y t b M l g
    | .arm lv v g => fun q => Facts L hs K C wm n y t b M (armL lv) g q ∧ g.σ.store.viewE? g.s.t = some v ∧ armed lv v = true
  mem
    | .lab .round g => fun _ => SepProp.Satisfies (MemA y R ra t b g)
    | .lab .old g => fun _ => SepProp.Satisfies (MemD hs y R ra t b g)
    | .lab .again g => fun _ => SepProp.Satisfies (MemD hs y R ra t b g)
    | .lab (.ret _) g => fun _ => SepProp.Satisfies (MemD hs y R ra t b g)
    | .lab _ g => fun _ => SepProp.Satisfies (Mem y R ra t b g)
    | .arm _ _ g => fun _ => SepProp.Satisfies (Mem y R ra t b g)
  meas
    | .lab l g => fun _ => wmMeas g.σ.store g.φ l g.s
    | .arm lv _ g => fun _ => wmMeas g.σ.store g.φ (armL lv) g.s - 1

theorem cuts_lab {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
    {M : Except Stop ((Handle × Bool) × RState)} (l : Lab) (g : G W) : (cuts L hs K C wm n y R ra t b M).lab (.lab l g) = labS l := by
  cases l <;> rfl

theorem cuts_arm {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
    {M : Except Stop ((Handle × Bool) × RState)} (lv : Bool) (v : NodeE) (g : G W) :
    (cuts L hs K C wm n y R ra t b M).lab (.arm lv v g) = armS lv v := by
  cases lv <;> cases v <;> rfl

/-- The memory of a cut, with the area given up. -/
theorem mem_memA {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64} {g : G W} (h1 : g.s.A.hp.length = 2048)
    (h2 : g.s.A.rc.length = 4140) : Mem y R ra t b g ⊢ MemA y R ra t b g :=
  sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (area_bytes h1 h2)))))

/-- The same with the explicit stack's top forgotten. -/
theorem memA_memD {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64} {g : G W} : MemA y R ra t b g ⊢ MemD hs y R ra t b g := by
  refine Entails.sepExists_right (hs.stk g.x).top ?_
  unfold MemA
  rw [hs.kcells_eq, XStk.cells]
  exact entails_refl _

/-- **What an exit with the whole memory gives at any label.** -/
theorem mem_lab {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
    {M : Except Stop ((Handle × Bool) × RState)} (l : Lab) {g : G W} (h1 : g.s.A.hp.length = 2048) (h2 : g.s.A.rc.length = 4140) {q : MachineData}
    {m : DataMem} (h : SepProp.Satisfies (Mem y R ra t b g) m) : (cuts L hs K C wm n y R ra t b M).mem (.lab l g) q m := by
  cases l
  case round => exact SepProp.Satisfies.mono (mem_memA h1 h2) h
  case old => exact SepProp.Satisfies.mono (entails_trans (mem_memA h1 h2) (memA_memD hs)) h
  case again => exact SepProp.Satisfies.mono (entails_trans (mem_memA h1 h2) (memA_memD hs)) h
  case ret => exact SepProp.Satisfies.mono (entails_trans (mem_memA h1 h2) (memA_memD hs)) h
  all_goals exact h

/-! ## What a region owes, and what follows from it -/

/-- **What every step keeps** (proved once, over the laws of the routines that work on the area): `Safe` at the next label; and over an area that cannot be told
apart it is the same step, to such an area again. -/
structure StepKeeps (P : WmP) : Prop where
  safe : ∀ {l l' : Lab} {s s' : MS} {σ σ' : RState}, Safe P σ.store l s → σ.store.WF → TabOK P.fe σ.store → wmStepF2 L P l s σ = .ok ((l', s'), σ') →
    σ.store.Ext σ'.store → σ'.store.WF → LiveE σ'.store s'.t → Safe P σ'.store l' s'
  twin : ∀ {l l' : Lab} {s s' : MS} {A₂ : Area} {σ σ' : RState}, Safe P σ.store l s → σ.store.WF → TabOK P.fe σ.store → Twin σ.store l s A₂ →
    wmStepF2 L P l s σ = .ok ((l', s'), σ') → σ.store.Ext σ'.store → σ'.store.WF → LiveE σ'.store s'.t →
    ∃ A₂', wmStepF2 L P l { s with A := A₂ } σ = .ok ((l', { s' with A := A₂' }), σ') ∧ Twin σ'.store l' s' A₂'

variable {L} in
theorem RunIs.step {P : WmP} {M : Except Stop ((Handle × Bool) × RState)} {l l' : Lab} {s s' : MS} {σ σ' : RState} (h : RunIs L P M l s σ) (hk : StepKeeps L P)
    (hs : Safe P σ.store l s) (hwf : σ.store.WF) (hT : TabOK P.fe σ.store) (hr : wmStepF2 L P l s σ = .ok ((l', s'), σ')) (hx : σ.store.Ext σ'.store)
    (hwf' : σ'.store.WF) (hl : LiveE σ'.store s'.t) : RunIs L P M l' s' σ' := by
  obtain ⟨A₂, ht, e⟩ := h
  obtain ⟨A₂', h1, h2⟩ := hk.twin hs hwf hT ht hr hx hwf' hl
  exact ⟨A₂', h2, e.trans (wmLoop_stepF2 L h1)⟩

/-- The measure falls from a label to the next one, where a round and an old round have paid. -/
def StepFalls (P : WmP) : Prop :=
  ∀ {l l' : Lab} {s s' : MS} {σ σ' : RState} {φ φ' : Nat}, Safe P σ.store l s → σ.store.WF → TabOK P.fe σ.store → wmStepF2 L P l s σ = .ok ((l', s'), σ') →
    σ.store.Ext σ'.store → σ'.store.WF → LiveE σ'.store s'.t → φ' ≤ φ →
    (l = .round ∨ l = .old → φ' < φ) → wmMeas σ'.store φ' l' s' + 1 < wmMeas σ.store φ l s

/-- **What the text has done** from the label `l` with the ghost `g` when it stands at the label `l'` with the ghost `g'`: the model's step, the new registers,
header and image. -/
structure Did (n : Nat) (y : KArgs (KView.withEnv W) RunA) (t : MachineData) (b : BitVec 64) (l : Lab) (g : G W) (l' : Lab) (g' : G W)
    (q : MachineData) : Prop where
  step : wmStepF2 L (runP K C n y) l g.s g.σ = .ok ((l', g'.s), g'.σ)
  /-- the new head is a node -/
  live : LiveE g'.σ.store g'.s.t
  paid : l = .round ∨ l = .old → g'.φ + 2 ≤ g.φ
  round : l = .round → g'.φ ≤ y.a.m ∧ g'.φ + 262144 ≤ g.φ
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

/-! ## The exits -/

variable {L hs K C wm}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

omit [XHost] in
/-- A list that is read whole is read at every place. -/
theorem mapM_each {α β : Type} {f : α → Option β} : ∀ {l : List α}, (l.mapM f).isSome = true → ∀ a ∈ l, (f a).isSome = true := by
  intro l
  induction l with
  | nil => intro _ a ha; cases ha
  | cons b l ih =>
    intro h a ha
    rw [List.mapM_cons] at h
    cases h1 : f b with
    | none => rw [h1] at h; exact absurd h (by simp)
    | some v =>
      rw [h1] at h
      rcases List.mem_cons.1 ha with rfl | ha
      · rw [h1]; rfl
      · refine ih ?_ a ha
        cases h2 : l.mapM f with
        | none => rw [h2] at h; exact absurd h (by simp)
        | some w => rfl

/-- **What an image says of the table's names.** -/
theorem tabOK_of_rep {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState} (h : KRep (KView.withEnv W) fe x σ) : TabOK fe σ.store := by
  have he := h.2.2.1
  have key : ∀ {m : Handle} {c : CInfoH}, fe.base.findH σ.store m = some c → ∃ k, σ.store.declOf m = k + 1 ∧ fe.base.consts[k]? = some c := by
    intro m c hf
    unfold EnvT.findH at hf
    split at hf
    · rename_i i hi; exact ⟨i, hi, hf⟩
    · cases hf
  constructor
  · intro m c hf
    obtain ⟨k, hd, hc⟩ := key hf
    obtain ⟨v, hv⟩ := he.rep.decl_name m (by lia)
    have hn := he.rep.name m v k c hv hd hc
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp [hn], k, ?_, ?_, ?_⟩
    · have := (Array.getElem?_eq_some_iff.1 hc).1; simpa using this
    · simpa using (Array.getElem?_eq_some_iff.1 hc).2
    · intro j hj
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
      intro e
      have hlt := (Array.getElem?_eq_some_iff.1 hc).1
      have h2 := he.rep.own_decl j _ (Array.getElem?_eq_getElem (by lia : j < fe.base.consts.size))
      simp only [Array.getElem_toList] at e
      rw [e] at h2; lia
  · intro m cv x hint hf
    obtain ⟨k, hd, hc⟩ := key hf
    have hmem : (CInfoH.defnInfo cv x hint) ∈ fe.base.consts.toList := by
      rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hc
    have hdec : (fe.base.decode σ.store).isSome = true := he.envDec
    unfold EnvT.decode at hdec
    have h1 : (fe.base.consts.toList.mapM σ.store.decCI).isSome = true := by
      cases h0 : fe.base.consts.toList.mapM σ.store.decCI with
      | none => rw [h0] at hdec; exact hdec
      | some v => rfl
    have h2 := mapM_each h1 _ hmem
    simp only [Store.decCI, Store.decCV] at h2
    cases h3 : σ.store.decNs cv.lps with
    | some v => rfl
    | none =>
      rw [h3] at h2
      cases h4 : σ.store.decodeN cv.name <;> rw [h4] at h2 <;> exact h2

/-- **What a give-up of a callee gives the outer region**: it is an end of the whole run. -/
def EndsAt (t : MachineData) (R : SepProp) (post : MachineState → Prop) : Prop :=
  ∀ (a : Int64) (s : MachineData), ConLecheX86.Prove.Exit.GiveUpAt t.noMem a s.noMem → (s.dmem ⊨ anyHeap ∗ R) → post ⟨s, a⟩

omit [XHost] in
/-- A frame part dropped from a give-up's memory. -/
theorem any_absorb {A R : SepProp} {m : DataMem} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-- **The stack at a cut**, for a call from it that uses `u` bytes. -/
theorem Facts.stk {l : Lab} {g : G W} {q : MachineData} (h : Facts L hs K C wm n y t b M l g q) {r : BitVec 64} (hr : r = t.regs.rsp.toBitVec - 40#64)
    {u : Nat} (hu : u + 48 ≤ cStackSlack) :
    r.toNat % 16 = 0 ∧ y.lo.toNat + u + 8 ≤ r.toNat ∧ StackArea y.lo (r - 8#64) := by
  have hsl : cStackSlack = 331776 := rfl
  have h1 := h.run.slack; have h2 := h.run.lim; have h3 := h.run.al; have h4 := h.run.area
  have h5 := t.regs.rsp.toBitVec.isLt
  have hN : r.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hr]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  refine ⟨by lia, by lia, ?_⟩
  have := h4.below (n := 48) (by lia)
  rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = r - 8#64 by rw [hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this

/-- **The facts at the next label.** -/
theorem Did.facts (hk : StepKeeps L (runP K C n y)) {l l' : Lab} {g g' : G W} {q₀ q : MachineData} (h : Facts L hs K C wm n y t b M l g q₀)
    (hd : Did L K C wm n y t b l g l' g' q) : Facts L hs K C wm n y t b M l' g' q where
  run := h.run
  rbp := hd.rbp
  rsp := hd.rsp
  df := hd.df
  kept := Kept.intro
  r14 := hd.r14
  r15 := hd.r15
  head := hd.head
  hw := hd.hw
  rep := hd.rep
  geom := KGeom.trans h.geom hd.geom
  ext := h.ext.trans hd.ext
  fuel := Nat.le_trans hd.fuel h.fuel
  rank := by
    have h1 : g'.φ ≤ y.a.m := by
      by_cases hl : l = .round
      · exact (hd.round hl).1
      · have := h.rank; rw [ite_eq_right hl] at this; exact Nat.le_trans hd.fuel this
    split <;> lia
  mn := h.mn
  units := by
    have h1 := units_stepF2 L hd.step
    have h2 := h.units
    have h3 := hd.fuel
    cases l
    case round => have := (hd.round rfl).2; simp only [Lab.cost] at h1; lia
    case old => have := hd.paid (.inr rfl); simp only [Lab.cost] at h1; lia
    all_goals simp only [Lab.cost] at h1; lia
  pads := KPadsKept.trans h.ext hd.ext h.pads hd.pads
  acc := KAcc.of_geom h.acc hd.geom
  note := hd.note
  safe := hk.safe h.safe h.rep.1.wf (tabOK_of_rep h.rep) hd.step hd.ext hd.rep.1.wf hd.live
  eq := h.eq.step hk h.safe h.rep.1.wf (tabOK_of_rep h.rep) hd.step hd.ext hd.rep.1.wf hd.live

/-- The knot may be called at every label but `round`. -/
theorem Facts.le_n {l : Lab} {g : G W} {q : MachineData} (h : Facts L hs K C wm n y t b M l g q) (hl : l ≠ .round) : g.φ ≤ n := by
  have := h.rank; rw [ite_eq_right hl] at this; exact Nat.le_trans this h.mn

theorem Facts.le_m {l : Lab} {g : G W} {q : MachineData} (h : Facts L hs K C wm n y t b M l g q) (hl : l ≠ .round) : g.φ ≤ y.a.m := by
  have := h.rank; rw [ite_eq_right hl] at this; exact this

/-- **An exit of a region to a label**, from the cut `l`, `g` (or an arm of it: `hm`). -/
theorem exit_lab (hk : StepKeeps L (runP K C n y)) (hf : StepFalls L (runP K C n y)) {post : MachineState → Prop} {n₀ : Nat} {l : Lab} {g : G W}
    {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) (hm : wmMeas g.σ.store g.φ l g.s ≤ n₀ + 1) (l' : Lab) {lb : String} (hl : labS l' = lb)
    {q : MachineData} {A : DataMem → Prop}
    (hd : ∀ m, A m → ∃ g', Did L K C wm n y t b l g l' g' { q with dmem := m } ∧ SepProp.Satisfies (Mem y R ra t b g') m) :
    ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) (Kraken.Labels.label! lb) q A := by
  intro m hmm
  obtain ⟨g', h1, h2⟩ := hd m hmm
  have h3 := hf h.safe h.rep.1.wf (tabOK_of_rep h.rep) h1.step h1.ext h1.rep.1.wf h1.live h1.fuel (fun e => by have := h1.paid e; lia)
  have h4 := h1.facts hk h
  exact Runs.done (Or.inr ⟨.lab l' g', by simp only [Cuts.addr, cuts_lab, hl], ⟨h4, mem_lab L hs K C wm l' h4.safe.wf.hp h4.safe.wf.rc h2⟩, by show wmMeas _ _ _ _ < n₀; lia⟩)

/-- **An exit to a label whose memory is less than the whole one**: the memory as the cut table says it. -/
theorem exit_labD (hk : StepKeeps L (runP K C n y)) (hf : StepFalls L (runP K C n y)) {post : MachineState → Prop} {n₀ : Nat} {l : Lab} {g : G W}
    {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) (hm : wmMeas g.σ.store g.φ l g.s ≤ n₀ + 1) (l' : Lab) {lb : String} (hl : labS l' = lb)
    {q : MachineData} {A : DataMem → Prop}
    (hd : ∀ m, A m → ∃ g', Did L K C wm n y t b l g l' g' { q with dmem := m } ∧ (cuts L hs K C wm n y R ra t b M).mem (.lab l' g') { q with dmem := m } m) :
    ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) (Kraken.Labels.label! lb) q A := by
  intro m hmm
  obtain ⟨g', h1, h2⟩ := hd m hmm
  have h3 := hf h.safe h.rep.1.wf (tabOK_of_rep h.rep) h1.step h1.ext h1.rep.1.wf h1.live h1.fuel (fun e => by have := h1.paid e; lia)
  exact Runs.done (Or.inr ⟨.lab l' g', by simp only [Cuts.addr, cuts_lab, hl], ⟨h1.facts hk h, h2⟩, by show wmMeas _ _ _ _ < n₀; lia⟩)

/-- **An exit to an arm** whose head's node is `v`: the step ends at `armL lv`. -/
theorem exit_arm (hk : StepKeeps L (runP K C n y)) (hf : StepFalls L (runP K C n y)) {post : MachineState → Prop} {n₀ : Nat} {l : Lab} {g : G W}
    {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) (hm : wmMeas g.σ.store g.φ l g.s ≤ n₀ + 1) (lv : Bool) (v : NodeE) (hv : armed lv v = true)
    {lb : String} (hl : armS lv v = lb) {q : MachineData} {A : DataMem → Prop}
    (hd : ∀ m, A m → ∃ g', Did L K C wm n y t b l g (armL lv) g' { q with dmem := m } ∧ g'.σ.store.viewE? g'.s.t = some v ∧
      SepProp.Satisfies (Mem y R ra t b g') m) :
    ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) (Kraken.Labels.label! lb) q A := by
  intro m hmm
  obtain ⟨g', h1, hv', h2⟩ := hd m hmm
  have h3 := hf h.safe h.rep.1.wf (tabOK_of_rep h.rep) h1.step h1.ext h1.rep.1.wf h1.live h1.fuel (fun e => by have := h1.paid e; lia)
  exact Runs.done (Or.inr ⟨.arm lv v g', by simp only [Cuts.addr, cuts_arm, hl], ⟨⟨h1.facts hk h, hv', hv⟩, h2⟩,
    by show wmMeas _ _ _ _ - 1 < n₀; lia⟩)

end

end ConLecheX86.F2.Prove.Head
