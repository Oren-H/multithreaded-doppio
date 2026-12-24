import ConLecheX86.F2.Prove.F11.G4.P4MajorsCode
import ConLecheX86.F2.Prove.F11.G4.P4MajorsModel
import ConLecheX86.F2.Prove.F11.G4.P4MajorsRes
import ConLecheX86.Prove.F11.G4.P4MajorsSegs
import ConLecheX86.F2.Prove.F11.G4.P4Expect
import ConLecheX86.F2.Prove.F11.G4.P4SpecE
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F7.OffCycle
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.EFormWeaken
import ConLecheX86.F2.Prove.F11.Nest.WEForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P4Majors
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P4
open_if_ns ConLecheX86.Prove.F11.G4.P4
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P4

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4.P4.MajorsCode (code)

/-! ## The frame: 4 pushes and 56 bytes -/

/-! ## The cuts -/

variable [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

/-- The ghost of the key loop's head after `i` keys: the model state, the image, the fuel word, the room's top, the
majors made and their TMAJ words. -/
structure KG where
  i : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  msd : List TargetMajor
  tms : List (List (BitVec 64))

/-- The ghost of the pin loop of an outside major: the key's ghost `g` at the key cut, the major `m` and its 8 TMAJ
words `tm`, the model state, image, fuel
word and room top now, and `j` parameters typed. -/
structure PG where
  g : KG T
  m : TargetMajor
  tm : List (BitVec 64)
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  j : Nat

inductive Cut | entry | key (g : KG T) | app (g : KG T) (j : Nat) (acc : Handle) | pin (p : PG T)

/-- The key being worked on. -/
abbrev kAt (a : IArgs T MjA) (i : Nat) : ClassKey := a.a.keys.getD i default

/-- The facts every loop cut keeps of the entry: the frame (`rsp` 88 below the entry's), `r14`/`r15`, the entry's
arguments, the alignment. -/
noncomputable def FrameRegs (nd : Nat) (a : IArgs T MjA) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 88#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧ t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (mjC T L nd).args a s0 ∧ (mjC T L nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8

/-- The facts of the knot state and the room at a cut. -/
noncomputable def StateOK (a : IArgs T MjA) (σ : RState) (x : KImg T.V) (φ : Nat) (rt : BitVec 64) : Prop :=
  KRep T.V a.fe x σ ∧ IGeom T a.x x ∧ KAcc T.V a.S a.B x ∧ a.σ.store.Ext σ.store ∧ φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ.store a.x.img x.img ∧
    a.rt.toNat ≤ rt.toNat ∧ IbRoomOK a.rb rt a.rl

/-- The registers and the model at the key loop's head. -/
noncomputable def KeyRegs (nd : Nat) (a : IArgs T MjA) (t s : MachineData) (g : KG T) : Prop :=
  FrameRegs T L nd a t s ∧
    s.regs.rbx.toBitVec = a.a.K + BitVec.ofNat 64 (24 * g.i) ∧
    s.regs.r12.toBitVec.toNat = a.a.keys.length - g.i ∧
    s.regs.r13.toBitVec = a.a.O + BitVec.ofNat 64 (64 * g.i) ∧
    g.i ≤ a.a.keys.length ∧ g.msd.length = g.i ∧ g.tms.length = g.i ∧ g.tms.flatten.length = 8 * g.i ∧
    MjDone T a.a.mode a.fe a.a.p a.a.params a.a.keys a.σ g.msd g.σ ∧ StateOK T a g.σ g.x g.φ g.rt ∧
    L.img g.x.env = a.a.E ∧ (∀ M ∈ g.msd, MajRes g.σ.store M)

/-- The registers and the model in the spine loop of key `g.i`: `j` applications done, the spine's head `acc`
(`rdi`); every ok run of the model's rest from `g.σ` is the end of a run of the whole model. -/
noncomputable def AppRegs (nd : Nat) (a : IArgs T MjA) (t s : MachineData) (g : KG T) (j : Nat) (acc : Handle) : Prop :=
  FrameRegs T L nd a t s ∧
    s.regs.rbx.toBitVec = a.a.K + BitVec.ofNat 64 (24 * g.i) ∧
    s.regs.r12.toBitVec.toNat = a.a.keys.length - g.i ∧
    s.regs.r13.toBitVec = a.a.O + BitVec.ofNat 64 (64 * g.i) ∧
    g.i < a.a.keys.length ∧ g.msd.length = g.i ∧ g.tms.length = g.i ∧ g.tms.flatten.length = 8 * g.i ∧
    s.regs.rbp.toBitVec.toNat = j ∧ s.regs.rdi.toBitVec.toNat = acc ∧ j ≤ (kAt T a g.i).ds.length ∧
    LiveE g.σ.store acc ∧
    ConLecheX86.Prove.F11.G4.P4.Cont (@mkAppNF2 RState T.I acc ((kAt T a g.i).ds.drop j) >>=
        AfterMty T a.a.mode a.fe a.a.p a.a.params (a.a.keys.drop (g.i + 1))) g.σ
      (MjGoal T a.a.mode a.fe a.a.p a.a.params a.a.keys a.σ g.msd) ∧
    StateOK T a g.σ g.x g.φ g.rt ∧ L.img g.x.env = a.a.E ∧ (∀ M ∈ g.msd, MajRes g.σ.store M)

/-- **The registers and the model in the pin loop** of key `p.g.i` (an outside major `p.m`, `p.j` parameters
typed): every ok run of the model's rest from `p.σ` (the pins from `j`, the family check, the other keys) is the end
of a run of the whole model. -/
noncomputable def PinRegs (nd : Nat) (a : IArgs T MjA) (t s : MachineData) (p : PG T) : Prop :=
  FrameRegs T L nd a t s ∧
    s.regs.rbx.toBitVec = a.a.K + BitVec.ofNat 64 (24 * p.g.i) ∧
    s.regs.r12.toBitVec.toNat = a.a.keys.length - p.g.i ∧
    s.regs.r13.toBitVec = a.a.O + BitVec.ofNat 64 (64 * p.g.i) ∧
    p.g.i < a.a.keys.length ∧ p.g.msd.length = p.g.i ∧ p.g.tms.length = p.g.i ∧
    p.g.tms.flatten.length = 8 * p.g.i ∧
    s.regs.rbp.toBitVec.toNat = p.j ∧ p.j ≤ p.m.ds.length ∧
    p.m.member = none ∧ TmOK p.m p.tm ∧ tmPfvs p.tm = a.a.L ∧ tmNfs p.tm = 0#64 ∧ p.m.pfvs = a.a.params ∧
    p.m.nfs = [] ∧ p.g.rt.toNat + 64 ≤ p.rt.toNat ∧
    p.g.σ.store.WF ∧ ConLecheX86.Prove.F11.G4.P4.OutsideOK p.g.σ.store p.m ∧ p.g.σ.store.Ext p.σ.store ∧
    ConLecheX86.Prove.F11.G4.P4.Cont (PinsFrom T a.a.mode a.fe a.a.p p.m p.j >>= fun _ =>
        NextKey T a.a.mode a.fe a.a.p a.a.params (a.a.keys.drop (p.g.i + 1)) p.m) p.σ
      (MjGoal T a.a.mode a.fe a.a.p a.a.params a.a.keys a.σ p.g.msd) ∧
    StateOK T a p.σ p.x p.φ p.rt ∧ L.img p.x.env = a.a.E ∧ (∀ M ∈ p.g.msd, MajRes p.g.σ.store M) ∧
    (∃ D, p.m.nIdx ≤ D ∧ 3 * D < 2 ^ 32) ∧
    (p.m.member = none → ∀ c ∈ p.m.ctors, 3 * c.2 < 2 ^ 32)

/-- The frame's words at a loop cut (`s` its `rsp`): the return address, the four saved registers, the slots
`p`, `params`, `nparams`, `nP` and 24 bytes any. -/
noncomputable def FrameCells (a : IArgs T MjA) (ra : Int64) (t : MachineData) (s : BitVec 64) : SepProp :=
  ((s + 88#64) ↦₆₄ ra.toBitVec) ∗ ((s + 80#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s + 72#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((s + 64#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s + 56#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (s + 32#64) 24 ∗
    ((s + 24#64) ↦₆₄ BitVec.ofNat 64 a.a.p.nP) ∗ ((s + 16#64) ↦₆₄ BitVec.ofNat 64 a.a.params.length) ∗
    ((s + 8#64) ↦₆₄ a.a.L) ∗ (s ↦₆₄ a.a.pA)

/-- The memory at the key loop's head. -/
noncomputable def KeyMem (a : IArgs T MjA) (R : SepProp) (ra : Int64) (t : MachineData) (s : BitVec 64) (g : KG T) : SepProp :=
  FrameCells T a ra t s ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
    G4T.IbTargetMajorOf.cells (a.a.ma 0) ∗
    ((a.a.K ↦₆₄ᵣ* a.a.kw.take (3 * g.i)) ∗
      ((a.a.K + BitVec.ofNat 64 (24 * g.i)) ↦₆₄ᵣ* a.a.kw.drop (3 * g.i))) ∗ keyDsRO a.a.kw a.a.keys ∗
    X86WP.Heap.pointsToWords64 a.a.O g.tms.flatten ∗
    memRegion (a.a.O + BitVec.ofNat 64 (64 * g.i)) (64 * (a.a.keys.length - g.i)) ∗
    majSegs a.a g.msd g.tms a.rt g.rt ∗
    memRegion a.lo (s.toNat - a.lo.toNat) ∗ R

noncomputable def PinMem (a : IArgs T MjA) (R : SepProp) (ra : Int64) (t : MachineData) (s : BitVec 64) (p : PG T) : SepProp :=
  FrameCells T a ra t s ∗
    KCells T.V a.S a.B p.x ∗ KnotWords a.S a.lim p.φ false ∗ IbRoom a.S a.rb p.rt a.rl ∗
    G4T.IbTargetMajorOf.cells (a.a.ma 0) ∗
    ((a.a.K ↦₆₄ᵣ* a.a.kw.take (3 * p.g.i)) ∗
      ((a.a.K + BitVec.ofNat 64 (24 * p.g.i)) ↦₆₄ᵣ* a.a.kw.drop (3 * p.g.i))) ∗ keyDsRO a.a.kw a.a.keys ∗
    X86WP.Heap.pointsToWords64 a.a.O p.g.tms.flatten ∗
    X86WP.Heap.pointsToWords64 (a.a.O + BitVec.ofNat 64 (64 * p.g.i)) p.tm ∗
    memRegion (a.a.O + BitVec.ofNat 64 (64 * (p.g.i + 1))) (64 * (a.a.keys.length - p.g.i - 1)) ∗
    majSegs a.a p.g.msd p.g.tms a.rt p.g.rt ∗
    X86WP.Heap.pointsToWords64 p.g.rt p.tm ∗ G4T.IbTargetMajorOf.MajRest (a.a.ma 0) p.m p.tm (p.g.rt + 64#64) p.rt ∗
    memRegion a.lo (s.toNat - a.lo.toNat) ∗ R

noncomputable def cuts (nd : Nat) (a : IArgs T MjA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_class_majors"
    | .key _ => "ib_class_majors__key"
    | .app _ _ _ => "ib_class_majors__app"
    | .pin _ => "ib_class_majors__pin"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (mjC T L nd).args a s ∧ (mjC T L nd).acc a s
    | .key g => fun s => KeyRegs T L nd a t s g
    | .app g j acc => fun s => AppRegs T L nd a t s g j acc
    | .pin p => fun s => PinRegs T L nd a t s p
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((mjC T L nd).pre a t.noMem ∗ R))
    | .key g => fun s => SepProp.Satisfies (KeyMem T a R ra t s.regs.rsp.toBitVec g)
    | .app g _ _ => fun s => SepProp.Satisfies (KeyMem T a R ra t s.regs.rsp.toBitVec g)
    | .pin p => fun s => SepProp.Satisfies (PinMem T a R ra t s.regs.rsp.toBitVec p)
  meas
    | .entry => fun _ => (a.a.keys.length + 1) * 2 ^ 34
    | .key g => fun _ => (a.a.keys.length - g.i) * 2 ^ 34
    | .app g j _ => fun _ => (a.a.keys.length - g.i) * 2 ^ 34 - 1 - j
    | .pin p => fun _ => (a.a.keys.length - p.g.i) * 2 ^ 34 - 2 ^ 33 - p.j

theorem r_entry {k : Nat} (hk : XInfixAt code k) (nd : Nat) (a : IArgs T MjA) (R : SepProp) (ra : Int64)
    (t : MachineData) : (cuts T L nd a R ra t).Region ((mjEC T L nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hr8, hr9, hshape, hMsN, hMsI, hMsC, hnP, hpl32, hpla, hrs, hkeys,
    hklive, hOb, hMroom⟩, hrep, hφ, hlim, hneed, hroom⟩, henv⟩ := id hargs
  obtain ⟨e88, e80, e72, e64, e56, e32, e24, e16, e8⟩ := ConLecheX86.Prove.F11.G4.P4.addr88 s.regs.rsp.toBitVec
  obtain ⟨hka, hra, ⟨hmoacc, hKr, hOw⟩, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (nd + 96) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h88 : a.lo.toNat + 88 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 88) h88
  simp only [mjC, mjSig]
  delta ibWC ibC MachineData.noMem
  dsimp only
  rw [← hsp, ConLecheX86.Prove.F11.G4.P4.frame11 h88]
  obtain ⟨hhl, -, hNP, -⟩ := hshape
  have hrh : RdOK s.regs.rdi.toBitVec (8 * a.a.hdr.length) := by
    rw [hdi]; exact hmoacc.1
  simp only [G4T.IbTargetMajorOf.cells, MjA.ma]
  rw [← hdi]
  have hhl8 : 8 < a.a.hdr.length := by rw [hhl]; decide
  xrun hk
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  xcut (.key ⟨0, a.σ, a.x, a.φ, a.rt, [], []⟩)
  · unfold KeyRegs FrameRegs StateOK
    refine ⟨⟨?_, ?_, ?_, hdf, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal⟩, ?_, ?_, ?_,
      Nat.zero_le _, rfl, rfl, rfl, MjDone.zero _ _ _ _ _ _ _, ⟨hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka,
      ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩, Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩, henv,
      fun M hM => absurd hM List.not_mem_nil⟩
    · rw [← hsp]; clear hm; dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · exact h14'
    · exact h15'
    · rw [← h14']; exact h14
    · rw [← h15']; exact h15
    · show s.regs.rcx.toBitVec = _; rw [hcx]; simp
    · show s.regs.r8.toBitVec.toNat = _; rw [hr8]; rfl
    · show s.regs.r9.toBitVec = _; rw [hr9]; simp
  · simp only [KeyMem, FrameCells, List.take_zero, List.drop_zero, Nat.mul_zero, List.flatten_nil,
      pointsToWords64RO_nil, pointsToWords64_nil, Nat.sub_zero, majSegs, BitVec.add_zero,
      emp_sepConj]
    rw [e88, e80, e72, e64, e56, e32, e24, e16, e8, ← hbx, ← hbp, ← h12, ← h13, ← hdi, ← hsi,
      ← ConLecheX86.Prove.F11.G4.P4.word_u32 hNP, ← ConLecheX86.Prove.F11.G4.P4.word_of_toNat hdx]
    simp only [hi32, G4T.IbTargetMajorOf.cells, MjA.ma]
    rw [pure_sepConj_of_true trivial, ← hdi]
    xsep hm
  · show (a.a.keys.length - 0) * 2 ^ 34 < (a.a.keys.length + 1) * 2 ^ 34
    lia

omit [XHost] in
/-- The frame's words, given up as bytes. -/
theorem frameCells_mem (a : IArgs T MjA) (ra : Int64) (t : MachineData) (s : BitVec 64) :
    FrameCells T a ra t s ⊢ memRegion (s + 88#64) 8 ∗ (memRegion (s + 80#64) 8 ∗ (memRegion (s + 72#64) 8 ∗
      (memRegion (s + 64#64) 8 ∗ (memRegion (s + 56#64) 8 ∗ (memRegion (s + 32#64) 24 ∗ (memRegion (s + 24#64) 8 ∗
      (memRegion (s + 16#64) 8 ∗ (memRegion (s + 8#64) 8 ∗ memRegion s 8)))))))) := by
  unfold FrameCells
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (entails_refl _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (pointsTo64_memRegion _ _)))))))))

set_option maxHeartbeats 1000000 in
theorem r_key {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hconst : (mkConstK T nd).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (a : IArgs T MjA) (R : SepProp) (ra : Int64) (t : MachineData) (g : KG T) :
    (cuts T L nd a R ra t).Region ((mjEC T L nd).Outcome 0 a R ra t) (.key g) := by
  xenter hk
  obtain ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hrbx, hr12, hr13, hi, hml, htl,
    hfl, hdone, ⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, henv, hres⟩ := hpre
  obtain ⟨⟨-, -, ⟨-, -, -, -, -, -, hshape, hMsN, hMsI, hMsC, hnP, hpl32, hpla, hrs, hkeys, hklive, hOb, hMroom⟩, -, hφt,
    hlim, hneed, -⟩, -⟩ := id hargs
  obtain ⟨-, hra, ⟨hmoacc, hKr, hOw⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (nd + 96) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs88 : s.regs.rsp.toBitVec.toNat + 88 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 88) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hkwl : a.a.kw.length = 3 * a.a.keys.length := hkeys.1
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 88) (by lia)
  have hts : t.regs.rsp.toBitVec - BitVec.ofNat 64 88 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  rw [hts] at hsr hsw
  simp only [KeyMem, FrameCells]
  by_cases hz : g.i = a.a.keys.length
  · xrun hk
    case h.hf =>
      exfalso
      rename_i hnz
      have hne : (s.regs.r12.toBitVec == 0#64) = false := by assumption
      have := beq_eq_false_iff_ne.1 hne
      apply this; apply BitVec.eq_of_toNat_eq; rw [hr12, hz, Nat.sub_self]; rfl
    case ht =>
      have htk : a.a.kw.take (3 * g.i) = a.a.kw := List.take_of_length_le (by lia)
      have hdr : a.a.kw.drop (3 * g.i) = [] := List.drop_of_length_le (by lia)
      have h88t : a.lo.toNat + 88 ≤ t.regs.rsp.toBitVec.toNat := by
        have : (mjSig nd).need = nd + 96 := rfl
        lia
      obtain ⟨e88, e80, e72, e64, e56, e32, e24, e16, e8⟩ := ConLecheX86.Prove.F11.G4.P4.addr88 t.regs.rsp.toBitVec
      xend
      rw [mjEC, ConLecheX86.F2.Prove.F11.Nest.ibWEC_outcome]
      have hm2 := Satisfies.mono (sepConj_mono_left (frameCells_mem T a ra t s.regs.rsp.toBitVec)) hm
      rw [htk, hdr, pointsToWords64RO_nil, sepConj_emp, hz, Nat.sub_self, Nat.mul_zero, memRegion_zero,
        emp_sepConj, ← hts, e88, e80, e72, e64, e56, e32, e24, e16, e8] at hm2
      refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T g.msd g.σ g.x g.φ g.rt ?_ (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14, h15⟩
        hkept ⟨MjDone.last T _ _ _ _ hdone (hml.trans hz), fun M hM => hres M hM, hrep, hgeo, hka, hext, hφ, hext_pk, hrt,
          hroom⟩ henv ?_
      · show s.regs.rsp.toBitVec + 96#64 = t.regs.rsp.toBitVec + 8#64
        rw [htsp, BitVec.add_assoc]; rfl
      · have hout : ∀ s' : MachineData, (X86WP.Heap.pointsToWords64 a.a.O g.tms.flatten ∗
            majSegs a.a g.msd g.tms a.rt g.rt) ⊢ mjOut a.a g.msd s' a.rt g.rt := by
          intro s'
          unfold mjOut
          refine entails_trans ?_ (sepExists_intro g.tms)
          exact pure_intro ⟨htl.trans hz, hml.trans hz⟩
        simp only [mjSig]
        refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (hout _)))))))) ?_
        rw [ConLecheX86.Prove.F11.G4.P4.frame11 h88t]
        xsep hm2
  · have hlt : g.i < a.a.keys.length := by lia
    have h3 : 3 * g.i < a.a.kw.length := by lia
    have hcs : a.a.kw.drop (3 * g.i) = a.a.kw[3 * g.i] :: a.a.kw.drop (3 * g.i + 1) := List.drop_eq_getElem_cons h3
    rw [hcs, pointsToWords64RO_cons, ← hrbx]
    have hrd : RdOK s.regs.rbx.toBitVec 8 := by
      rw [hrbx]; exact hKr.sub _ _ (by lia)
    have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have hsplit : memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) =
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
          memRegion a.lo ((s.regs.rsp.toBitVec - 8#64).toNat - a.lo.toNat) := by
      rw [memRegion_split_below (n := 8) (by lia), hsub]
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 96) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at this
    have hkd : a.a.keys[g.i] = kAt T a g.i := by
      simp only [kAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    have hkm : kAt T a g.i ∈ a.a.keys := hkd ▸ List.getElem_mem hlt
    obtain ⟨hkind, hklvl, hkds⟩ := hkeys.2 g.i hlt
    have hgd : a.a.kw.getD (3 * g.i) 0#64 = a.a.kw[3 * g.i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3]; rfl
    xrun hk
    case ht.h.h.h.h.h.h =>
      exfalso
      have hz' : s.regs.r12.toBitVec = 0#64 := by assumption
      have : s.regs.r12.toBitVec.toNat = 0 := by rw [hz']; rfl
      lia
    xcallK hconst with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim,
        ⟨(kAt T a g.i).ind, (kAt T a g.i).lvls⟩⟩ : KArgs T.V NuArgs) (frame := F1)
    case hmem => delta ConLecheX86.F2.Prove.F7.KAt; dsimp only; xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 a.a.kw[3 * g.i])).toNat = _
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), ← hgd, ← hkd]
        exact hkind
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.kw[3 * g.i] >>> 32))).toNat = _
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), ← hgd, ← hkd]
        exact hklvl
      · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (hklive _ hkm).1
        rw [Link.decodeN_ext hext hn]; rfl
      · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (hklive _ hkm).2.1
        rw [Link.decodeLs_ext hext hn]; rfl
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hka
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ?_)
      rw [mjEC, ConLecheX86.F2.Prove.F11.Nest.ibWEC_outcome]
      refine ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · repeat (first | with_reducible exact hm' | replace hm' := ConLecheX86.Prove.F11.G4.P4.anyAbs hm')
    case hret =>
      intro s1 v σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      have hv32 : v < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hres1.2
      have hc : @internEF2 RState T.I (.const (a.a.keys[g.msd.length]'(by lia)).ind
          (a.a.keys[g.msd.length]'(by lia)).lvls) g.σ = .ok (v, σ1) := by
        simp only [hml, hkd]; exact hM1
      have hcont := MjDone.const T _ _ _ _ hdone (by lia) hc
      simp only [hml, hkd] at hcont
      xrun hk
      xcut (.app ⟨g.i, σ1, x1, φ1, g.rt, g.msd, g.tms⟩ 0 v)
      · unfold AppRegs FrameRegs StateOK
        have hr1 : s1.regs.rax.toBitVec.toNat = v := hres1.1
        refine ⟨⟨htsp, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hrbx, hr12, hr13, hlt, hml, htl,
          hfl, rfl, ?_, Nat.zero_le _, hres1.2, hcont, ⟨hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1),
          ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hrt, hroom⟩, ?_,
          fun M hM => (hres M hM).ext hext1⟩
        · first | rfl | exact hdf
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = v
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hr1, Nat.mod_eq_of_lt hv32]
          exact Nat.mod_eq_of_lt (Nat.lt_trans hv32 (by decide))
        · show L.img x1.env = a.a.E
          rw [show x1.env = g.x.env from hgeo1.2.2.1]; exact henv
      · simp only [KeyMem, FrameCells]
        rw [hcs, pointsToWords64RO_cons, ← hrbx]
        xsep hm
      · show (a.a.keys.length - g.i) * 2 ^ 34 - 1 - 0 < (a.a.keys.length - g.i) * 2 ^ 34
        lia

end ConLecheX86.F2.Prove.F11.G4.P4
