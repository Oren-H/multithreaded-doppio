import ConLecheX86.Prove.F11.Drv.PassRec
import ConLecheX86.Prove.F11.Drv.PassRecR
import ConLecheX86.Prove.F11.Drv.PassMonoPL
import ConLecheX86.Prove.F11.G4.P4BlockSpecX
import ConLecheX86.Prove.F11.Drv.CheckBlockPassCode
import ConLecheX86.Prove.F11.Drv.CheckBlockPassShape
import ConLecheX86.Prove.F11.Drv.CheckBlockPassModel
import ConLecheX86.Prove.F11.Drv.ROCoh
import ConLecheX86.M4b.Proof.Rerun
import ConLecheX86.Prove.F11.NestState.Contracts
import ConLecheX86.Prove.F11.NestState.Freeze
import ConLecheX86.Prove.F11.NestN.NctxForms
import ConLecheX86.Prove.F11.G4.P4BlockSpec
import ConLecheX86.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.Prove.F11.G2.Ctors
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.RoomLend
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.PassSpecE
import ConLecheX86.F2.Prove.F11.Drv.PassMonoPL
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpecX
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpec
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockPassModel
import ConLecheX86.F2.Prove.F11.G2.Ctors
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.Prove.Kept.XGet

open Kraken.X64

set_option autoImplicit false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.Pass
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.Pass

open_if_ns ConLecheX86.F2.Prove.F11.Drv
open ConLecheX86.Prove.F11.Drv.CheckBlockPassCode
open ConLecheX86.Prove.F11.Drv.PassShape (HdrCopy)

variable [XHost]

/-! ## Small facts -/

omit [XHost] in
theorem frame7 {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗
      (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 56#64).toNat - lo.toNat))))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 56) h, show (56 : Nat) = 8 + 48 from rfl, memRegion_split _ 8 48 (by decide),
    show (48 : Nat) = 8 + 40 from rfl, memRegion_split _ 8 40 (by decide),
    show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) = r - 56#64 := rfl
  have e2 : r - 56#64 + BitVec.ofNat 64 8 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r.toNat - (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) - lo.toNat = (r - 56#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  simp only [sepConj_assoc]

omit [XHost] in
theorem sat_pure_front {φ : Prop} {P : SepProp} {m : Mem 64} (hm : m ⊨ ⌜φ⌝ ∗ P) : φ ∧ m ⊨ P := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

omit [XHost] in
theorem sat_exists {α : Sort _} {P : α → SepProp} {m : Mem 64} (hm : m ⊨ ∃∗ x, P x) : ∃ x, m ⊨ P x := by
  obtain ⟨h, ⟨x, hh⟩, hk⟩ := hm
  exact ⟨x, h, hh, hk⟩

omit [XHost] in
theorem ROCells_append (R1 R2 : RO) : ROCells (R1 ++ R2) = ROCells R1 ∗ ROCells R2 := by
  induction R1 with
  | nil => simp only [List.nil_append, ROCells, emp_sepConj]
  | cons c R ih => simp only [List.cons_append, ROCells, ih, sepConj_assoc]

theorem ROAcc_append {R1 R2 : RO} (h1 : ROAcc R1) (h2 : ROAcc R2) : ROAcc (R1 ++ R2) := by
  induction R1 with
  | nil => simpa using h2
  | cons c R ih => exact ⟨h1.1, ih h1.2⟩

/-! ## The cut, the regions' states -/

variable (T : TierI)

abbrev PC (FA : FlagsView) (nd : Nat) := passIC T (PassRecR FA) TailStore (PassPS FA) nd

abbrev PCE (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (FA : FlagsView) (nd : Nat) :=
  passICE T L (PassRecG FA) (TailStoreK T) (PassPS FA) nd

/-- The entry's memory. -/
def ERest (a : IArgs T PassA) (R : SepProp) (ra : Int64) (s : MachineData) : SepProp :=
  (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
    IbRoom a.S a.rb a.rt a.rl ∗ (ROCells a.a.R ∗ a.a.b.cells) ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

/-- The one cut: the entry. -/
def cuts2 (FA : FlagsView) (nd : Nat) (a : IArgs T PassA) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts Unit where
  lab _ := "ib_check_block_pass"
  pre _ s := s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (PC T FA nd).args a s ∧ (PC T FA nd).acc a s
  mem _ s := SepProp.Satisfies (ERest T a R ra s)
  meas _ _ := 0

/-- **A give-up of the pass** (`ibC.out_end_of` at `PC`'s room-base form `ibCP`, through `ibWC_outcome`). -/
theorem pc_end {L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V} {FA : FlagsView} {nd : Nat} {a : IArgs T PassA} {F : SepProp} {ra : Int64}
    {t t' st : MachineData}
    {pc : Int64} (h : ConLecheX86.Prove.Exit.GiveUpAt t' pc st) (h14 : t'.regs.r14 = t.regs.r14)
    (h15 : t'.regs.r15 = t.regs.r15) (hk : Kept t t') (hm : st.dmem ⊨ anyHeap ∗ F) :
    (PCE T L FA nd).Outcome 0 a F ra t ⟨st, pc⟩ := by
  unfold PCE passICE ibXCPS
  exact ibXWC.out_end_of T h h14 h15 hk hm

/-- The run's target (the contract's outcome). -/
abbrev Tg (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (FA : FlagsView) (nd : Nat) (a : IArgs T PassA) (R : SepProp) (ra : Int64)
    (t : MachineData) : MachineState → Prop :=
  (cuts2 T FA nd a R ra t).Tgt ((PCE T L FA nd).Outcome 0 a R ra t) 0

/-- The knot state at a cut: the model state, the image, the fuel, the room's top. -/
structure KS where
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64

/-- What every call hands on of the knot state (the view `fe`). -/
def KS.OK (a : IArgs T PassA) (fe : EnvV) (g : KS T) : Prop :=
  KRep T.V fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl

/-- The knot's cells at a cut. -/
def KS.cells (a : IArgs T PassA) (g : KS T) : SepProp :=
  KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl

/-- The frame at a call's return (`rsp` = the entry's `- 56`): the return address, the four saved registers, the
unused local `[rsp + 16]`, the locals `l1` at `[rsp + 8]` and `l0` at `[rsp]`, the stack area below, the caller's
frame. -/
def Fr (a : IArgs T PassA) (R : SepProp) (ra : Int64) (t s : MachineData) (l1 l0 : SepProp) : SepProp :=
  ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗ l1 ∗ l0 ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

/-- **Regions 2, 3: the spent room `[a.rt, rt)` as one span** (each byte owned or read-only;
the new SHAPE header's frozen chunk lies inside it, held twice). -/
def Sp1 (a : IArgs T PassA) (rt : BitVec 64) : SepProp := PassRoom.RoomSpan a.rt rt

/-- **Regions 4 .. 7: the spent room around the NCTX's 128 bytes `[C, C + 128)`** (`ctxSig.out`'s two spans, the
room before them joined in). -/
def SpN (a : IArgs T PassA) (C rt : BitVec 64) : SepProp :=
  PassRoom.RoomSpan a.rt C ∗ PassRoom.RoomSpan (C + 128#64) rt

/-- **Regions 8 .. 10: and the room the two seeds calls used, `[Q, rt)`** (the SEEDS record and its lists given up
into it after `ib_nest_seeds`). -/
def SpQ (a : IArgs T PassA) (C rt3 Q rt : BitVec 64) : SepProp := SpN T a C rt3 ∗ PassRoom.RoomSpan Q rt

/-- The span grown by the owned bytes after it. -/
theorem sp1_grow (a : IArgs T PassA) {rt rt' : BitVec 64} (h1 : a.rt.toNat ≤ rt.toNat) (h2 : rt.toNat ≤ rt'.toNat) :
    Sp1 T a rt ∗ memRegion rt (rt'.toNat - rt.toNat) ⊢ Sp1 T a rt' := by
  unfold Sp1
  rw [← PassRoom.roomSpan_join h1 h2]
  exact sepConj_mono_right (memRegion_entails_roomBytes _ _)

/-- Region 1's span: the room before the new SHAPE header, a copy of the header's nine words, the
room after it (`ciIC`'s out). -/
theorem sp1_entry (a : IArgs T PassA) {r1 rt1 : BitVec 64} {hdr1 : List (BitVec 64)} (hl1 : hdr1.length = 9)
    (h1 : a.rt.toNat ≤ r1.toNat) (h2 : r1.toNat + 72 ≤ rt1.toNat) :
    memRegion a.rt (r1.toNat - a.rt.toNat) ∗ (r1 ↦₆₄ᵣ* hdr1) ∗
      memRegion (r1 + 72#64) (rt1.toNat - (r1.toNat + 72)) ⊢ Sp1 T a rt1 := by
  have hlt := rt1.isLt
  have e72 : (r1 + 72#64).toNat = r1.toNat + 72 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  unfold Sp1
  rw [← PassRoom.roomSpan_join (y := r1) h1 (by lia),
    ← PassRoom.roomSpan_join (x := r1) (y := r1 + 72#64) (by rw [e72]; lia) (by rw [e72]; lia)]
  refine sepConj_mono (memRegion_entails_roomBytes _ _) (sepConj_mono ?_ ?_)
  · simp only [PassRoom.RoomSpan]
    rw [e72, show r1.toNat + 72 - r1.toNat = 8 * hdr1.length by rw [hl1]; lia]
    exact roomBytes_of_words64RO r1 hdr1 (by rw [hl1]; lia)
  · simp only [PassRoom.RoomSpan]; rw [e72]; exact memRegion_entails_roomBytes _ _

/-- Region 3's spans: `ctxSig.out`'s two spans around the NCTX's 128 bytes, the first joined to the
room before it. -/
theorem spN_of_ctx (a : IArgs T PassA) {rt C rt' : BitVec 64} (h1 : a.rt.toNat ≤ rt.toNat) (h2 : rt.toNat ≤ C.toNat)
    (h3 : C.toNat + 128 ≤ rt'.toNat) :
    Sp1 T a rt ∗ RoomBytes rt (C.toNat - rt.toNat) ∗ RoomBytes (C + 128#64) (rt'.toNat - (C.toNat + 128)) ⊢
      SpN T a C rt' := by
  have hlt := rt'.isLt
  have e : (C + 128#64).toNat = C.toNat + 128 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hj := PassRoom.roomSpan_join h1 h2
  simp only [PassRoom.RoomSpan] at hj
  unfold Sp1 SpN
  simp only [PassRoom.RoomSpan]
  rw [← sepConj_assoc, hj, e]
  exact entails_refl _

/-- The memory at a cut: the read-only copies given up (`anyHeap`, dropped at the end), the spent room's bytes not
in `Own` as spans, the chunks made and frozen (`Rn`), the
entry's chunks and block, the knot, what the later calls need (`Own`), the frame. -/
def CutMem (a : IArgs T PassA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : KS T) (Rn : RO)
    (Sp Own l1 l0 : SepProp) : SepProp :=
  anyHeap ∗ Sp ∗ ROCells Rn ∗ (ROCells a.a.R ∗ a.a.b.cells) ∗ KS.cells T a g ∗ Own ∗ Fr T a R ra t s l1 l0

/-- The registers and the entry's facts at every cut. -/
def RegC (FA : FlagsView) (nd : Nat) (a : IArgs T PassA) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧ t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (PC T FA nd).args a s0 ∧ (PC T FA nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8

/-- **Region 2** (from the return of `ib_check_inds`: the suffix after element 6 of `b0`, its label and the first six instructions, to the end). -/
def Reg2 (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (FA : FlagsView) (nd : Nat) (k : Nat) (a : IArgs T PassA) (R : SepProp) (ra : Int64) (t : MachineData) :
    Prop :=
  ∀ (s : MachineData) (g : KS T) (fe1 : EnvV) (p1 : BlockShape) (r1 : BitVec 64) (hdr0 hdr1 : List (BitVec 64)),
    RegC T FA nd a t s → s.regs.rax.toBitVec = r1 → KS.OK T a fe1 g →
    @checkBlockIndsF2 RState T.I a.a.mode a.fe a.a.p a.a.isRec a.σ = .ok ((fe1, p1), g.σ) →
    G2.ShapeLive g.σ.store p1 → a.rt.toNat ≤ r1.toNat → r1.toNat + 72 ≤ g.rt.toNat → ROAcc [(r1, hdr1)] →
    InRO a.a.R a.a.pa hdr0 → hdr0.length = 9 → HdrCopy hdr0 hdr1 p1.resSort p1.isProp → ROCoh a.a.R →
    (∀ ms ∈ p1.members, 3 * (p1.nP + ms.nIdx) < 2 ^ 32) →
    wpS (b0.drop 7) (fun s' => Runs (Host.addrOf (k + List.length b0)) s' (Tg T L FA nd a R ra t))
      (fun a' s' => Runs a' s' (Tg T L FA nd a R ra t)) s
      (SepProp.Satisfies (CutMem T a R ra t s g [(r1, hdr1)] (Sp1 T a g.rt) emp
        (memRegion (s.regs.rsp.toBitVec + 8#64) 8) (memRegion s.regs.rsp.toBitVec 8)))

/-- The chunks after `ib_check_inds`: its new SHAPE header, frozen, before the caller's. -/
abbrev R1 (a : IArgs T PassA) (r1 : BitVec 64) (hdr1 : List (BitVec 64)) : RO := [(r1, hdr1)] ++ a.a.R

/-- **What `ib_check_inds` handed on** (region 2 adds the SHAPE's views at the new chunks). -/
def IndsOK (FA : FlagsView) (a : IArgs T PassA) (fe1 : EnvV) (p1 : BlockShape) (σ1 : RState) (r1 : BitVec 64)
    (hdr0 hdr1 : List (BitVec 64)) : Prop :=
  @checkBlockIndsF2 RState T.I a.a.mode a.fe a.a.p a.a.isRec a.σ = .ok ((fe1, p1), σ1) ∧
    a.rt.toNat ≤ r1.toNat ∧ ROAcc [(r1, hdr1)] ∧ InRO a.a.R a.a.pa hdr0 ∧ hdr0.length = 9 ∧
    HdrCopy hdr0 hdr1 p1.resSort p1.isProp ∧ ROCoh a.a.R ∧ ShapeRd (R1 T a r1 hdr1) a.a.b r1 p1 ∧
    FA (R1 T a r1 hdr1) r1 p1

def CtorFieldsB (p : BlockShape) : Prop := ∀ m ∈ p.members, ∀ c ∈ m.ctors, 3 * c.2 < 2 ^ 32

/-- **Region 3** (from the return of `ib_check_ctors`, the suffix after element 13). -/
def Reg3 (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (FA : FlagsView) (nd : Nat) (k : Nat) (a : IArgs T PassA) (R : SepProp) (ra : Int64) (t : MachineData) :
    Prop :=
  ∀ (s : MachineData) (g : KS T) (fe1 : EnvV) (p1 : BlockShape) (σ1 : RState) (r1 : BitVec 64)
    (hdr0 hdr1 : List (BitVec 64)),
    RegC T FA nd a t s → s.regs.rbx.toBitVec = r1 → KS.OK T a fe1 g → IndsOK T FA a fe1 p1 σ1 r1 hdr0 hdr1 →
    @checkBlockCtorsF2 RState T.I a.a.mode fe1 fe1 p1 p1.members σ1 = .ok ((), g.σ) →
    G2.ShapeLive g.σ.store p1 → (∀ ms ∈ p1.members, 3 * (p1.nP + ms.nIdx) < 2 ^ 32) → CtorFieldsB p1 →
    wpS (b0.drop 14) (fun s' => Runs (Host.addrOf (k + List.length b0)) s' (Tg T L FA nd a R ra t))
      (fun a' s' => Runs a' s' (Tg T L FA nd a R ra t)) s
      (SepProp.Satisfies (CutMem T a R ra t s g [(r1, hdr1)] (Sp1 T a g.rt) emp
        (memRegion (s.regs.rsp.toBitVec + 8#64) 8) (memRegion s.regs.rsp.toBitVec 8)))

def NctxP (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64)) : Prop :=
  cw.length = 11 ∧ (lo32 cw 0).toNat = ctx.names.length ∧ (hi32 cw 0).toNat = ctx.nP ∧
    ctx.params.length = ctx.nP ∧ ctx.nIdxs.length = ctx.names.length ∧
    ctx.formers.length = ctx.names.length ∧ holes.length = ctx.names.length ∧
    (cw.getD 3 0#64).toNat = ctx.lps.length ∧ (lo32 cw 7).toNat = ctx.sort ∧ (hi32 cw 7).toNat = ctx.lvls ∧
    cw.getD 8 0#64 = (if ctx.bound then 1#64 else 0#64) ∧ cw.getD 10 0#64 = 0#64 ∧ RdOK C 88

/-- **The NCTX's cells at its words `cw`** (`Nest.NctxFix`'s spatial part). -/
def NctxBody (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64)) : SepProp :=
  (C ↦₆₄ᵣ* cw) ∗ HsRO (cw.getD 1 0#64) ctx.names ∗ LpsRO (cw.getD 2 0#64) ctx.lps ∗
    HsRO (cw.getD 4 0#64) ctx.params ∗ Nest.NsRO (cw.getD 5 0#64) ctx.nIdxs ∗
    HsRO (cw.getD 6 0#64) (ctx.formers.map (·.type)) ∗ HsRO (cw.getD 9 0#64) holes

theorem nctxFix_eq (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) :
    Nest.NctxFix C ctx holes = ∃∗ cw, ⌜NctxP C ctx holes cw⌝ ∗ NctxBody C ctx holes cw := rfl

def NctxOK (σ2 σ3 : RState) (p1 : BlockShape) (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (rt rt' : BitVec 64) :
    Prop :=
  @blockNestCtxMkF2 RState T.I p1 σ2 = .ok ((ctx, holes), σ3) ∧ rt.toNat ≤ C.toNat ∧ C.toNat + 128 ≤ rt'.toNat ∧
    Nest.NsAcc C ∧ WrOK (C + 120#64) 8 ∧ (∀ h ∈ holes, LiveE σ3.store h) ∧ (∀ f ∈ ctx.params, LiveE σ3.store f) ∧
    Leaf.LiveLs σ3.store ctx.lvls ∧ ctx.nP + ctx.names.length < 2 ^ 32 ∧
    σ3.store.WF ∧ σ3.store.ctx = []

/-- **Region 4** (from the return of `ib_block_nest_ctx`, the suffix after element 15). -/
def Reg4 (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (FA : FlagsView) (nd : Nat) (k : Nat) (a : IArgs T PassA) (R : SepProp) (ra : Int64) (t : MachineData) :
    Prop :=
  ∀ (s : MachineData) (g : KS T) (fe1 : EnvV) (p1 : BlockShape) (σ1 σ2 : RState) (r1 : BitVec 64)
    (hdr0 hdr1 : List (BitVec 64)) (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64))
    (rt2 : BitVec 64),
    RegC T FA nd a t s → s.regs.rbx.toBitVec = r1 → s.regs.rax.toBitVec = C → KS.OK T a fe1 g →
    IndsOK T FA a fe1 p1 σ1 r1 hdr0 hdr1 →
    @checkBlockCtorsF2 RState T.I a.a.mode fe1 fe1 p1 p1.members σ1 = .ok ((), σ2) →
    NctxOK T σ2 g.σ p1 C ctx holes rt2 g.rt → NctxP C ctx holes cw → a.rt.toNat ≤ rt2.toNat →
    G2.ShapeLive g.σ.store p1 → CtorFieldsB p1 →
    wpS (b0.drop 16) (fun s' => Runs (Host.addrOf (k + List.length b0)) s' (Tg T L FA nd a R ra t))
      (fun a' s' => Runs a' s' (Tg T L FA nd a R ra t)) s
      (SepProp.Satisfies (CutMem T a R ra t s g [(r1, hdr1)] (SpN T a C g.rt)
        (NctxBody C ctx holes cw ∗ Nest.NsCells C ({} : NestState) ∗ ((C + 120#64) ↦₆₄ 0#64))
        (memRegion (s.regs.rsp.toBitVec + 8#64) 8) (memRegion s.regs.rsp.toBitVec 8)))

/-- **What the calls up to `ib_block_nest_ctx` handed on** (`Reg4`'s facts, bundled; `rt3` the top after it). -/
def F4 (FA : FlagsView) (a : IArgs T PassA) (fe1 : EnvV) (p1 : BlockShape) (σ1 σ2 σ3 : RState) (r1 : BitVec 64)
    (hdr0 hdr1 : List (BitVec 64)) (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (rt2 rt3 : BitVec 64) :
    Prop :=
  IndsOK T FA a fe1 p1 σ1 r1 hdr0 hdr1 ∧
    @checkBlockCtorsF2 RState T.I a.a.mode fe1 fe1 p1 p1.members σ1 = .ok ((), σ2) ∧
    NctxOK T σ2 σ3 p1 C ctx holes rt2 rt3 ∧ a.rt.toNat ≤ rt2.toNat ∧ CtorFieldsB p1

/-- **What `ib_check_block_classes` handed on**: its ghost `x` (at the SHAPE `p1` at `r1`, words `hdr1`, and the
parameters `ctx.params`), its member and RS words and level list those of the entry SHAPE's `GShape`, its
entry facts (`CbA.regs` at the call's entry state), its model step (`σ3` to `σ4`), its
`res` at `σ4`. -/
def ClsOK (a : IArgs T PassA) (fe1 : EnvV) (p1 : BlockShape) (σ3 σ4 : RState) (r1 : BitVec 64)
    (hdr1 : List (BitVec 64)) (ctx : NestCtx) (cw : List (BitVec 64)) (x : G4.P4.CbA) (rd : ClassRead)
    (ms : List TargetMajor) : Prop :=
  x.mode = a.a.mode ∧ x.p = p1 ∧ x.pA = r1 ∧ x.hdr = hdr1 ∧ x.params = ctx.params ∧ x.L = cw.getD 4 0#64 ∧
    (∃ hdrG cwG, Dgen.GShape a.a.R a.a.b a.a.pa a.a.p x.lv a.a.block hdrG x.mw cwG x.rs) ∧
    (∃ s' : MachineData, G4.P4.CbA.regs σ3 x s') ∧ σ3.store.Ext σ4.store ∧
    @checkBlockClassesF2 RState T.I a.a.mode fe1 p1 ctx.params σ3 = .ok ((rd, ms), σ4) ∧
    ∀ M ∈ ms, G4T.AllLiveH σ4.store M.ds ∧ (∃ w, σ4.store.node? M.ind = some (.n w)) ∧
      (M.member = none → (σ4.store.lsLen? M.lvls).isSome) ∧ (∃ D, M.nIdx ≤ D ∧ 3 * D < 2 ^ 32) ∧
      (M.member = none → ∀ c ∈ M.ctors, 3 * c.2 < 2 ^ 32)

/-- **Region 5** (from the return of `ib_check_block_classes`, the suffix after element 20): the classes' `out` at
this state (its `rax` the RD), in the room `[rt3, g.rt)`. -/
def Reg5 (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (FA : FlagsView) (nd : Nat) (k : Nat) (a : IArgs T PassA) (R : SepProp) (ra : Int64) (t : MachineData) :
    Prop :=
  ∀ (s : MachineData) (g : KS T) (fe1 : EnvV) (p1 : BlockShape) (σ1 σ2 σ3 : RState) (r1 : BitVec 64)
    (hdr0 hdr1 : List (BitVec 64)) (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64))
    (rt2 rt3 : BitVec 64) (x : G4.P4.CbA) (rd : ClassRead) (ms : List TargetMajor)
    (E0 : ConLecheX86.Prove.Env.EnvImg),
    RegC T FA nd a t s → s.regs.rbx.toBitVec = r1 → s.regs.rbp.toBitVec = C → KS.OK T a fe1 g →
    F4 T FA a fe1 p1 σ1 σ2 σ3 r1 hdr0 hdr1 C ctx holes rt2 rt3 → NctxP C ctx holes cw →
    ClsOK T a fe1 p1 σ3 g.σ r1 hdr1 ctx cw x rd ms →
    G2.ShapeLive g.σ.store p1 → ClsLive T g.σ.store rd ms → Nest.EnvPfxKeep E0 (L.img g.x.env) →
    wpS (b0.drop 21) (fun s' => Runs (Host.addrOf (k + List.length b0)) s' (Tg T L FA nd a R ra t))
      (fun a' s' => Runs a' s' (Tg T L FA nd a R ra t)) s
      (SepProp.Satisfies (CutMem T a R ra t s g [(r1, hdr1)] (SpN T a C rt3)
        (NctxBody C ctx holes cw ∗ Nest.NsCells C ({} : NestState) ∗ ((C + 120#64) ↦₆₄ 0#64) ∗
          G4.P4.cbcOutE E0 x (rd, ms) s rt3 g.rt)
        (memRegion (s.regs.rsp.toBitVec + 8#64) 8) (memRegion s.regs.rsp.toBitVec 8)))

def PosOK (a : IArgs T PassA) (fe1 : EnvV) (p1 : BlockShape) (σ4 σ5 : RState) (ctx : NestCtx) (holes : List Handle)
    (outs : List (List (List NestFieldKind × Handle))) (ns : NestState) (O rt4 rt5 : BitVec 64) : Prop :=
  @NestN.Nctx.posTail RState T.I a.a.mode fe1 ctx holes p1 σ4 = .ok ((outs, ns), σ5) ∧
    rt4.toNat ≤ rt5.toNat ∧ a.rt.toNat ≤ rt4.toNat ∧
    σ4.store.Ext σ5.store ∧ Nest.NsRoomOK ns rt5

/-- **The cells kept from the positivity check to the end**: the NCTX's words 0-10, the classes' `out` (at their
return state `s5`), the positivity check's span `[rt4, rt5)`,
`NC_KFLAT` = the answer. -/
def Keep (E0 : ConLecheX86.Prove.Env.EnvImg) (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64)) (x : G4.P4.CbA)
    (rd : ClassRead)
    (ms : List TargetMajor) (s5 : MachineData) (rt3 rt4 : BitVec 64) (rt5 : BitVec 64)
    (outs : List (List (List NestFieldKind × Handle))) : SepProp :=
  NctxBody C ctx holes cw ∗ G4.P4.cbcOutE E0 x (rd, ms) s5 rt3 rt4 ∗ RoomBytes rt4 (rt5.toNat - rt4.toNat) ∗
    ((C + 120#64) ↦₆₄ BitVec.ofNat 64 (NestN.Nctx.flatCode outs))

/-- **Region 6** (from the return of `ib_check_positivity`, the suffix after element 24): `eax` = the answer, the
state words `NsCells C ns`. -/
def Reg6 (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (FA : FlagsView) (nd : Nat) (k : Nat) (a : IArgs T PassA) (R : SepProp) (ra : Int64) (t : MachineData) :
    Prop :=
  ∀ (s : MachineData) (g : KS T) (fe1 : EnvV) (p1 : BlockShape) (σ1 σ2 σ3 σ4 : RState) (r1 : BitVec 64)
    (hdr0 hdr1 : List (BitVec 64)) (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64))
    (rt2 rt3 : BitVec 64) (x : G4.P4.CbA) (rd : ClassRead) (ms : List TargetMajor) (s5 : MachineData) (rt4 : BitVec 64)
    (outs : List (List (List NestFieldKind × Handle))) (ns : NestState) (O : BitVec 64)
    (E0 : ConLecheX86.Prove.Env.EnvImg),
    RegC T FA nd a t s → s.regs.rbx.toBitVec = r1 → s.regs.rbp.toBitVec = C →
    s.regs.r12.toBitVec = s5.regs.rax.toBitVec → s.regs.rax.toBitVec.toNat = NestN.Nctx.flatCode outs →
    KS.OK T a fe1 g → F4 T FA a fe1 p1 σ1 σ2 σ3 r1 hdr0 hdr1 C ctx holes rt2 rt3 → NctxP C ctx holes cw →
    ClsOK T a fe1 p1 σ3 σ4 r1 hdr1 ctx cw x rd ms → PosOK T a fe1 p1 σ4 g.σ ctx holes outs ns O rt4 g.rt →
    G2.ShapeLive g.σ.store p1 →
    (PassLaws T → ∀ e ∈ ns.ctorNfs.toList, Dgen.NfLive g.σ.store e) → ClsLive T σ4.store rd ms →
    Nest.EnvPfxKeep E0 (L.img g.x.env) →
    wpS (b0.drop 25) (fun s' => Runs (Host.addrOf (k + List.length b0)) s' (Tg T L FA nd a R ra t))
      (fun a' s' => Runs a' s' (Tg T L FA nd a R ra t)) s
      (SepProp.Satisfies (CutMem T a R ra t s g [(r1, hdr1)] (SpN T a C rt3)
        (Keep E0 C ctx holes cw x rd ms s5 rt3 rt4 g.rt outs ∗ Nest.NsCells C ns)
        (memRegion (s.regs.rsp.toBitVec + 8#64) 8) (memRegion s.regs.rsp.toBitVec 8)))

def Reg7 (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (FA : FlagsView) (nd : Nat) (k : Nat) (a : IArgs T PassA) (R : SepProp) (ra : Int64) (t : MachineData) :
    Prop :=
  ∀ (s : MachineData) (g : KS T) (fe1 : EnvV) (p1 : BlockShape) (σ1 σ2 σ3 σ4 σ5 : RState) (r1 : BitVec 64)
    (hdr0 hdr1 : List (BitVec 64)) (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64))
    (rt2 rt3 : BitVec 64) (x : G4.P4.CbA) (rd : ClassRead) (ms : List TargetMajor) (s5 : MachineData) (rt4 : BitVec 64)
    (outs : List (List (List NestFieldKind × Handle))) (ns : NestState) (O : BitVec 64) (Q : BitVec 64)
    (seeds : List (NestKey × Nat)) (dAs : List (BitVec 64))
    (E0 : ConLecheX86.Prove.Env.EnvImg),
    RegC T FA nd a t s → s.regs.rbx.toBitVec = r1 → s.regs.rbp.toBitVec = C →
    s.regs.r12.toBitVec = s5.regs.rax.toBitVec → s.regs.rax.toBitVec = Q →
    KS.OK T a fe1 g → F4 T FA a fe1 p1 σ1 σ2 σ3 r1 hdr0 hdr1 C ctx holes rt2 rt3 → NctxP C ctx holes cw →
    ClsOK T a fe1 p1 σ3 σ4 r1 hdr1 ctx cw x rd ms → PosOK T a fe1 p1 σ4 σ5 ctx holes outs ns O rt4 Q →
    @classSeedsF2 RState T.I ctx holes ms σ5 = .ok (seeds, g.σ) → σ5.store.Ext g.σ.store →
    (∀ sd ∈ seeds, NestN.KeyLive g.σ.store sd.1) →
    dAs.length = seeds.length → Q.toNat ≤ g.rt.toNat →
    RdOK Q (8 + 24 * seeds.length) → (∀ p ∈ seeds.zip dAs, RdOK p.2 (4 * p.1.1.ds.length)) →
    seeds.length < 2 ^ 64 →
    G2.ShapeLive g.σ.store p1 →
    (PassLaws T → ∀ e ∈ ns.ctorNfs.toList, Dgen.NfLive g.σ.store e) → ClsLive T σ4.store rd ms →
    Nest.EnvPfxKeep E0 (L.img g.x.env) →
    wpS (b0.drop 33) (fun s' => Runs (Host.addrOf (k + List.length b0)) s' (Tg T L FA nd a R ra t))
      (fun a' s' => Runs a' s' (Tg T L FA nd a R ra t)) s
      (SepProp.Satisfies (CutMem T a R ra t s g [(r1, hdr1)] (SpN T a C rt3)
        (Keep E0 C ctx holes cw x rd ms s5 rt3 rt4 Q outs ∗ Nest.NsCells C ns ∗
          (Q ↦₆₄ BitVec.ofNat 64 seeds.length) ∗ G4.P3.ClassSeeds.SeedsMade (Q + 8#64) seeds dAs ∗
          memRegion (Q + 8#64 + BitVec.ofNat 64 (24 * seeds.length)) (24 * (ms.length - seeds.length)) ∗
          G4.P3.ClassSeeds.SeedsGaps (G4.P3.ClassSeeds.seedsEnd Q ms.length) seeds dAs g.rt)
        (memRegion (s.regs.rsp.toBitVec + 8#64) 8)
        (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 (NestN.Nctx.flatCode outs))))

/-- **Region 8** (from the return of `ib_nest_seeds`, the suffix after element 35): the state words `NsCells C ns'`
(the SEEDS record and the KEYs given up), the room bounds the NFS count at the top. -/
def Reg8 (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (FA : FlagsView) (nd : Nat) (k : Nat) (a : IArgs T PassA) (R : SepProp) (ra : Int64) (t : MachineData) :
    Prop :=
  ∀ (s : MachineData) (g : KS T) (fe1 : EnvV) (p1 : BlockShape) (σ1 σ2 σ3 σ4 σ5 σ6 : RState) (r1 : BitVec 64)
    (hdr0 hdr1 : List (BitVec 64)) (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64))
    (rt2 rt3 : BitVec 64) (x : G4.P4.CbA) (rd : ClassRead) (ms : List TargetMajor) (s5 : MachineData) (rt4 : BitVec 64)
    (outs : List (List (List NestFieldKind × Handle))) (ns : NestState) (O : BitVec 64) (Q : BitVec 64)
    (seeds : List (NestKey × Nat)) (ns' : NestState)
    (E0 : ConLecheX86.Prove.Env.EnvImg),
    RegC T FA nd a t s → s.regs.rbx.toBitVec = r1 → s.regs.rbp.toBitVec = C →
    s.regs.r12.toBitVec = s5.regs.rax.toBitVec →
    KS.OK T a fe1 g → F4 T FA a fe1 p1 σ1 σ2 σ3 r1 hdr0 hdr1 C ctx holes rt2 rt3 → NctxP C ctx holes cw →
    ClsOK T a fe1 p1 σ3 σ4 r1 hdr1 ctx cw x rd ms → PosOK T a fe1 p1 σ4 σ5 ctx holes outs ns O rt4 Q →
    @classSeedsF2 RState T.I ctx holes ms σ5 = .ok (seeds, σ6) → (∀ sd ∈ seeds, NestN.KeyLive σ6.store sd.1) →
    @nestSeedsF2 RState T.I a.a.mode fe1 ctx seeds ns σ6 = .ok (ns', g.σ) → σ5.store.Ext g.σ.store →
    Nest.NsRoomOK ns' g.rt → Q.toNat ≤ g.rt.toNat →
    G2.ShapeLive g.σ.store p1 →
    (PassLaws T → ∀ e ∈ ns'.ctorNfs.toList, Dgen.NfLive g.σ.store e) → ClsLive T σ4.store rd ms →
    Nest.EnvPfxKeep E0 (L.img g.x.env) →
    wpS (b0.drop 36) (fun s' => Runs (Host.addrOf (k + List.length b0)) s' (Tg T L FA nd a R ra t))
      (fun a' s' => Runs a' s' (Tg T L FA nd a R ra t)) s
      (SepProp.Satisfies (CutMem T a R ra t s g [(r1, hdr1)] (SpQ T a C rt3 Q g.rt)
        (Keep E0 C ctx holes cw x rd ms s5 rt3 rt4 Q outs ∗ Nest.NsCells C ns')
        (memRegion (s.regs.rsp.toBitVec + 8#64) 8)
        (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 (NestN.Nctx.flatCode outs))))

/-- **Region 9** (from the return of `ib_nest_tbl`, the suffix after element 37): `rax` = the table `Lt` (= the top
after the nest seeds), `rdx` = its length; the table's words `as` and their NFS records. -/
def Reg9 (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (FA : FlagsView) (nd : Nat) (k : Nat) (a : IArgs T PassA) (R : SepProp) (ra : Int64) (t : MachineData) :
    Prop :=
  ∀ (s : MachineData) (g : KS T) (fe1 : EnvV) (p1 : BlockShape) (σ1 σ2 σ3 σ4 σ5 σ6 : RState) (r1 : BitVec 64)
    (hdr0 hdr1 : List (BitVec 64)) (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64))
    (rt2 rt3 : BitVec 64) (x : G4.P4.CbA) (rd : ClassRead) (ms : List TargetMajor) (s5 : MachineData) (rt4 : BitVec 64)
    (outs : List (List (List NestFieldKind × Handle))) (ns : NestState) (O : BitVec 64) (Q : BitVec 64)
    (seeds : List (NestKey × Nat)) (ns' : NestState) (Lt : BitVec 64) (as : List (BitVec 64))
    (E0 : ConLecheX86.Prove.Env.EnvImg),
    RegC T FA nd a t s → s.regs.rbx.toBitVec = r1 → s.regs.rbp.toBitVec = C →
    s.regs.r12.toBitVec = s5.regs.rax.toBitVec → s.regs.rax.toBitVec = Lt →
    s.regs.rdx.toBitVec = BitVec.ofNat 64 ns'.ctorNfs.size →
    KS.OK T a fe1 g → F4 T FA a fe1 p1 σ1 σ2 σ3 r1 hdr0 hdr1 C ctx holes rt2 rt3 → NctxP C ctx holes cw →
    ClsOK T a fe1 p1 σ3 σ4 r1 hdr1 ctx cw x rd ms → PosOK T a fe1 p1 σ4 σ5 ctx holes outs ns O rt4 Q →
    @classSeedsF2 RState T.I ctx holes ms σ5 = .ok (seeds, σ6) → (∀ sd ∈ seeds, NestN.KeyLive σ6.store sd.1) →
    @nestSeedsF2 RState T.I a.a.mode fe1 ctx seeds ns σ6 = .ok (ns', g.σ) → σ5.store.Ext g.σ.store →
    Nest.NsRoomOK ns' Lt → Q.toNat ≤ Lt.toNat →
    a.rt.toNat ≤ Lt.toNat → as.length = ns'.ctorNfs.size → g.rt.toNat = Lt.toNat + 8 * as.length →
    G2.ShapeLive g.σ.store p1 →
    (PassLaws T → ∀ e ∈ ns'.ctorNfs.toList, Dgen.NfLive g.σ.store e) → ClsLive T σ4.store rd ms →
    Nest.EnvPfxKeep E0 (L.img g.x.env) →
    wpS (b0.drop 38) (fun s' => Runs (Host.addrOf (k + List.length b0)) s' (Tg T L FA nd a R ra t))
      (fun a' s' => Runs a' s' (Tg T L FA nd a R ra t)) s
      (SepProp.Satisfies (CutMem T a R ra t s g [(r1, hdr1)] (SpQ T a C rt3 Q Lt)
        (Keep E0 C ctx holes cw x rd ms s5 rt3 rt4 Q outs ∗ Nest.NsCells C ns' ∗ (Lt ↦₆₄* as) ∗
          nfsCellsRO as ns'.ctorNfs.toList)
        (memRegion (s.regs.rsp.toBitVec + 8#64) 8)
        (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 (NestN.Nctx.flatCode outs))))

/-- **Region 10** (from the return of `ib_alloc`, the suffix after element 41: the seven stores, the epilogue, the
return): `rax` = the PASS record `pp` (= the top after the table), its 56 bytes; `r13` = the table, `[rsp + 8]` =
its length. -/
def Reg10 (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (FA : FlagsView) (nd : Nat) (k : Nat) (a : IArgs T PassA) (R : SepProp) (ra : Int64) (t : MachineData) :
    Prop :=
  ∀ (s : MachineData) (g : KS T) (fe1 : EnvV) (p1 : BlockShape) (σ1 σ2 σ3 σ4 σ5 σ6 : RState) (r1 : BitVec 64)
    (hdr0 hdr1 : List (BitVec 64)) (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64))
    (rt2 rt3 : BitVec 64) (x : G4.P4.CbA) (rd : ClassRead) (ms : List TargetMajor) (s5 : MachineData) (rt4 : BitVec 64)
    (outs : List (List (List NestFieldKind × Handle))) (ns : NestState) (O : BitVec 64) (Q : BitVec 64)
    (seeds : List (NestKey × Nat)) (ns' : NestState) (Lt : BitVec 64) (as : List (BitVec 64)) (pp : BitVec 64)
    (E0 : ConLecheX86.Prove.Env.EnvImg),
    RegC T FA nd a t s → s.regs.rbx.toBitVec = r1 → s.regs.rbp.toBitVec = C →
    s.regs.r12.toBitVec = s5.regs.rax.toBitVec → s.regs.r13.toBitVec = Lt → s.regs.rax.toBitVec = pp →
    KS.OK T a fe1 g → F4 T FA a fe1 p1 σ1 σ2 σ3 r1 hdr0 hdr1 C ctx holes rt2 rt3 → NctxP C ctx holes cw →
    ClsOK T a fe1 p1 σ3 σ4 r1 hdr1 ctx cw x rd ms → PosOK T a fe1 p1 σ4 σ5 ctx holes outs ns O rt4 Q →
    @classSeedsF2 RState T.I ctx holes ms σ5 = .ok (seeds, σ6) → (∀ sd ∈ seeds, NestN.KeyLive σ6.store sd.1) →
    @nestSeedsF2 RState T.I a.a.mode fe1 ctx seeds ns σ6 = .ok (ns', g.σ) → σ5.store.Ext g.σ.store →
    Nest.NsRoomOK ns' Lt → Q.toNat ≤ Lt.toNat →
    a.rt.toNat ≤ Lt.toNat → as.length = ns'.ctorNfs.size → pp.toNat = Lt.toNat + 8 * as.length →
    g.rt.toNat = pp.toNat + 56 → G2.ShapeLive g.σ.store p1 →
    (PassLaws T → ∀ e ∈ ns'.ctorNfs.toList, Dgen.NfLive g.σ.store e) → ClsLive T σ4.store rd ms →
    Nest.EnvPfxKeep E0 (L.img g.x.env) →
    wpS (b0.drop 42) (fun s' => Runs (Host.addrOf (k + List.length b0)) s' (Tg T L FA nd a R ra t))
      (fun a' s' => Runs a' s' (Tg T L FA nd a R ra t)) s
      (SepProp.Satisfies (CutMem T a R ra t s g [(r1, hdr1)] (SpQ T a C rt3 Q Lt)
        (Keep E0 C ctx holes cw x rd ms s5 rt3 rt4 Q outs ∗ Nest.NsCells C ns' ∗ (Lt ↦₆₄* as) ∗
          nfsCellsRO as ns'.ctorNfs.toList ∗ memRegion pp 56)
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 ns'.ctorNfs.size)
        (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 (NestN.Nctx.flatCode outs))))

/-! ## Region 1: the prologue and `ib_check_inds` -/

variable {L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V}

theorem r_entry {k : Nat} (hk : XInfixAt code k) (FA : FlagsView) (hFA : FACopy FA) (nd ni : Nat)
    (hni : 48 + ni ≤ nd) (hci : (ciIC T FA ni).Meets 0 (Kraken.Labels.label! "ib_check_inds"))
    (a : IArgs T PassA) (R : SepProp) (ra : Int64) (t : MachineData) (h2 : Reg2 T L FA nd k a R ra t) :
    (cuts2 T FA nd a R ra t).Region ((PCE T L FA nd).Outcome 0 a R ra t) () := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨hpa, hPS⟩, hrep, hφ, hlim, hneed, hroom⟩, hrbP⟩ := id hargs
  obtain ⟨hka, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (64 + nd) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h56 : a.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) h56
  have hrl := s.regs.rsp.toBitVec.isLt
  have hco : ROCoh a.a.R := ROCoh.of_sat_ent hmem (by delta ERest; xent)
  delta ERest
  rw [frame7 h56]
  xrun hk
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 56#64 - 8#64) := by
    have := harea.below (n := 64) (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 56#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  xcallI hci with (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl,
      ⟨a.a.toShA, a.a.isRec⟩⟩ : IArgs T CiA) (frame := F1)
  case hmem =>
    delta IAt
    dsimp only
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    refine ⟨hpa.1, hpa.2.1, hpa.2.2.1, hpa.2.2.2.1, ?_, hpa.2.2.2.2.2.1⟩
    intro r1 hdr hdr1 s' b' hin hsh hl1 hc1 hc2 hc3 hc4 hc5 hc6
    refine hFA a.a.R ((r1, hdr1) :: a.a.R) a.a.b a.a.pa r1 a.a.p hdr hdr1 s' b'
      (fun c hc => List.mem_cons_of_mem _ hc) hco hPS.1.1.1 hin hsh.1
      ⟨(r1, hdr1), List.mem_cons_self .., 0, by simp, by simp, by simp⟩ hl1 hc1 hc2 hc3 hc4 hc5 hc6 hPS.2.1
  case hrep => exact hrep
  case htop => exact hφ
  case hlo => exact hlim
  case hneed => show a.lo.toNat + (48 + ni) + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra
  case hxacc => exact ⟨hRacc, hbacc⟩
  case harea => exact harea'
  case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (pc_end T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
    · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
    · iterate 6 apply any_absorb
      exact hm'
  case hret =>
    intro s1 ⟨fe1, p1⟩ σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    intro m hm
    delta IAt ciIC at hm
    dsimp only at hm
    simp only [sepConj_assoc, sepExists_sepConj_left, sepExists_sepConj_right] at hm
    obtain ⟨r1, hm⟩ := sat_exists hm
    obtain ⟨r2, hm⟩ := sat_exists hm
    obtain ⟨hdr0, hm⟩ := sat_exists hm
    obtain ⟨hdr1, hm⟩ := sat_exists hm
    simp only [sepConj_pure_left_comm] at hm
    obtain ⟨⟨hr1, hr12, hr2, hax, hin0, hl0, hl1, hcp1, hcp2, hcp3, hcp4, hcp5, hcp6⟩, hm⟩ := sat_pure_front hm
    obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
    have hrl1 : rt1.toNat ≤ a.rl.toNat := hroom1.le2
    have hrt1' : a.rt.toNat ≤ rt1.toNat := hrt1
    have hroa : ROAcc [(r1, hdr1)] := by
      refine ⟨?_, trivial⟩
      have hw := hra.2.2.2.sub (r1.toNat - a.rt.toNat) 72 (by lia)
      have e : a.rt + BitVec.ofNat 64 (r1.toNat - a.rt.toNat) = r1 := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := r1.isLt; lia
      rw [e] at hw
      rw [hl1]; exact RdOK.of_wr hw
    refine h2 _ ⟨σ1, x1, φ1, rt1⟩ fe1 p1 r1 hdr0 hdr1 ?_ hax ⟨hrep1, hgeo1, hka1, hext1, hφ1, hext1_pk, hrt1, hroom1⟩ hM1
      hres1.1 hr1 (show r1.toNat + 72 ≤ rt1.toNat by lia) hroa hin0 hl0 ⟨hl1, hcp1, hcp2, hcp3, hcp4, hcp5, hcp6⟩ hco
      hres1.2 m ?_
    · refine ⟨?_, ?_, ?_, rfl, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal⟩
      · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 56#64 + 56#64
        rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
      · exact h14'
      · exact h15'
      · rw [← h14']; exact h14
      · rw [← h15']; exact h15
    · delta CutMem Fr KS.cells
      simp only [ROCells, sepConj_emp, emp_sepConj]
      dsimp only [afterCall]
      rw [← hbx, ← hbp, ← h12, ← h13]
      have e56 : s.regs.rsp.toBitVec - 56#64 + 56#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e48 : s.regs.rsp.toBitVec - 56#64 + 48#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e40 : s.regs.rsp.toBitVec - 56#64 + 40#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e32 : s.regs.rsp.toBitVec - 56#64 + 32#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e24 : s.regs.rsp.toBitVec - 56#64 + 24#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e16 : s.regs.rsp.toBitVec - 56#64 + 16#64 = s.regs.rsp.toBitVec - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e8 : s.regs.rsp.toBitVec - 56#64 + 8#64 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e56, e48, e40, e32, e24, e16, e8]
      refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sp1_entry T a hl1 hr1 (by lia)))) ?_
      refine Satisfies.mono (sepConj_mono_right (PassRoom.dup_into (ROPlain.pointsToWords64RO _ _))) ?_
      refine any_frame (A := emp) ?_
      rw [emp_sepConj]
      xsep hm

/-! ## Region 2: `ib_check_ctors` -/

omit [XHost] in
theorem and2_bool (x : BitVec 32) : (!(x &&& 2#32 == 0#32)) = x.getLsbD 1 := by
  have h2 : ∀ i, (2#32).getLsbD i = decide (i = 1) := by
    intro i
    rw [BitVec.getLsbD_ofNat, show (2 : Nat) = 2 ^ 1 from rfl, Nat.testBit_two_pow]
    by_cases h : i = 1
    · subst h; rfl
    · simp [h, Ne.symm h]
  have key : (x &&& 2#32 = 0#32) ↔ x.getLsbD 1 = false := by
    constructor
    · intro h
      have := congrArg (fun y => y.getLsbD 1) h
      simp only [BitVec.getLsbD_and, h2, BitVec.getLsbD_zero] at this
      simpa using this
    · intro h
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp only [BitVec.getLsbD_and, h2, BitVec.getLsbD_zero]
      by_cases hi : i = 1
      · subst hi; simp only [decide_true, Bool.and_true]; exact h
      · simp [hi]
  cases hb : x.getLsbD 1
  · have := key.mpr hb; simp [this]
  · have : ¬ (x &&& 2#32 = 0#32) := fun h => by rw [key.mp h] at hb; exact Bool.false_ne_true hb
    simp [this]

omit [XHost] in
/-- `xorl %esi, %esi; testl $2, %eax; setnz %sil`: `esi` is bit 1 of `eax`. -/
theorem sil_bit (x : BitVec 32) (b : Bool) (h : x.getLsbD 1 = b) :
    (BitVec.setWidth 32 ((0#64).replaceLow (BitVec.ofNat 8 (!(x &&& 2#32 == 0#32)).toNat))).toNat = b.toNat := by
  rw [and2_bool, h]; cases b <;> rfl

omit [XHost] in
theorem shapeIn_of_rd {R : RO} {b : Blk} {pa : BitVec 64} {p : BlockShape} (h : ShapeRd R b pa p) :
    G2.ShapeIn R b pa p := by
  obtain ⟨hdr, mw, cw, hS, hG, -⟩ := h
  exact ⟨hdr, hS.hdrIn, hG⟩

theorem r2 {k : Nat} (hk : XInfixAt code k) (FA : FlagsView) (hFA : FACopy FA) (nd nc : Nat)
    (hnc : 64 + (96 + nc) ≤ nd) (hct : (ConLecheX86.F2.Prove.F11.G2.ctorsC T nc).Meets 0 (Kraken.Labels.label! "ib_check_ctors"))
    (a : IArgs T PassA) (R : SepProp) (ra : Int64) (t : MachineData) (h3 : Reg3 T L FA nd k a R ra t) :
    Reg2 T L FA nd k a R ra t := by
  intro s g fe1 p1 r1 hdr0 hdr1 hrc hax hok h1 hlive hr1 hr172 hroa hin0 hl0 hcp hco htb
  obtain ⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩ := id hrc
  obtain ⟨⟨-, -, ⟨hpa, hPS⟩, -, hφt, hlim, hneed, -⟩, hrbP⟩ := id hargs
  obtain ⟨-, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  obtain ⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ := hok
  obtain ⟨sr, ip, hp1⟩ := @PassModel.inds_shape RState T.I _ _ _ _ _ _ _ _ h1
  have hsub : ∀ c ∈ a.a.R, c ∈ R1 T a r1 hdr1 := fun c hc => List.mem_append_right _ hc
  have hin1 : InRO (R1 T a r1 hdr1) r1 hdr1 :=
    ⟨(r1, hdr1), List.mem_cons_self .., 0, by simp, by simp, by simp⟩
  have huniq : ∀ h, InRO a.a.R a.a.pa h → h.length = 9 → h = hdr0 :=
    fun h hh hl => hco _ _ _ hh hin0 (by rw [hl, hl0])
  have hcp' : HdrCopy hdr0 hdr1 sr ip := by rw [hp1] at hcp; exact hcp
  have hSR : ShapeRd (R1 T a r1 hdr1) a.a.b r1 p1 := by
    rw [hp1]; exact PassShape.shapeRd_copy hsub hPS.1.1.1 huniq hin1 hcp'
  have hFA1 : FA (R1 T a r1 hdr1) r1 p1 := by
    rw [hp1]
    exact hFA _ _ _ _ _ _ hdr0 hdr1 sr ip hsub hco hPS.1.1.1 hin0 hl0 hin1 hcp'.1 hcp'.2.1 hcp'.2.2.1
      hcp'.2.2.2.1 hcp'.2.2.2.2.1 hcp'.2.2.2.2.2.1 hcp'.2.2.2.2.2.2 hPS.2.1
  have hneed' : a.lo.toNat + (64 + nd) ≤ t.regs.rsp.toBitVec.toNat := by rw [← hs0]; exact hneed
  have hrl := s.regs.rsp.toBitVec.isLt
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    lia
  rw [hs0] at harea
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  have hrd1 : RdOK r1 (8 * hdr1.length) := hroa.1
  have hl1 : hdr1.length = 9 := hcp.1
  have hhl8 : 8 < hdr1.length := by rw [hl1]; decide
  subst hax
  delta CutMem Fr KS.cells
  simp only [ROCells, sepConj_emp, emp_sepConj]
  simp only [b0, List.drop_succ_cons, List.drop_zero]
  xrun hk
  refine G2.wpS_callIX T (F := ?F2) (by xtgt) hct (⟨a.S, a.B, fe1, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
      ⟨⟨a.a.mode, R1 T a s.regs.rax.toBitVec hdr1, a.a.b, s.regs.rax.toBitVec, p1⟩, p1.isProp⟩⟩ : IArgs T G2.CtorsA)
    ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    delta IAt R1 G2.ctorsSig
    dsimp only
    rw [ROCells_append]
    simp only [ROCells, sepConj_emp]
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    refine ⟨⟨rfl, shapeIn_of_rd hSR, hlive⟩, ?_, hpa.2.2.2.2.2.1⟩
    exact sil_bit _ _ (by rw [BitVec.ushiftRight_zero]; exact hcp.2.2.2.2.2.1)
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + (64 + (96 + nc)) + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra.mono hrt hroom.le2
  case hxacc => exact ⟨ROAcc_append hroa hRacc, hbacc⟩
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (pc_end T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · iterate 10 apply any_absorb
      exact hm'
  case hret =>
    intro s1 v σ2 x2 φ2 rt2 hM2 _ hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 hcf
    intro m hm
    delta IAt G2.ctorsSig at hm
    dsimp only at hm
    refine h3 _ ⟨σ2, x2, φ2, rt2⟩ fe1 p1 g.σ s.regs.rax.toBitVec hdr0 hdr1 ?rc ?bx ?ok ?io ?c2 ?lv htb hcf.1 m ?mem
    case rc => exact ⟨htsp, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩
    case bx => rfl
    case ok =>
      exact ⟨hrep2, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo2, hka2, ConLecheX86.Model.Store.Ext.trans hext hext2, Nat.le_trans hφ2 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hext_pk hext2_pk),
        Nat.le_trans hrt hrt2, hroom2⟩
    case io => exact ⟨h1, hr1, hroa, hin0, hl0, hcp, hco, hSR, hFA1⟩
    case c2 => exact hM2
    case lv => exact G2.Ctors.ShapeLive.ext hext2 hlive
    delta CutMem Fr KS.cells
    simp only [ROCells, sepConj_emp, emp_sepConj]
    dsimp only [afterCall]
    refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sp1_grow T a hrt hrt2))) ?_
    refine any_frame (A := anyHeap) ?_
    delta R1 at hm
    rw [ROCells_append] at hm
    simp only [ROCells, sepConj_emp] at hm
    xsep hm

/-! ## Region 3: `ib_block_nest_ctx` -/

/-- **`ib_block_nest_ctx`'s count bound** (`ctxSig.regs`, `nP + |names| < 2 ^ 32`) at the block `p1` that
`ib_check_inds` answered: `p1` is the entry SHAPE `p` with its sort set (`PassModel.inds_shape`), so it has `p`'s
members; their count is below `2 ^ 16` (`ShKRoom`, `PassPS`); `nP` is below `2 ^ 32 / 3` by `ib_check_tele`'s strip
of member 0, or below `2 ^ 32` (`ShNP`) when there is no member. -/
theorem npq_of {p p1 : BlockShape} {R : RO} {b : Blk} {a1 : BitVec 64} (hk : ShKRoom p)
    (hp1 : ∃ (s : Handle) (ip : Bool), p1 = { p with resSort := s, isProp := ip })
    (hSR : ShapeRd R b a1 p1) (htb : ∀ ms ∈ p1.members, 3 * (p1.nP + ms.nIdx) < 2 ^ 32) :
    p1.nP + p1.memberNames.length < 2 ^ 32 := by
  obtain ⟨s, ip, hp⟩ := hp1
  have hmem : p1.members = p.members := by rw [hp]
  have hnl : p1.memberNames.length = p1.members.length := by simp [BlockShape.memberNames]
  rw [hnl, hmem]
  unfold ShKRoom at hk
  by_cases hm : p.members = []
  · rw [hm, List.length_nil]
    obtain ⟨hdr, mw, cw, hin, -⟩ := hSR
    have hnp : (hi32 hdr 1).toNat = p1.nP := hin.np
    have := (hi32 hdr 1).isLt
    lia
  · obtain ⟨ms, rest, hcons⟩ := List.exists_cons_of_ne_nil hm
    have h3 := htb ms (by rw [hmem, hcons]; simp)
    lia

theorem r3 {k : Nat} (hk : XInfixAt code k) (FA : FlagsView) (nd nn : Nat) (hnn : 48 + nn ≤ nd)
    (hnx : (NestN.Nctx.ctxC T FA nn).Meets 0 (Kraken.Labels.label! "ib_block_nest_ctx"))
    (a : IArgs T PassA) (R : SepProp) (ra : Int64) (t : MachineData)
    (h4 : Reg4 T L FA nd k a R ra t) :
    Reg3 T L FA nd k a R ra t := by
  intro s g fe1 p1 σ1 r1 hdr0 hdr1 hrc hbx hok hio h2 hlive htb hcf
  obtain ⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩ := id hrc
  obtain ⟨⟨-, -, ⟨-, hPS⟩, -, hφt, hlim, hneed, -⟩, hrbP⟩ := id hargs
  obtain ⟨-, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  obtain ⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ := hok
  obtain ⟨h1, hr1, hroa, hin0, hl0, hcp, hco, hSR, hFA1⟩ := id hio
  have hnk : p1.nP + p1.memberNames.length < 2 ^ 32 :=
    npq_of hPS.2.2.2 (@PassModel.inds_shape RState T.I _ _ _ _ _ _ _ _ h1) hSR htb
  have hrl := s.regs.rsp.toBitVec.isLt
  rw [hs0] at harea hneed
  have hneed' : a.lo.toNat + (64 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    lia
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  subst hbx
  delta CutMem Fr KS.cells
  simp only [ROCells, sepConj_emp, emp_sepConj]
  simp only [b0, List.drop_succ_cons, List.drop_zero]
  xrun hk
  xcallI hnx with (⟨a.S, a.B, fe1, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
      ⟨R1 T a s.regs.rbx.toBitVec hdr1, a.a.b, s.regs.rbx.toBitVec, p1⟩⟩ : IArgs T NestN.Nctx.NcA) (frame := F3)
  case hmem =>
    delta IAt R1 NestN.Nctx.ctxSig
    dsimp only
    rw [ROCells_append]
    simp only [ROCells, sepConj_emp]
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs => exact ⟨rfl, shapeIn_of_rd hSR, hFA1, hlive, hnk⟩
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + (48 + nn) + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra.mono hrt hroom.le2
  case hxacc => exact ROAcc_append hroa hRacc
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (pc_end T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · iterate 11 apply any_absorb
      exact hm'
  case hret =>
    intro s1 ⟨ctx, holes⟩ σ3 x3 φ3 rt3 hM3 hres3 hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3
    intro m hm
    delta IAt NestN.Nctx.ctxSig at hm
    dsimp only at hm
    simp only [sepConj_assoc, sepConj_pure_left_comm] at hm
    obtain ⟨⟨hC1, hC2, hnsa, hwr⟩, hm⟩ := sat_pure_front hm
    rw [nctxFix_eq] at hm
    simp only [sepExists_sepConj, sepConj_sepExists] at hm
    obtain ⟨cw, hm⟩ := sat_exists hm
    simp only [sepConj_assoc, sepConj_pure_left_comm] at hm
    obtain ⟨hNP, hm⟩ := sat_pure_front hm
    dsimp only [afterCall] at hm hC1 hC2 hnsa hwr hNP
    refine h4 _ ⟨σ3, x3, φ3, rt3⟩ fe1 p1 σ1 g.σ s.regs.rbx.toBitVec hdr0 hdr1 s1.regs.rax.toBitVec ctx holes cw g.rt
      ?rc ?bx ?ax ?ok ?io ?c2 ?nc hNP ?rt ?lv hcf m ?mem
    case rc => exact ⟨htsp, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩
    case bx => rfl
    case ax => rfl
    case ok =>
      exact ⟨hrep3, IGeom.trans T hgeo hgeo3, hka3, ConLecheX86.Model.Store.Ext.trans hext hext3, Nat.le_trans hφ3 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext3 hext_pk hext3_pk),
        Nat.le_trans hrt hrt3, hroom3⟩
    case io => exact hio
    case c2 => exact h2
    case nc =>
      exact ⟨hM3, hC1, hC2, hnsa, hwr, hres3.1, hres3.2.1, hres3.2.2.1, hres3.2.2.2, hrep3.1.wf, hext3.ctx.trans (hext.ctx.trans hrbP.2.2)⟩
    case rt => exact hrt
    case lv => exact G2.Ctors.ShapeLive.ext hext3 hlive
    case mem =>
      delta CutMem Fr KS.cells
      simp only [ROCells, sepConj_emp, emp_sepConj]
      dsimp only [afterCall]
      refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (spN_of_ctx T a hrt hC1 hC2))) ?_
      refine any_frame (A := anyHeap) ?_
      delta R1 at hm
      rw [ROCells_append] at hm
      simp only [ROCells, sepConj_emp] at hm
      xsep hm

/-! ## The contract from the regions -/

/-! ## The contract from the regions -/

/-- **`ib_check_block_pass` meets `PCE T L FA nd`** at every placement `k` of the file's code, whenever the code at
`ib_check_inds` meets `ciIC T FA ni` and region 2's state holds at every call (`r2`, `r3` here and `r4` ... `r10` in
their files give it). -/
theorem meets_of_reg2 {k : Nat} (hk : XInfixAt code k) (FA : FlagsView) (hFA : FACopy FA) (nd ni : Nat)
    (hni : 48 + ni ≤ nd) (hci : (ciIC T FA ni).Meets 0 (Kraken.Labels.label! "ib_check_inds"))
    (h2 : ∀ (a : IArgs T PassA) (R : SepProp) (ra : Int64) (t : MachineData), Reg2 T L FA nd k a R ra t) :
    (PCE T L FA nd).Meets 0 (Kraken.Labels.label! "ib_check_block_pass") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  refine (cuts2 T FA nd x R ra t).runs_label
    (fun | () => r_entry T hk FA hFA nd ni hni hci x R ra t (h2 x R ra t))
    () rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ ?_
  show t.dmem ⊨ ERest T x R ra t
  have hm : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 0#64) 0 ∗
      ((KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ false ∗ IbRoom x.S x.rb x.rt x.rl ∗
        ((ROCells x.a.R ∗ x.a.b.cells) ∗ SepProp.emp) ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          R) := hmem
  simp only [memRegion_zero, emp_sepConj, sepConj_emp] at hm
  delta ERest
  xnormt
  xsep hm

end ConLecheX86.F2.Prove.F11.Drv.Pass
