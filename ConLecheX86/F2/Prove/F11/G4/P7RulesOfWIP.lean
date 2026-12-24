import ConLecheX86.F2.Prove.F11.G4.P7RoLemmas
import ConLecheX86.F2.Prove.F11.G4.P7RuleCheck
import ConLecheX86.F2.Prove.F11.G4.P2Lemmas
import ConLecheX86.Prove.F11.G4T.MajorNfs
import ConLecheX86.F2.Prove.F11.G2.IdxSorts
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P7Code
import ConLecheX86.F2.Prove.F11.G4.P7RcModel
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamClosed
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4
open_if_ns ConLecheX86.Prove.F11.G4.P7
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.F2.Prove.F11.G4.P7.Code (code)
open ConLecheX86.Prove.F11.G4T.MajorNfs (wpS_sat_ex wpS_sat_pure roomOK_alloc callEntry_r14' end_any'
  callEntry_rdi callEntry_rdi')
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdCellsRO RdFits)

namespace ConLecheX86.F2.Prove.F11.G4.P7.RulesOf
open_if_ns ConLecheX86.Prove.F11.G4.P7.RulesOf
open_if_ns ConLecheX86.Prove

/-! ## Pieces -/

theorem wpS_sat_lend [XHost] {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {X : α → SepProp} (he : ∀ m : Mem 64, m ⊨ P → ∃ x, m ⊨ X x)
    (h : ∀ x, wpS p Q E s (SepProp.Satisfies (X x))) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨x, hx⟩ := he m hm
  exact h x m hx

theorem mr_cons8 (a : BitVec 64) (n : Nat) (h : 8 + n ≤ 2 ^ 64) :
    memRegion a (8 + n) = memRegion a 8 ∗ memRegion (a + 8#64) n := memRegion_split a 8 n h

/-- **The stack area at the frame of four pushed words and seven local words** (`[r - 88, r)`). -/
theorem frame11 {lo r : BitVec 64} (h : lo.toNat + 88 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 88#64) 8 ∗ (memRegion (r - 80#64) 8 ∗
      (memRegion (r - 72#64) 8 ∗ (memRegion (r - 64#64) 8 ∗ (memRegion (r - 56#64) 8 ∗
        (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
          (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
            memRegion lo ((r - 88#64).toNat - lo.toNat))))))))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 88) h]
  have s88 : memRegion (r - BitVec.ofNat 64 88) 88 = memRegion (r - 88#64) 8 ∗ (memRegion (r - 80#64) 8 ∗
      (memRegion (r - 72#64) 8 ∗ (memRegion (r - 64#64) 8 ∗ (memRegion (r - 56#64) 8 ∗
        (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
          (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8))))))))) := by
    rw [mr_cons8 _ 80 (by decide), show r - BitVec.ofNat 64 88 + 8#64 = r - 80#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      mr_cons8 _ 72 (by decide), show r - 80#64 + 8#64 = r - 72#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      mr_cons8 _ 64 (by decide), show r - 72#64 + 8#64 = r - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      mr_cons8 _ 56 (by decide), show r - 64#64 + 8#64 = r - 56#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      mr_cons8 _ 48 (by decide), show r - 56#64 + 8#64 = r - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      mr_cons8 _ 40 (by decide), show r - 48#64 + 8#64 = r - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      mr_cons8 _ 32 (by decide), show r - 40#64 + 8#64 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      mr_cons8 _ 24 (by decide), show r - 32#64 + 8#64 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      mr_cons8 _ 16 (by decide), show r - 24#64 + 8#64 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      mr_cons8 _ 8 (by decide), show r - 16#64 + 8#64 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  have e11 : r.toNat - 88 - lo.toNat = (r - 88#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [s88, e11]
  simp only [sepConj_assoc]

/-- The prologue's cells, from the new `rsp` `r - 88`. -/
theorem pro_addr (r : BitVec 64) :
    r - 88#64 + 88#64 = r ∧ r - 88#64 + 80#64 = r - 8#64 ∧ r - 88#64 + 72#64 = r - 16#64 ∧
      r - 88#64 + 64#64 = r - 24#64 ∧ r - 88#64 + 56#64 = r - 32#64 ∧ r - 88#64 + 48#64 = r - 40#64 ∧
      r - 88#64 + 40#64 = r - 48#64 ∧ r - 88#64 + 32#64 = r - 56#64 ∧ r - 88#64 + 24#64 = r - 64#64 ∧
      r - 88#64 + 16#64 = r - 72#64 ∧ r - 88#64 + 8#64 = r - 80#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The CVG entry `j`'s two words, a part of the CVG array. -/
theorem cvg_pair [XHost] {cA : BitVec 64} {cvw : List (BitVec 64)} {j : Nat} (hj : 2 * j + 2 ≤ cvw.length) :
    (cA ↦₆₄ᵣ* cvw) ⊢ ((cA + BitVec.ofNat 64 (16 * j)) ↦₆₄ᵣ* [cvw.getD (2 * j) 0#64, cvw.getD (2 * j + 1) 0#64]) ∗
      (cA ↦₆₄ᵣ* cvw) := by
  refine dup_part (J := (cA ↦₆₄ᵣ* cvw.take (2 * j)) ∗
    ((cA + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 (8 * 2)) ↦₆₄ᵣ* cvw.drop (2 * j + 2)))
    (ROPlain.pointsToWords64RO _ _) ?_
  have hs : cvw = cvw.take (2 * j) ++ ([cvw.getD (2 * j) 0#64, cvw.getD (2 * j + 1) 0#64] ++ cvw.drop (2 * j + 2)) := by
    have h1 : cvw.drop (2 * j) = cvw.getD (2 * j) 0#64 :: cvw.drop (2 * j + 1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia), Option.getD_some,
        List.drop_eq_getElem_cons (by lia)]
    have h2 : cvw.drop (2 * j + 1) = cvw.getD (2 * j + 1) 0#64 :: cvw.drop (2 * j + 2) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia), Option.getD_some,
        List.drop_eq_getElem_cons (by lia)]
    conv => lhs; rw [← List.take_append_drop (2 * j) cvw]
    rw [h1, h2]; rfl
  conv => lhs; rw [hs]
  rw [words64RO_append, words64RO_append, List.length_take, Nat.min_eq_left (by lia)]
  have e : cA + BitVec.ofNat 64 (8 * (2 * j)) = cA + BitVec.ofNat 64 (16 * j) := by congr 2; lia
  rw [e, show ([cvw.getD (2 * j) 0#64, cvw.getD (2 * j + 1) 0#64] : List (BitVec 64)).length = 2 from rfl]
  exact Entails.of_eq (by ac_rfl)

theorem bv_of_toNat64 {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A word list read-only at `A`, opened at its word `c`. -/
theorem words64RO_at (A : BitVec 64) (as : List (BitVec 64)) (c : Nat) (hc : c < as.length) :
    (A ↦₆₄ᵣ* as) = ((A + BitVec.ofNat 64 (8 * c)) ↦₆₄ᵣ as.getD c 0#64) ∗
      ((A ↦₆₄ᵣ* as.take c) ∗ ((A + BitVec.ofNat 64 (8 * c) + 8#64) ↦₆₄ᵣ* as.drop (c + 1))) := by
  conv => lhs; rw [← List.take_append_drop c as]
  rw [words64RO_append, List.length_take, Nat.min_eq_left (by lia), List.drop_eq_getElem_cons hc,
    pointsToWords64RO_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
  exact (by ac_rfl)

variable [XHost] (T : TierI)

/-! ## The cuts -/

/-- The class's generated constructors. -/
abbrev xsOf (a : IArgs T RoA) : List ClassCtor := a.a.g.ctors.getD a.a.c []
/-- Their count. -/
abbrev nOf (a : IArgs T RoA) : Nat := (xsOf T a).length
/-- The room's top after the answer's `round8 (4 n)` bytes. -/
abbrev top1 (a : IArgs T RoA) : BitVec 64 := a.rt + BitVec.ofNat 64 (round8 (4 * nOf T a))
/-- The CVG entry of recursor `j`. -/
abbrev cvAOf (a : IArgs T RoA) : BitVec 64 := a.a.cA + BitVec.ofNat 64 (16 * a.a.j)
/-- Its `CVG_LPS` word. -/
abbrev lAOf (a : IArgs T RoA) : BitVec 64 := a.a.cvw.getD (2 * a.a.j + 1) 0#64
/-- The pushed names. -/
abbrev pushedOf (a : IArgs T RoA) : List Handle := a.a.cvGs.map (·.name)
/-- Handles as u32 cells. -/
abbrev u32s (l : List Handle) : List (BitVec 32) := l.map (BitVec.ofNat 32)

structure GL where
  j : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  acc : List Handle
  as : List (BitVec 64)

inductive Cut (T : TierI) | entry | loop (g : GL T)

/-- The frame at `rsp = r`: the return address, the four saved registers, the seven slots. -/
def frameMem (a : IArgs T RoA) (ra : Int64) (t : MachineData) (r : BitVec 64) : SepProp :=
  ((r + 88#64) ↦₆₄ ra.toBitVec) ∗ ((r + 80#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 72#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((r + 64#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 56#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (r + 48#64) 8 ∗
    ((r + 40#64) ↦₆₄ a.rt) ∗ ((r + 32#64) ↦₆₄ BitVec.ofNat 64 a.a.cvGs.length) ∗ ((r + 24#64) ↦₆₄ a.a.nA) ∗
    ((r + 16#64) ↦₆₄ BitVec.ofNat 64 a.a.c) ∗ ((r + 8#64) ↦₆₄ a.a.cA) ∗ (r ↦₆₄ a.a.G)

/-- The read-only copies the function holds: the G's words, its RD's slot count, G_CTORS's words, the class's CCTL,
recursor `j`'s level list and CVG entry. -/
def pinMem (a : IArgs T RoA) (as : List (BitVec 64)) : SepProp :=
  (a.a.G ↦₆₄ᵣ* a.a.q.gw) ∗ (gRD a.a.q.gw ↦₃₂ᵣ BitVec.ofNat 32 a.a.q.rd.slots.length) ∗
    (gCtors a.a.q.gw ↦₆₄ᵣ* as) ∗ CctlRO (as.getD a.a.c 0#64) (xsOf T a) ∗ LpsRO (lAOf T a) a.a.cvR.lps ∗
    (cvAOf T a ↦₆₄ᵣ* [a.a.cvw.getD (2 * a.a.j) 0#64, lAOf T a])

/-- The function's read-only cells (its `xcells`). -/
abbrev xcOf (a : IArgs T RoA) : SepProp :=
  GRO a.a.G a.a.g a.a.q ∗ (a.a.cA ↦₆₄ᵣ* a.a.cvw) ∗ ROCells a.a.R ∗ HsRO a.a.nA (pushedOf T a) ∗
    HsRO a.a.q.RC a.a.q.rd.recCls

def LoopRegs (mode : ConLeche.CheckMode) (nd : Nat) (a : IArgs T RoA) (t s : MachineData) (g : GL T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 88#64 ∧
    s.regs.rbx.toBitVec = g.as.getD a.a.c 0#64 + 8#64 + BitVec.ofNat 64 (24 * g.j) ∧
    s.regs.rbp.toBitVec.toNat = nOf T a - g.j ∧ s.regs.r12.toBitVec = a.rt + BitVec.ofNat 64 (4 * g.j) ∧
    s.regs.r13.toBitVec = cvAOf T a ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧
    Kept t s ∧ t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (rulesOfC T mode nd).args a s0 ∧ (rulesOfC T mode nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ GFacts a.a.G a.a.g a.a.q ∧ g.as.length = a.a.g.ctors.length ∧
    (top1 T a).toNat = a.rt.toNat + round8 (4 * nOf T a) ∧ WrOK a.rt (round8 (4 * nOf T a)) ∧
    g.j ≤ nOf T a ∧ g.acc.length = g.j ∧ (∀ h ∈ g.acc, h < 2 ^ 32) ∧ (∀ h ∈ g.acc, LiveE g.σ.store h) ∧
    RDone T.I mode a.fe (pushedOf T a) a.a.g a.a.q.rd.recCls a.a.cvGs a.a.cvR a.a.c (xsOf T a) a.σ g.j g.σ g.acc ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    (top1 T a).toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl

def loopMem (a : IArgs T RoA) (R : SepProp) (ra : Int64) (t : MachineData) (r : BitVec 64) (g : GL T) : SepProp :=
  frameMem T a ra t r ∗ KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
    xcOf T a ∗ pinMem T a g.as ∗ X86WP.Heap.pointsToWords32 a.rt (u32s g.acc) ∗
    memRegion (a.rt + BitVec.ofNat 64 (4 * g.j)) (round8 (4 * nOf T a) - 4 * g.j) ∗
    memRegion (top1 T a) (g.rt.toNat - (top1 T a).toNat) ∗ memRegion a.lo (r.toNat - a.lo.toNat) ∗ R

def cuts (mode : ConLeche.CheckMode) (nd : Nat) (a : IArgs T RoA) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut T) where
  lab
    | .entry => "ib_class_rules_of"
    | .loop _ => "ib_class_rules_of__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (rulesOfC T mode nd).args a s ∧ (rulesOfC T mode nd).acc a s
    | .loop g => fun s => LoopRegs T mode nd a t s g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((rulesOfC T mode nd).pre a t.noMem ∗ R))
    | .loop g => fun s => SepProp.Satisfies (loopMem T a R ra t s.regs.rsp.toBitVec g)
  meas
    | .entry => fun _ => 2 ^ 65
    | .loop g => fun _ => nOf T a - g.j

/-! ## The entry's copies -/

/-- **The entry's copies** (a state): the G's words and RD slot count, G_CTORS's words and the class's CCTL, recursor
`j`'s level list (out of the chunks) and CVG entry, all beside the function's cells, whole. -/
theorem sat_entry_lend (a : IArgs T RoA) {m : Mem 64} {F : SepProp} (hcl : a.a.c < a.a.g.cls.length)
    (hin : LpsIn a.a.R (lAOf T a) a.a.cvR.lps) (hRa : ROAcc a.a.R) (hj2 : 2 * a.a.j + 2 ≤ a.a.cvw.length)
    (h : m ⊨ GRO a.a.G a.a.g a.a.q ∗ ((a.a.cA ↦₆₄ᵣ* a.a.cvw) ∗ (ROCells a.a.R ∗ F))) :
    ∃ as : List (BitVec 64), m ⊨ ⌜GFacts a.a.G a.a.g a.a.q ∧ as.length = a.a.g.ctors.length ∧
      RdOK (gCtors a.a.q.gw) (8 * as.length)⌝ ∗
      (pinMem T a as ∗ (GRO a.a.G a.a.g a.a.q ∗ ((a.a.cA ↦₆₄ᵣ* a.a.cvw) ∗ (ROCells a.a.R ∗ F)))) := by
  obtain ⟨hG, h1⟩ := sat_gro_pin h
  have hc : a.a.c < a.a.g.ctors.length := by rw [hG.1.nctors]; exact hcl
  have h2 : m ⊨ GRO a.a.G a.a.g a.a.q ∗ ((a.a.G ↦₆₄ᵣ* a.a.q.gw) ∗
      ((gRD a.a.q.gw ↦₃₂ᵣ BitVec.ofNat 32 a.a.q.rd.slots.length) ∗
        ((a.a.cA ↦₆₄ᵣ* a.a.cvw) ∗ (ROCells a.a.R ∗ F)))) := Satisfies.mono (Entails.of_eq (by ac_rfl)) h1
  obtain ⟨as, hl, hrd, h3⟩ := P6.sat_gro_lend hc h2
  have h4 : m ⊨ ROCells a.a.R ∗ ((a.a.cA ↦₆₄ᵣ* a.a.cvw) ∗ (GRO a.a.G a.a.g a.a.q ∗ ((gCtors a.a.q.gw ↦₆₄ᵣ* as) ∗
      (CctlRO (as.getD a.a.c 0#64) (a.a.g.ctors.getD a.a.c []) ∗ ((a.a.G ↦₆₄ᵣ* a.a.q.gw) ∗
        ((gRD a.a.q.gw ↦₃₂ᵣ BitVec.ofNat 32 a.a.q.rd.slots.length) ∗ F)))))) :=
    Satisfies.mono (Entails.of_eq (by ac_rfl)) h3
  have h5 := sat_lps_lend hin hRa h4
  have h6 : m ⊨ (a.a.cA ↦₆₄ᵣ* a.a.cvw) ∗ (LpsRO (lAOf T a) a.a.cvR.lps ∗ (ROCells a.a.R ∗
      (GRO a.a.G a.a.g a.a.q ∗ ((gCtors a.a.q.gw ↦₆₄ᵣ* as) ∗
      (CctlRO (as.getD a.a.c 0#64) (a.a.g.ctors.getD a.a.c []) ∗ ((a.a.G ↦₆₄ᵣ* a.a.q.gw) ∗
        ((gRD a.a.q.gw ↦₃₂ᵣ BitVec.ofNat 32 a.a.q.rd.slots.length) ∗ F))))))) :=
    Satisfies.mono (Entails.of_eq (by ac_rfl)) h5
  have h7 := Satisfies.mono (sepConj_mono_left (cvg_pair hj2)) h6
  refine ⟨as, ?_⟩
  rw [pure_sepConj_of_true ⟨hG, hl, hrd⟩]
  simp only [pinMem, cvAOf, lAOf, xsOf] at h7 ⊢
  exact Satisfies.mono (Entails.of_eq (by ac_rfl)) h7

/-- `pinMem` opened for the entry's reads: the G's eight words at `rdi`, G_CTORS's word `c` at `rcx * 8`. -/
theorem pin_open (a : IArgs T RoA) (as : List (BitVec 64)) {rdi rcx : BitVec 64} (hdi : rdi = a.a.G)
    (hcx : BitVec.ofNat 64 (8 * a.a.c) = rcx * 8#64) (hc : a.a.c < as.length) (hgl : a.a.q.gw.length = 8) :
    pinMem T a as = (((rdi ↦₆₄ᵣ a.a.q.gw.getD 0 0#64) ∗ ((rdi + 8#64) ↦₆₄ᵣ a.a.q.gw.getD 1 0#64) ∗
      ((rdi + 16#64) ↦₆₄ᵣ a.a.q.gw.getD 2 0#64) ∗ ((rdi + 24#64) ↦₆₄ᵣ a.a.q.gw.getD 3 0#64) ∗
      ((rdi + 32#64) ↦₆₄ᵣ a.a.q.gw.getD 4 0#64) ∗ ((rdi + 40#64) ↦₆₄ᵣ a.a.q.gw.getD 5 0#64) ∗
      ((rdi + 48#64) ↦₆₄ᵣ a.a.q.gw.getD 6 0#64) ∗ ((rdi + 56#64) ↦₆₄ᵣ a.a.q.gw.getD 7 0#64)) ∗
      (gRD a.a.q.gw ↦₃₂ᵣ BitVec.ofNat 32 a.a.q.rd.slots.length) ∗
      (((a.a.q.gw.getD 5 0#64 + rcx * 8#64) ↦₆₄ᵣ as.getD a.a.c 0#64) ∗
        ((a.a.q.gw.getD 5 0#64 ↦₆₄ᵣ* as.take a.a.c) ∗
          ((a.a.q.gw.getD 5 0#64 + rcx * 8#64 + 8#64) ↦₆₄ᵣ* as.drop (a.a.c + 1)))) ∗
      CctlRO (as.getD a.a.c 0#64) (xsOf T a) ∗ LpsRO (lAOf T a) a.a.cvR.lps ∗
      (cvAOf T a ↦₆₄ᵣ* [a.a.cvw.getD (2 * a.a.j) 0#64, lAOf T a])) := by
  subst hdi
  unfold pinMem
  rw [words8 _ _ hgl, words64RO_at _ as a.a.c hc, hcx]

theorem wpS_pure_front {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {φ : Prop} {P : SepProp} (h : φ → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies (⌜φ⌝ ∗ P)) := by
  intro m hm
  rw [pure_sepConj] at hm
  obtain ⟨hh, ⟨hφ, hp⟩, hk⟩ := hm
  exact h hφ m ⟨hh, hp, hk⟩

theorem wr_prefix {a : BitVec 64} {N n : Nat} (h : WrOK a N) (hn : n ≤ N) : WrOK a n := fun j hj => h j (by lia)

/-! ## The regions -/

theorem r_entry {k : Nat} (hk : XInfixAt code k) (mode : ConLeche.CheckMode) (nd : Nat)
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T RoA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T mode nd a R ra t).Region ((rulesOfC T mode nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hr8, hr9, hcv, hcvg, hcl, hcr, hn32, hxs32, hglive, hctl, hnames, hlps⟩,
    hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, ⟨hcA, hRa⟩, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (nd + 320) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h88 : a.lo.toNat + 88 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 88) h88
  have hjl : a.a.j < a.a.cvGs.length := (List.getElem?_eq_some_iff.1 hcv).1
  have hcvR : a.a.cvGs[a.a.j] = a.a.cvR := (List.getElem?_eq_some_iff.1 hcv).2
  obtain ⟨hcwl, hcvj⟩ := hcvg
  have hin : LpsIn a.a.R (lAOf T a) a.a.cvR.lps := by
    have := (hcvj a.a.j hjl).2.2; rwa [hcvR] at this
  have hj2 : 2 * a.a.j + 2 ≤ a.a.cvw.length := by lia
  rw [show (rulesOfC T mode nd).pre a t.noMem = (KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
      IbRoom a.S a.rb a.rt a.rl ∗ (GRO a.a.G a.a.g a.a.q ∗ (a.a.cA ↦₆₄ᵣ* a.a.cvw) ∗ ROCells a.a.R ∗
        HsRO a.a.nA (pushedOf T a) ∗ HsRO a.a.q.RC a.a.q.rd.recCls) ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) from rfl]
  rw [← hsp, frame11 h88]
  refine wpS_sat_lend (fun m hm => sat_entry_lend T a hcl hin hRa hj2 (by xsep hm)) (fun as => ?_)
  refine wpS_pure_front (fun hpin => ?_)
  obtain ⟨hG, hasl, hasr⟩ := hpin
  have hgl : a.a.q.gw.length = 8 := hG.1.len
  have hcls32 : a.a.g.cls.length < 2 ^ 32 := by rw [← hG.1.ncls]; exact (hi32 a.a.q.gw 0).isLt
  have hcas : a.a.c < as.length := by rw [hasl, hG.1.nctors]; exact hcl
  have hcx8 : BitVec.ofNat 64 (8 * a.a.c) = s.regs.rcx.toBitVec * 8#64 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, hcx, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
  rw [pin_open T a as hdi hcx8 hcas hgl, CctlRO]
  refine wpS_sat_pure (by
    conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
    exact entails_refl _) (fun hct => ?_)
  obtain ⟨hct8, hct64⟩ := hct
  have hrG : RdOK s.regs.rdi.toBitVec 64 := by rw [hdi]; exact hG.2.1
  have hrC : RdOK (a.a.q.gw.getD 5 0#64 + s.regs.rcx.toBitVec * 8#64) 8 :=
    RdOK.word hasr (by rw [hcx]; exact hcas)
  generalize hnv : BitVec.ofNat 64 (xsOf T a).length = nv
  xrun hk
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hn32' : nOf T a < 2 ^ 32 := hxs32
  have hnv' : nv.toNat = nOf T a := by
    rw [← hnv, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hn32' (by decide))
  have hn4 : (nv * 4#64).toNat = 4 * nOf T a := by
    rw [BitVec.toNat_mul, hnv', BitVec.toNat_ofNat]; lia
  have hr88 : (s.regs.rsp.toBitVec - 88#64).toNat = s.regs.rsp.toBitVec.toNat - 88 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hlo' : s.regs.rsp.toBitVec - 88#64 - BitVec.ofNat 64 ((s.regs.rsp.toBitVec - 88#64).toNat - a.lo.toNat) =
      a.lo := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hr88]; lia
  xcallRe hal0 with (⟨a.rb, a.rt, a.rl⟩ : AllocArgs)
  case room => exact (s.regs.rsp.toBitVec - 88#64).toNat - a.lo.toNat
  case hroom => rw [hr88]; lia
  case hD => lia
  case hmem =>
    simp only [Reg64s.get64, ibAllocC, callEntry_r14']
    rw [hlo', h14]
    xent
  case hal => show (s.regs.rsp.toBitVec - 88#64).toNat % 16 = 0; rw [hr88]; lia
  case hdf => exact hdf
  case hargs => exact hroom
  case hacc => show IbRoomAcc _ _ _; rw [callEntry_r14']; rw [h14]; exact hra
  case hstk =>
    have := (harea.below (n := 96) (by lia)).guard (slack := 0) (by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
    simp only [Reg64s.get64]
    rwa [show s.regs.rsp.toBitVec - 88#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 96 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
    · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
    · exact end_any' hm' (by xent)
  case hret =>
    intro s' hres
    obtain ⟨hrax, -⟩ := hres
    have hrax' : s'.regs.rax.toBitVec = a.rt := hrax
    refine wpS_sat_pure (by
      conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hal1 => ?_)
    simp only [Reg64s.get64, callEntry_r14', callEntry_rdi', hn4] at hal1 ⊢
    rw [hlo', h14]
    xrun hk
    obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
    have hle : round8 (4 * nOf T a) ≤ a.rl.toNat - a.rt.toNat := by
      have h1 := hal1.1; have := hroom.al_top; have := hroom.al_lim; have := hroom.le2
      unfold round8; lia
    obtain ⟨hroom8, ht8⟩ := roomOK_alloc hroom hle (by unfold round8; lia)
    have hr9bv : s.regs.r9.toBitVec = BitVec.ofNat 64 a.a.cvGs.length := bv_of_toNat64 hr9
    have hcxbv : s.regs.rcx.toBitVec = BitVec.ofNat 64 a.a.c := bv_of_toNat64 hcx
    obtain ⟨e0, e8, e16, e24, e32, e40, e48, e56, e64, e72, e80⟩ := pro_addr s.regs.rsp.toBitVec
    xcut (.loop ⟨0, a.σ, a.x, a.φ, top1 T a, [], as⟩)
    · unfold LoopRegs
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, h14', h15', ?_, hkept, by rw [← h14']; exact h14, by rw [← h15']; exact h15,
        ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal, hG, hasl, ht8, wr_prefix hra.2.2.2 hle, Nat.zero_le _, rfl,
        by simp, by simp, ConLecheX86.F2.Prove.F11.G4.P7.RulesOf.RDone.zero, hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩, Nat.le_refl _,
        fun _ _ _ => rfl, Nat.le_refl _, hroom8⟩
      · rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
      · simp
      · rw [Nat.sub_zero]; exact hnv'
      · rw [hrax']; simp
      · show _ = a.a.cA + BitVec.ofNat 64 (16 * a.a.j)
        have e : s.regs.rdx.toBitVec * 16#64 = BitVec.ofNat 64 (16 * a.a.j) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, hdx, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
        rw [hsi]; exact congrArg (a.a.cA + ·) e
      · first | rfl | exact hdf
    · rw [hrax', hr8, hsi, hdi, hbx, hbp, h12, h13] at hm
      simp only [loopMem, frameMem, xcOf, u32s, List.map_nil, X86WP.Heap.pointsToWords32_nil, Nat.mul_zero,
        Nat.sub_zero, BitVec.add_zero, Nat.sub_self, memRegion_zero]
      rw [e0, e8, e16, e24, e32, e40, e48, e56, e64, e72, e80, ← hr9bv, ← hcxbv,
        pin_open T a as rfl hcx8 hcas hgl, CctlRO, pure_sepConj_of_true ⟨hct8, hct64⟩, hnv]
      xsep hm
    · show nOf T a - 0 < 2 ^ 65
      lia

end ConLecheX86.F2.Prove.F11.G4.P7.RulesOf
