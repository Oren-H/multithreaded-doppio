import ConLecheX86.F2.Prove.F9.UnOut
import ConLecheX86.F2.Prove.F9.UcTopCuts
import ConLecheX86.F2.Prove.Walk.BwClear
import X86WP.Mech.Conseq
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.F2.Prove.F9.Uc (TopArgs TopAcc ucTopC ucExit)
open ConLecheX86.F2.Prove.F9.Uc.CrForm
open ConLecheX86.F2.Prove.F9.Uc.Top (restE sorryHOf areaTop5)
open ConLecheX86.F2.Prove.F9.Cr (MOK)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc)
open ConLecheX86.Prove.F9.Uc (ucAns)

namespace ConLecheX86.F2.Prove.F9.Un

variable [XHost]

def ucTopN : Contract GArgs where
  pre x t := TopCells x.toCArgs x.gen x.aws x.f t.regs.rsp.toBitVec ∗ NumCells x.S x.nst
  args x t := TopArgs x.toCArgs t ∧ NumOK x.nst ∧ x.lo.toNat + 112 ≤ t.regs.rsp.toBitVec.toNat
  post _ _ _ := ⌜False⌝
  res _ _ _ := False
  ends x := ucTopC.ends x.toCArgs
  acc x t := TopAcc x.toCArgs t ∧ NumAcc x.S

namespace Top

/-- The entry's facts, kept at every cut. -/
def Ent (x : GArgs) (t : MachineData) : Prop := ucTopN.args x t ∧ ucTopN.acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ RdOK t.regs.rsp.toBitVec 8

def Fr (x : GArgs) (t s : MachineData) : Prop :=
  s.regs.rbx.toBitVec = t.regs.rsp.toBitVec ∧ s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.regs.rbp.toBitVec.toNat = x.h ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

def UFrame (h : Handle) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗
    memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗ ((t.regs.rsp.toBitVec - 40#64) ↦₃₂ BitVec.ofNat 32 h) ∗ memRegion (t.regs.rsp.toBitVec - 40#64 + BitVec.ofNat 64 4) 4 ∗ R

def UMem (x : Cr.CArgs) (R : SepProp) (ra : Int64) (t : MachineData) (gen : BitVec 32) (aws : List (BitVec 64)) (f : Nat) : SepProp :=
  TopCells x gen aws f (t.regs.rsp.toBitVec - 40#64) ∗ UFrame x.h R ra t

def Rest (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData) (f : Nat) : SepProp := UMem x.toCArgs R ra t x.gen x.aws f

inductive Cut
  | entry
  | str (c : NumSt) (f : Nat)
  | go1 (c : NumSt) (f : Nat)
  | men (c : NumSt) (f : Nat)
  | go2 (c : NumSt) (f : Nat)
  | full (c : NumSt) (f : Nat)

def cuts (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "unres_walk" | .str .. => "unres_walk__str" | .go1 .. => "unres_walk__go1" | .men .. => "unres_walk__sorry" | .go2 .. => "unres_walk__go2" | .full .. => "unres_walk__full"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧ Ent x t
    | .str c f => fun s => Fr x t s ∧ Ent x t ∧ strLitH x.st x.V x.V.wk = false ∧ NumOK c ∧ f ≤ x.f
    | .go1 c f => fun s => Fr x t s ∧ Ent x t ∧ strLitH x.st x.V x.V.wk = false ∧ MOK (ucAns x.st 0) c ∧ f ≤ x.f
    | .men c f => fun s => Fr x t s ∧ Ent x t ∧ ucExit x.toCArgs = restE x.toCArgs ∧ NumOK c ∧ f ≤ x.f
    | .go2 c f => fun s => Fr x t s ∧ Ent x t ∧ ucExit x.toCArgs = restE x.toCArgs ∧ MOK (ucAns x.st (sorryHOf x.toCArgs)) c ∧ f ≤ x.f
    | .full _ f => fun s => (s.regs.rbx.toBitVec = t.regs.rsp.toBitVec ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s) ∧ Ent x t ∧ f ≤ x.f
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (ucTopN.pre x t.noMem ∗ R))
    | .str c f | .go1 c f | .men c f | .go2 c f | .full c f => fun _ => SepProp.Satisfies (NumCells x.S c ∗ Rest x R ra t f)
  meas
    | .entry => fun _ => 5
    | .str .. => fun _ => 4
    | .go1 .. => fun _ => 3
    | .men .. => fun _ => 2
    | .go2 .. => fun _ => 1
    | .full .. => fun _ => 0

omit [XHost] in
theorem umem_out (x : GArgs) (N R : SepProp) (ra : Int64) (t : MachineData) (f : Nat) : UMem x.toCArgs (N ∗ R) ra t x.gen x.aws f = N ∗ Rest x R ra t f := by
  unfold Rest UMem UFrame
  ac_rfl

omit [XHost] in
theorem rest_room (x : GArgs) (ra : Int64) (t : MachineData) (f : Nat) (h : x.lo.toNat + 112 ≤ t.regs.rsp.toBitVec.toNat) :
    ∃ F : SepProp, ∀ R, Rest x R ra t f = memRegion (t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 72) 72 ∗ (F ∗ R) := by
  have hr := t.regs.rsp.toBitVec.isLt
  have e40 : (t.regs.rsp.toBitVec - 40#64).toNat = t.regs.rsp.toBitVec.toNat - 40 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hs := memRegion_split_below (lo := x.lo) (r := t.regs.rsp.toBitVec - 40#64) (n := 72) (by rw [e40]; lia)
  refine ⟨StoreCells2 x.B x.S x.img ∗ EnvCells x.S x.e ∗ FuelCell x.S f ∗ LitCell x.S x.lr ∗ (ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.hs) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗
    ((x.S + 532#64) ↦₃₂ x.gen) ∗ ((x.S + 928#64) ↦₆₄ x.A) ∗ (x.A ↦₆₄* x.aws) ∗ memRegion x.lo ((t.regs.rsp.toBitVec - 40#64).toNat - 72 - x.lo.toNat) ∗
    (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗
    memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗ ((t.regs.rsp.toBitVec - 40#64) ↦₃₂ BitVec.ofNat 32 x.h) ∗ memRegion (t.regs.rsp.toBitVec - 40#64 + BitVec.ofNat 64 4) 4, fun R => ?_⟩
  unfold Rest UMem UFrame Cr.TopCells
  rw [hs]
  ac_rfl

omit [XHost] in
theorem rest_h24 (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData) (f : Nat) (h : 24 < x.hs.length) :
    ∃ F : SepProp, Rest x R ra t f = ((x.S + 8288#64) ↦₃₂ x.hs.getD 24 0#32) ∗ F := by
  have hc := ConLecheX86.Prove.Store.words32_cell (x.S + 8192#64) x.hs 24 h
  rw [show x.S + 8192#64 + BitVec.ofNat 64 (4 * 24) = x.S + 8288#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hc
  generalize hZ : (ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) (x.hs.take 24)) ∗ (ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8288#64 + 4#64) (x.hs.drop (24 + 1))) = Z at hc
  refine ⟨Z ∗ StoreCells2 x.B x.S x.img ∗ EnvCells x.S x.e ∗ FuelCell x.S f ∗ LitCell x.S x.lr ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗
    ((x.S + 532#64) ↦₃₂ x.gen) ∗ ((x.S + 928#64) ↦₆₄ x.A) ∗ (x.A ↦₆₄* x.aws) ∗ memRegion x.lo ((t.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat) ∗ UFrame x.h R ra t, ?_⟩
  unfold Rest UMem Cr.TopCells
  rw [hc]
  ac_rfl

omit [XHost] in
theorem cell4_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (unpack32 v)
  rw [← pointsTo32_eq_pointsToBytes] at h
  exact h

omit [XHost] in
theorem rest_entry (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData) (f : Nat) (h : x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat) :
    Rest x R ra t f ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (TopCells x.toCArgs x.gen x.aws f t.regs.rsp.toBitVec ∗ R) := by
  unfold Rest UMem UFrame Cr.TopCells
  rw [areaTop5 x.lo t.regs.rsp.toBitVec h, show memRegion (t.regs.rsp.toBitVec - 40#64) 8 = _ from memRegion_split (t.regs.rsp.toBitVec - 40#64) 4 4 (by decide)]
  generalize memRegion (t.regs.rsp.toBitVec - 40#64 + BitVec.ofNat 64 4) 4 = H
  generalize memRegion x.lo ((t.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat) = L
  have h4 := cell4_region (t.regs.rsp.toBitVec - 40#64) (BitVec.ofNat 32 x.h)
  generalize ((t.regs.rsp.toBitVec - 40#64) ↦₃₂ BitVec.ofNat 32 x.h) = C at h4 ⊢
  generalize memRegion (t.regs.rsp.toBitVec - 40#64) 4 = C' at h4 ⊢
  have key : ∀ A B : SepProp, C ∗ (A ∗ B) ⊢ C' ∗ (A ∗ B) := fun _ _ => sepConj_mono_left h4
  refine entails_trans (Entails.of_eq ?_) (entails_trans (key (StoreCells2 x.B x.S x.img ∗ EnvCells x.S x.e ∗ FuelCell x.S f ∗ LitCell x.S x.lr ∗
    (ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.hs) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 532#64) ↦₃₂ x.gen) ∗ ((x.S + 928#64) ↦₆₄ x.A) ∗ (x.A ↦₆₄* x.aws) ∗ L)
    ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗
      memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗ H ∗ R)) (Entails.of_eq ?_))
  · ac_rfl
  · ac_rfl

theorem top_end {x : GArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} (hg : ConLecheX86.Prove.Exit.GiveUpAt t a st) (hcl : ConLecheX86.Prove.F9.Uc.ClassAt (ucExit x.toCArgs) a)
    (hm : st.dmem ⊨ anyHeap ∗ R) : ucTopN.Outcome 0 x R ra t ⟨st, a⟩ := Or.inr ⟨⟨hg, hcl⟩, hm⟩

end Top

end ConLecheX86.F2.Prove.F9.Un
