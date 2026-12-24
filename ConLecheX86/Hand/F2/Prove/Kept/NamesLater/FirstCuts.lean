import ConLecheX86.Hand.F2.Prove.Kept.LpMark.C
import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.FirstCode
import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.ReplayC
import ConLecheX86.Hand.Prove.Lpu2.TopSpec
import ConLecheX86.Hand.Prove.Lpu.SubsetC
import ConLecheX86.Hand.Prove.Lpu.Out
import ConLecheX86.F2.Prove.F9.LpCall
import ConLecheX86.Prove.F9.LpModel
import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F9.Lp (names lpKind LpP lpAns)
open ConLecheX86.F2.Prove.F9.Lp (NArgs NCells allLPN)
open ConLecheX86.Hand.Prove.Lpu (RCells tOff tWords)
open ConLecheX86.Hand.Prove.Lpu.Top (rOff RInv TCells)
open ConLecheX86.Hand.Prove.Lpu2 (R2Cells d2Off sOff sWords)
open ConLecheX86.Hand.Prove.Lpu2.Top (TArgs2 RInv2 TCells2 TArgsOK2 TPost2 TAcc2 allLPU2 firstC firstW FirstSays)
open ConLecheX86.Hand.Kept

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesLater

/-! ## The stack -/

/-- The area below `r`, its top word apart. -/
theorem area_cut {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e8 : (r - 8#64).toNat = r.toNat - 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (lo := lo) (r := r) (n := 8) h, e8]

/-- Its three top words apart. -/
theorem area_cut3 {lo r : BitVec 64} (h : lo.toNat + 24 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion lo ((r - 24#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e8 : (r - 8#64).toNat = r.toNat - 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e16 : (r - 16#64).toNat = r.toNat - 16 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [area_cut (lo := lo) (r := r) (by lia), area_cut (lo := lo) (r := r - 8#64) (by lia), show r - 8#64 - 8#64 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    area_cut (lo := lo) (r := r - 16#64) (by lia), show r - 16#64 - 8#64 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

theorem any1 {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-- The result register after a call, as a lemma: the kernel then compares no state records. -/
theorem afterCall_noMem_rax (s s' : MachineData) : (afterCall s s').noMem.regs.rax = s'.regs.rax := rfl

/-! ## What holds from the pushes on -/

/-- The walk's number and words behind a try: other walks' marks live on. -/
def Walked (x : TArgs2) (g : BitVec 32) (aws : List (BitVec 64)) : Prop :=
  aws.length = aWords ∧ StampsLe g aws ∧ ∀ k, k < 16 → k ≠ lpKind → LiveFrom k x.n.gen x.n.aws g aws

/-- The list with another account. -/
def acct (q : FrLater.Img) (v : BitVec 64) : FrLater.Img := { q with sum := v }

variable [XHost]

/-- What holds from the pushes on: three words below the return cell, `r12` the names, the term has a level name. -/
def FMid (x : TArgs2) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ (s.regs.rbp = t.regs.rbp ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15) ∧ s.regs.r12 = t.regs.rdi ∧
    s.df = false ∧ Kept t s ∧ firstC.args x t ∧ firstC.acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ RdOK t.regs.rsp.toBitVec 8 ∧ x.n.st.hasLP t.regs.rsi.toBitVec.toNat = true

/-- The memory from the pushes on. -/
def FMem (x : TArgs2) (R : SepProp) (ra : Int64) (t : MachineData) (g : BitVec 32) (aws : List (BitVec 64)) (v : BitVec 64) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rsi.toBitVec) ∗
    (NCells x.n t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rdi.toBitVec g aws (t.regs.rsp.toBitVec - 24#64) ∗ (RCells (t.regs.r14.toBitVec + rOff) x.D x.dw x.ws ∗
      (R2Cells (t.regs.r14.toBitVec + rOff) x.D2 x.dw2 x.ws2 ∗ (FrLater.cells t.regs.r14.toBitVec (acct x.q v) ∗ R))))

inductive FCut where
  | entry
  | try
  | go (g : BitVec 32) (aws : List (BitVec 64))
  | keep (g : BitVec 32) (aws : List (BitVec 64)) (v : BitVec 64)
  | late (g : BitVec 32) (aws : List (BitVec 64)) (v : BitVec 64)

/-- The cut table of `names_first`. -/
def fcuts (x : TArgs2) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts FCut where
  lab
    | .entry => "names_first"
    | .try => "names_first__try"
    | .go .. => "names_first__go"
    | .keep .. => "names_first__keep"
    | .late .. => "names_first__late"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧ firstC.args x t ∧ firstC.acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ RdOK t.regs.rsp.toBitVec 8
    | .try => fun s => FMid x t s
    | .go g aws => fun s => FMid x t s ∧ Walked x g aws ∧ LpMark.Fresh g aws
    | .keep g aws _ => fun s => FMid x t s ∧ Walked x g aws ∧ allLPDefinedH x.n.st (names x.n.pv) t.regs.rsi.toBitVec.toNat = some true
    | .late g aws _ => fun s => FMid x t s ∧ Walked x g aws
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (firstC.pre x t.noMem ∗ R))
    | .try => fun _ => Satisfies (FMem x R ra t x.n.gen x.n.aws x.q.sum)
    | .go g aws => fun _ => Satisfies (FMem x R ra t g aws x.q.sum)
    | .keep g aws v | .late g aws v => fun _ => Satisfies (FMem x R ra t g aws v)
  meas
    | .entry => fun _ => 4
    | .try => fun _ => 3
    | .go .. => fun _ => 2
    | .keep .. => fun _ => 1
    | .late .. => fun _ => 0

/-! ## The return -/

omit [XHost] in
theorem Walked.refl {x : TArgs2} (hl : x.n.aws.length = aWords) (hs : StampsLe x.n.gen x.n.aws) : Walked x x.n.gen x.n.aws := ⟨hl, hs, fun j _ _ => LiveFrom.refl j _ _⟩

omit [XHost] in
theorem post_intro {x : TArgs2} {S B L r : BitVec 64} (g : BitVec 32) (aws : List (BitVec 64)) (v : Tabs) (q : FrLater.Img) (hw : Walked x g aws) (hv : v.OK x.n.st)
    (hle : x.D <+: v.D ∧ x.D2 <+: v.D2) (hq : FrLater.Holds x.n.st q) :
    (NCells x.n S B L g aws r ∗ RCells (S + rOff) v.D v.dw v.ws) ∗ (R2Cells (S + rOff) v.D2 v.dw2 v.ws2 ∗ FrLater.cells S q) ⊢ TPost2 x S B L r :=
  fun h hp => ⟨g, aws, v.D, v.dw, v.ws, v.D2, v.dw2, v.ws2, q, (pure_intro ⟨hw, hle.1, hle.2, hv.1, hv.2, hq⟩) h hp⟩

/-- **A return of `names_first`**: what the outcome asks, from the cells at the return. -/
theorem f_ret {x : TArgs2} {R : SepProp} {ra : Int64} {t st : MachineData} (g : BitVec 32) (aws : List (BitVec 64)) (v : Tabs) (q : FrLater.Img) (r : Option Bool)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hw : Walked x g aws) (hv : v.OK x.n.st)
    (hle : x.D <+: v.D ∧ x.D2 <+: v.D2) (hq : FrLater.Holds x.n.st q) (hans : FirstSays x.n.st (names x.n.pv) t.regs.rsi.toBitVec.toNat r) (hres : st.regs.rax.toBitVec.toNat = firstW r)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (NCells x.n t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rdi.toBitVec g aws t.regs.rsp.toBitVec ∗
      (RCells (t.regs.r14.toBitVec + rOff) v.D v.dw v.ws ∗ (R2Cells (t.regs.r14.toBitVec + rOff) v.D2 v.dw2 v.ws2 ∗ (FrLater.cells t.regs.r14.toBitVec q ∗ R))))) :
    firstC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨r, hans, hres⟩⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  refine Satisfies.mono (entails_trans ?_ (sepConj_mono (pointsTo64_memRegion _ ra.toBitVec) (sepConj_mono_left (post_intro (x := x) g aws v q hw hv hle hq)))) hm
  xent

end ConLecheX86.Hand.F2.Prove.Kept.NamesLater
