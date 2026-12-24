import ConLecheX86.F2.Prove.F9.UcTopSpec
import ConLecheX86.Prove.F9.UcModel
import X86WP.Mech.CallRoom
import X86WP.Heap.Extra
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.CrCode
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.UcCode
import ConLecheX86.F2.Prove.F9.UcCrForm
import ConLecheX86.F2.Prove.F9.UcSpec
import ConLecheX86.F2.Prove.F9.CrModel
import ConLecheX86.F2.Prove.F7.LitIface
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F9.Uc.CrForm

namespace ConLecheX86.F2.Prove.F9.Uc.Top
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Uc

variable [XHost]

/-! ## The model side -/

/-- The name handle of `sorryAx` at the view (the H slot `BI_N_SORRY_AX`). -/
abbrev sorryHOf (x : CArgs) : Handle := x.V.wk.get .sorryAxName

/-- The class the mention walk decides (`unresolvedExitH`'s `rest`). -/
def restE (x : CArgs) : Option Exit :=
  match ConLecheX86.Model.mentionsSorryH x.st (sorryHOf x) x.h with
  | some true => some .decline
  | some false => some .reject
  | none => none

omit [XHost] in
/-- With the String support the model's exit is the mention walk's class alone. -/
theorem ucExit_strOk {x : CArgs} (h : strLitH x.st x.V x.V.wk = true) : ucExit x = restE x := by
  simp only [ucExit, ConLecheX86.Model.unresolvedExitH, h, restE, sorryHOf]
  rfl

omit [XHost] in
/-- Without it the string-literal walk comes first. -/
theorem ucExit_notStr {x : CArgs} (h : strLitH x.st x.V x.V.wk = false) :
    ucExit x = (match ConLecheX86.Model.hasStrLitH x.st x.h with
      | some true => some .decline
      | some false => restE x
      | none => none) := by
  simp only [ucExit, ConLecheX86.Model.unresolvedExitH, h, restE, sorryHOf]
  rfl

/-! ## The machine's literal flag is the model's -/

omit [XHost] in
/-- `lit_ok(2)` answers `strLitH` at the view. -/
theorem litOk_eq {st : Store} {V : EnvV} {hs : List (BitVec 32)} (hw : HWk hs V.wk) :
    ConLecheX86.Prove.F7.LitOk.found st V hs (ConLecheX86.Prove.F7.LitOk.slotsOf 2) = strLitH st V V.wk :=
  (congrArg Prod.fst (ConLecheX86.F2.Prove.F9.Cr.litFlagsH_eq_litS (st := st) hw)).symm

/-! ## The frame of `unres_class` -/

omit [XHost] in
/-- The stack area up to `r`, split into the five words of `unres_class`' frame and the area below them. -/
theorem areaTop5 (lo r : BitVec 64) (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
          memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  have e : ∀ n : Nat, n ≤ 40 → (r - BitVec.ofNat 64 n).toNat = r.toNat - n := by
    intro n hn; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e8 := e 8 (by lia)
  have e16 := e 16 (by lia)
  have e24 := e 24 (by lia)
  have e32 := e 32 (by lia)
  have e40 := e 40 (by lia)
  rw [memRegion_split_below (lo := lo) (r := r) (n := 8) (by lia),
    show r.toNat - 8 - lo.toNat = (r - 8#64).toNat - lo.toNat by rw [e8],
    memRegion_split_below (lo := lo) (r := r - 8#64) (n := 8) (by rw [e8]; lia),
    show r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show (r - 8#64).toNat - 8 - lo.toNat = (r - 16#64).toNat - lo.toNat by rw [e8, e16]; lia,
    memRegion_split_below (lo := lo) (r := r - 16#64) (n := 8) (by rw [e16]; lia),
    show r - 16#64 - BitVec.ofNat 64 8 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show (r - 16#64).toNat - 8 - lo.toNat = (r - 24#64).toNat - lo.toNat by rw [e16, e24]; lia,
    memRegion_split_below (lo := lo) (r := r - 24#64) (n := 8) (by rw [e24]; lia),
    show r - 24#64 - BitVec.ofNat 64 8 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show (r - 24#64).toNat - 8 - lo.toNat = (r - 32#64).toNat - lo.toNat by rw [e24, e32]; lia,
    memRegion_split_below (lo := lo) (r := r - 32#64) (n := 8) (by rw [e32]; lia),
    show r - 32#64 - BitVec.ofNat 64 8 = r - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show (r - 32#64).toNat - 8 - lo.toNat = (r - 40#64).toNat - lo.toNat by rw [e32, e40]; lia]

/-- The frame `unres_class` keeps across its calls: the return cell and the five words it pushed (their
values are never read again: the function never returns), beside the caller's frame `R`. -/
def UFrame (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗
    memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗
    memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8 ∗ R

/-- The memory at a cut below the prologue: the contract's cells at the current generation, area and fuel
(the stack area now up to `rsp = entry - 40`) beside the frame. -/
def UMem (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData) (gen : BitVec 32)
    (aws : List (BitVec 64)) (f : Nat) : SepProp :=
  TopCells x gen aws f (t.regs.rsp.toBitVec - 40#64) ∗ UFrame R ra t

/-- The entry's facts, kept at every cut. -/
def Ent (x : CArgs) (t : MachineData) : Prop :=
  ucTopC.args x t ∧ ucTopC.acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    RdOK t.regs.rsp.toBitVec 8

/-- The registers at a cut below the prologue: `rsp` 40 bytes down, `rbp` = `h`, `r12` the view flag,
`rbx` the walk table of kind 5, `r14`, `r15` as at the entry. -/
def Fr (x : CArgs) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.regs.rbp.toBitVec.toNat = x.h ∧
    s.regs.r12.toBitVec = baseW x.e ∧ s.regs.rbx.toBitVec = x.A + 5242880#64 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

/-! ## The cuts -/

/-- The cuts of `unres_class`. Each carries the generation and the area the memory holds and the fuel left. -/
inductive Cut
  | entry
  /-- `unres_class__str`: the walk_begin of the string-literal walk -/
  | str (f : Nat)
  /-- `unres_class__wrap1`: its carry -/
  | wrap1 (gen : BitVec 32) (aws : List (BitVec 64)) (f : Nat)
  /-- `unres_class__go1`: the string-literal walk -/
  | go1 (gen : BitVec 32) (aws : List (BitVec 64)) (f : Nat)
  /-- `unres_class__sorry`: the walk_begin of the mention walk -/
  | men (gen : BitVec 32) (aws : List (BitVec 64)) (f : Nat)
  /-- `unres_class__wrap2`: its carry -/
  | wrap2 (gen : BitVec 32) (aws : List (BitVec 64)) (f : Nat)
  /-- `unres_class__go2`: the mention walk -/
  | go2 (gen : BitVec 32) (aws : List (BitVec 64)) (f : Nat)

/-- The cut table of `unres_class`. No edge goes back: the measure falls along every one of them. -/
def cuts (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "unres_class"
    | .str _ => "unres_class__str"
    | .wrap1 .. => "unres_class__wrap1"
    | .go1 .. => "unres_class__go1"
    | .men .. => "unres_class__sorry"
    | .wrap2 .. => "unres_class__wrap2"
    | .go2 .. => "unres_class__go2"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧ Ent x t
    | .str f => fun s => Fr x t s ∧ Ent x t ∧
        strLitH x.st x.V x.V.wk = false ∧ f ≤ x.f
    | .wrap1 _gen aws f => fun s => Fr x t s ∧ Ent x t ∧
        strLitH x.st x.V x.V.wk = false ∧ aws.length = aWords ∧ f ≤ x.f
    | .go1 gen aws f => fun s => Fr x t s ∧ Ent x t ∧
        strLitH x.st x.V x.V.wk = false ∧ aws.length = aWords ∧
        MemoOK (UcP (ucAns x.st 0)) ucKind gen aws ∧ StampsLe gen aws ∧ f ≤ x.f
    | .men gen aws f => fun s => Fr x t s ∧ Ent x t ∧
        ucExit x = restE x ∧ aws.length = aWords ∧ StampsLe gen aws ∧ f ≤ x.f
    | .wrap2 _gen aws f => fun s => Fr x t s ∧ Ent x t ∧
        ucExit x = restE x ∧ aws.length = aWords ∧ f ≤ x.f
    | .go2 gen aws f => fun s => Fr x t s ∧ Ent x t ∧
        ucExit x = restE x ∧ aws.length = aWords ∧
        MemoOK (UcP (ucAns x.st (sorryHOf x))) ucKind gen aws ∧ StampsLe gen aws ∧ f ≤ x.f
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (ucTopC.pre x t.noMem ∗ R))
    | .str f => fun _ => SepProp.Satisfies (UMem x R ra t x.gen x.aws f)
    | .wrap1 gen aws f | .go1 gen aws f | .men gen aws f | .wrap2 gen aws f | .go2 gen aws f =>
        fun _ => SepProp.Satisfies (UMem x R ra t gen aws f)
  meas
    | .entry => fun _ => 10
    | .str _ => fun _ => 8
    | .wrap1 .. => fun _ => 7
    | .go1 .. => fun _ => 6
    | .men .. => fun _ => 4
    | .wrap2 .. => fun _ => 3
    | .go2 .. => fun _ => 2

/-! ## The forms the regions share -/

omit [XHost] in
/-- The stack area up to `r` is the one word below `r` and the area below it. -/
theorem split1 {lo r : BitVec 64} (hlo : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e8 : (r - 8#64).toNat = r.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 8) hlo, e8]

omit [XHost] in
theorem anyAbs {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
/-- One ghost value and the pure fact under it. -/
theorem sat_open1 {α : Type} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ B ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

/-- `sat_open1` in front of a `wpS` goal. -/
theorem wpS_open1 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → X86WP.wpS p Q E s (Satisfies (A ∗ B ∗ (C a ∗ F)))) :
    X86WP.wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F))) :=
  fun m hm => let ⟨a, hφ, hm'⟩ := sat_open1 hm; h a hφ m hm'

end ConLecheX86.F2.Prove.F9.Uc.Top
