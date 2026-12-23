import ConLecheX86.Prove.F9.ArmsIface
import ConLecheX86.Prove.F9.PinsC.Bridge

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)

namespace ConLecheX86.Prove.F9.ArmX

variable {α : Type}

/-! ## The wrapper -/

/-- **A contract with the cells `X` lent to it read only** (access fact `XA`): held at the entry, handed back at
the return, and otherwise not touched. `args`, `res` and `ends` are `C`'s. -/
def withRO (C : Contract α) (X : α → SepProp) (XA : α → Prop) : Contract α :=
  { C with
    pre := fun x t => C.pre x t ∗ X x
    post := fun x t s => C.post x t s ∗ X x
    acc := fun x t => C.acc x t ∧ XA x }

theorem withRO_pre (C : Contract α) (X : α → SepProp) (XA : α → Prop) (x : α) (t : MachineData)
    (R : SepProp) : (withRO C X XA).pre x t ∗ R = C.pre x t ∗ (X x ∗ R) := by
  show (C.pre x t ∗ X x) ∗ R = C.pre x t ∗ (X x ∗ R)
  ac_rfl

/-- **A run of `C` whose frame holds the lent cells is a run of `withRO C X XA`**: the cells come back beside the
contract's own memory. -/
theorem withRO_outcome {C : Contract α} {X : α → SepProp} {XA : α → Prop} {d : Nat} {x : α}
    {R : SepProp} {ra : Int64} {t : MachineData} {st : MachineState}
    (h : C.Outcome d x (X x ∗ R) ra t st) : (withRO C X XA).Outcome d x R ra t st := by
  have e : ∀ s' : MachineData,
      (withRO C X XA).post x t.noMem s' ∗ R = C.post x t.noMem s' ∗ (X x ∗ R) := by
    intro s'
    show (C.post x t.noMem s' ∗ X x) ∗ R = C.post x t.noMem s' ∗ (X x ∗ R)
    ac_rfl
  rcases h with ⟨hpc, hret, hk, hr⟩ | ⟨he, hany⟩
  · exact Or.inl ⟨hpc, by rw [e]; exact hret, hk, hr⟩
  · refine Or.inr ⟨he, SepProp.Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]
    exact sepConj_mono_left (entails_anyHeap _)

theorem withRO_meets_of [XHost] {C : Contract α} {X : α → SepProp} {XA : α → Prop} {d : Nat}
    {entry : Int64} (h : C.Meets d entry) : (withRO C X XA).Meets d entry := by
  intro x R ra t hcall hargs hacc hstk
  rw [withRO_pre] at hcall
  exact eventually_weaken _ _ _ _ (fun _ hs => withRO_outcome hs) (h x (X x ∗ R) ra t hcall hargs hacc.1 hstk)

def withTbl [XHost] (C : Contract α) : Contract α := withRO C PinsC.TblX PinsC.TblAcc

/-- `withTbl`'s pre with a frame is `C`'s pre with the table in the frame. -/
theorem withTbl_pre [XHost] (C : Contract α) (x : α) (t : MachineData) (R : SepProp) :
    (withTbl C).pre x t ∗ R = C.pre x t ∗ (PinsC.NatOpTblCells ∗ R) :=
  withRO_pre C PinsC.TblX PinsC.TblAcc x t R

/-- A procedure that meets `C` meets `withTbl C`, with no change to its proof. -/
theorem withTbl_meets_of [XHost] {C : Contract α} {d : Nat} {entry : Int64} (h : C.Meets d entry) :
    (withTbl C).Meets d entry :=
  withRO_meets_of h

/-- **`drv_fold`'s contract with the table lent to it.** -/
abbrev foldXC [XHost] (I : ConLecheX86.Prove.F9.Decl.Iface) :=
  withTbl (ConLecheX86.Prove.F9.Decl.foldC I)

/-- **`decl_step`'s contract with the table lent to it.** -/
abbrev stepXC [XHost] (I : ConLecheX86.Prove.F9.Decl.Iface) :=
  withTbl (ConLecheX86.Prove.F9.Decl.stepC I)

/-- **`decl_gate`'s contract with the table lent to it.** -/
abbrev gateXC [XHost] (I : ConLecheX86.Prove.F9.Decl.Iface) :=
  withTbl (ConLecheX86.Prove.F9.Decl.gateC I)

/-- **A kind contract with the table lent to it**: `decl_kind` at `tg = none`, an arm at `tg = some tag`. -/
abbrev kindXC [XHost] (I : ConLecheX86.Prove.F9.Decl.Iface) (tg : Option Nat) :=
  withTbl (ConLecheX86.Prove.F9.Decl.kindC I tg)

abbrev armXC [XHost] (A : ConLecheX86.Prove.F9.Arms.ArmsI) (tag : Nat) :=
  withTbl (ConLecheX86.Prove.F9.Arms.armC A tag)

/-- `armXC A tag` IS `kindXC A.toIface (some tag)`, as `armC A tag` is `kindC A.toIface (some tag)`: the arms and
`decl_kind` meet one wrapper, and the jump from `decl_kind` to an arm needs no rewrite. -/
theorem armXC_eq [XHost] (A : ConLecheX86.Prove.F9.Arms.ArmsI) (tag : Nat) :
    armXC A tag = kindXC A.toIface (some tag) := rfl

end ConLecheX86.Prove.F9.ArmX
