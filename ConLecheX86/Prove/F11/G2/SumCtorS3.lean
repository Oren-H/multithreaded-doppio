import ConLecheX86.Prove.F11.G2.SumCtorSeg

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G2.SumCtor

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

section S3

variable [XHost] (T : TierI)

omit [XHost] in
/-- The bytes `ib_alloc` made: the spine buffer's `n` bytes and the rest up to the new top `r`. -/
theorem seg3_split {A r : BitVec 64} {n k : Nat} (hr : r.toNat = A.toNat + k) (hn : n ≤ k) :
    memRegion A k = memRegion A n ∗ memRegion (A + BitVec.ofNat 64 n) (r.toNat - (A.toNat + n)) := by
  have hlt := r.isLt
  have e : r.toNat - (A.toNat + n) = k - n := by omega
  rw [e, ← memRegion_split A n (k - n) (by omega), Nat.add_sub_cancel' hn]

/-- A copy of a record of the chunks taken into the memory assertion of a WP goal. -/
theorem seg3_take {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) {P Q : SepProp}
    {p : Program} {Qp : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (he : P ⊢ ROCells R ∗ Q) (hw : wpS p Qp E s (SepProp.Satisfies ((a ↦₆₄ᵣ* rec) ∗ (ROCells R ∗ Q)))) :
    wpS p Qp E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono (SepProp.entails_trans he
    (SepProp.entails_trans (sepConj_mono_left (ro_take h)) (by xent))) hm) hw

omit [XHost] in
/-- The copy given back to the chunks. -/
theorem seg3_give {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) {P Q : SepProp}
    {m : Mem 64} (he : P ⊢ (a ↦₆₄ᵣ* rec) ∗ (ROCells R ∗ Q)) (hm : m ⊨ P) : m ⊨ ROCells R ∗ Q :=
  Satisfies.mono (SepProp.entails_trans he (SepProp.entails_trans (by xent) (sepConj_mono_left (ro_give h)))) hm

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ anyHeap ∗ (A₁ ∗ (A₂ ∗ (… ∗ R)))`, by forward steps only. -/
local syntax "seg3_xdrop " ident : tactic
macro_rules
  | `(tactic| seg3_xdrop $h) =>
    `(tactic| ((repeat (replace $h := ConLecheX86.Prove.F7.any_absorb $h)); exact $h))

/-- A pure fact in front of the memory of a `wpS` goal. -/
theorem seg3_pure_front {φ : Prop} {P : SepProp} {p : Program} {Qp : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} (hw : φ → wpS p Qp E s (SepProp.Satisfies P)) :
    wpS p Qp E s (SepProp.Satisfies (⌜φ⌝ ∗ P)) := by
  intro m hm
  obtain ⟨h, hP, hk⟩ := hm
  rw [pure_sepConj] at hP
  exact hw hP.1 m ⟨h, hP.2, hk⟩

end S3

end ConLecheX86.Prove.F11.G2.SumCtor
