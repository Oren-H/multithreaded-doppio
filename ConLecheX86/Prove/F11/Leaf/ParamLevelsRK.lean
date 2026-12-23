import ConLecheX86.Prove.F11.Leaf.CloseTeleRK

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F11.Leaf.CloseTeleRK (map_toNat_inj ibC_of_ibWC_emp)

namespace ConLecheX86.Prove.F11.Leaf.ParamLevelsRK

variable [XHost]

/-- With the names' cells `vs` in hand (they stand for `l`, the count fits, the list is readable), `LpsRO A l` is the
list `count :: vs` at `A`. -/
theorem lpsRO_eq {A : BitVec 64} {l : List Handle} {vs : List (BitVec 32)}
    (hv : vs.map BitVec.toNat = l) (h32 : l.length < 2 ^ 32) (hrd : RdOK A (4 * (l.length + 1))) :
    LpsRO A l = (A ↦₃₂ᵣ* (BitVec.ofNat 32 l.length :: vs)) := by
  apply SepProp.Entails.antisymm
  · unfold LpsRO
    refine sepExists_elim fun ws => ?_
    refine pure_elim fun hw => ?_
    have e : ws = vs := map_toNat_inj (hw.1.trans hv.symm)
    subst e
    exact entails_refl _
  · unfold LpsRO
    exact entails_trans (pure_intro (P := A ↦₃₂ᵣ* (BitVec.ofNat 32 l.length :: vs)) ⟨hv, h32, hrd⟩)
      (sepExists_intro (P := fun ws : List (BitVec 32) =>
        ⌜ws.map BitVec.toNat = l ∧ l.length < 2 ^ 32 ∧ RdOK A (4 * (l.length + 1))⌝ ∗
          (A ↦₃₂ᵣ* (BitVec.ofNat 32 l.length :: ws))) vs)

/-- **Opening `LpsRO` in a WP goal**: the names' cells `vs`, the handles they stand for, the count's bound, `RdOK`. -/
theorem wpS_lpsRO {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {A : BitVec 64} {l : List Handle} (hP : P ⊢ LpsRO A l ∗ F)
    (h : ∀ vs : List (BitVec 32), vs.map BitVec.toNat = l → l.length < 2 ^ 32 → RdOK A (4 * (l.length + 1)) →
      wpS p Q E s (SepProp.Satisfies ((A ↦₃₂ᵣ* (BitVec.ofNat 32 l.length :: vs)) ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have hm' := SepProp.Satisfies.mono hP hm
  unfold LpsRO at hm'
  rw [sepExists_sepConj] at hm'
  obtain ⟨hh, ⟨vs, hvs⟩, hk⟩ := hm'
  dsimp only at hvs
  rw [sepConj_assoc, pure_sepConj] at hvs
  exact h vs hvs.1.1 hvs.1.2.1 hvs.1.2.2 m ⟨hh, hvs.2, hk⟩

variable (T : TierI)

end ConLecheX86.Prove.F11.Leaf.ParamLevelsRK
