import ConLecheX86.Prove.F9.ClCheckCapTiers
import ConLecheX86.Prove.F9.ClPartsELM

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs SliceOk PureAccepts)
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F9.Top (TopModel FrontGhost FrontOut)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F9.Flush (FlushI)

namespace ConLecheX86.Prove.F9.ClCheckCap

/-! ## 1. A contract whose ghost the entry memory holds, at a witness type that depends on the ghost -/

section ExGD

variable {α γ : Type} {β : γ → Type}

/-- **`c` with its ghost held by the pre, dependent form**: as `exG`, with the witness `w : β y`. -/
def exGD (c : Contract α) (f : ∀ y, β y → α) (Φ : ∀ y, β y → Prop) (G : ∀ y, β y → MachineData → SepProp) :
    Contract γ where
  pre y t := ∃∗ w : β y, ⌜Φ y w ∧ c.args (f y w) t⌝ ∗ (c.pre (f y w) t ∗ G y w t)
  post y t s := ∃∗ w : β y, ⌜Φ y w ∧ c.res (f y w) t s⌝ ∗ (c.post (f y w) t s ∗ G y w t)
  ends y t a s := ∃ w, Φ y w ∧ c.ends (f y w) t a s
  acc y t := ∀ w, Φ y w → c.acc (f y w) t

theorem exGD_meets [XHost] {c : Contract α} {d : Nat} {entry : Int64} (h : c.Meets d entry)
    (f : ∀ y, β y → α) (Φ : ∀ y, β y → Prop) (G : ∀ y, β y → MachineData → SepProp) :
    (exGD c f Φ G).Meets d entry := by
  intro y R ra t hcall _ hacc hstk
  obtain ⟨hal, hdf, a1, b1, hu1, hd1, hA, a2, b2, hu2, hd2, hB, hh, hhold, hmatch⟩ := hcall
  have hhold' : (∃∗ w : β y, (⌜Φ y w ∧ c.args (f y w) t.noMem⌝ ∗
      (c.pre (f y w) t.noMem ∗ G y w t.noMem)) ∗ R).holds hh := by
    rw [← sepExists_sepConj]; exact hhold
  obtain ⟨w, hw0⟩ := hhold'
  have hw : ((⌜Φ y w ∧ c.args (f y w) t.noMem⌝ ∗ (c.pre (f y w) t.noMem ∗ G y w t.noMem)) ∗ R).holds hh :=
    hw0
  rw [sepConj_assoc, pure_sepConj] at hw
  obtain ⟨⟨hΦ, hargs⟩, hw⟩ := hw
  rw [sepConj_assoc] at hw
  refine h.use (x := f y w) (R := G y w t.noMem ∗ R)
    ⟨hal, hdf, a1, b1, hu1, hd1, hA, a2, b2, hu2, hd2, hB, hh, hw, hmatch⟩ hargs (hacc w hΦ) hstk ?_
  intro st ho
  apply Eventually.done
  rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h =>
      Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => SepProp.Satisfies.mono ?_ h) h) hmem⟩, hk, trivial⟩
    rw [← sepConj_assoc]
    refine sepConj_mono_left ?_
    exact entails_trans (pure_intro (φ := Φ y w ∧ c.res (f y w) t.noMem st.data.noMem) ⟨hΦ, hr⟩)
      (sepExists_intro (P := fun w => ⌜Φ y w ∧ c.res (f y w) t.noMem st.data.noMem⌝ ∗
        (c.post (f y w) t.noMem st.data.noMem ∗ G y w t.noMem)) w)
  · refine Or.inr ⟨⟨w, hΦ, he⟩, SepProp.Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

end ExGD

/-! ## 2. `cap_tiers` at a model per call -/

section
variable [XHost] (M : CallArgs → TopModel) (TI : ∀ a, TierI (M a).I) (Bf lof : CallArgs → BitVec 64)

end

section
variable [XHost]

end

end ConLecheX86.Prove.F9.ClCheckCap
