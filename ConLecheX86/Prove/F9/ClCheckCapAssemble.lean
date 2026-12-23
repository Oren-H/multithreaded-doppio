import ConLecheX86.Prove.F9.ClCheckCapTierLaw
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
open ConLecheX86.Prove.Cap (capTiersC CapTiersMeets)
open ConLecheX86.Prove.F0.LayoutCapM (EntryLayoutCapMeets)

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

/-- **A contract met is met with its ghost held by the pre** (dependent form; `exG_meets`' proof). -/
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

/-- **`cap_tiers` at the capped `cl_check`'s call, one model per call**: `capTiersC` with its ghost read off
`FrontOut (M a).I`'s witness at the call's `TierI`. -/
def tiersCD : Contract CallArgs :=
  exGD (β := fun a => FrontGhost (M a).I) capTiersC (fun a q => (TI a).tw (Wof a) (Bf a) q.σ0 q.g0)
    (fun a q => frontPure (M a).I a.b a.pb (Wof a) (Bf a) (lof a) q)
    (fun a q t => frontRest (M a).I (TI a) (Wof a) (Bf a) (lof a) q t)

theorem tiersCD_meets (h : CapTiersMeets) : (tiersCD M TI Bf lof).Meets 0 (Kraken.Labels.label! "cap_tiers") :=
  exGD_meets (c := capTiersC) h _ _ _

theorem tiersD_pre (a : CallArgs) (e : MachineData) (hS : e.regs.r14.toBitVec = Wof a) :
    FrontOut (M a).I a.b a.pb (Wof a) (Bf a) (lof a) e ∗ emp ⊢ (tiersCD M TI Bf lof).pre a e ∗ emp :=
  tiers_pre (M a).I (TI a) Bf lof a e hS

theorem tiersD_args (a : CallArgs) (e : MachineData) : (tiersCD M TI Bf lof).args a e :=
  tiers_args (M a).I (TI a) Bf lof a e

theorem tiersD_acc (a : CallArgs) (e : MachineData) (hS : e.regs.r14.toBitVec = Wof a)
    (hW : WrOK (Wof a) 4096) : (tiersCD M TI Bf lof).acc a e :=
  tiers_acc (M a).I (TI a) Bf lof a e hS hW

theorem tiersD_ends (a : CallArgs) (e : MachineData) (a' : Int64) (s : MachineData)
    (h : (tiersCD M TI Bf lof).ends a e a' s) : GiveUpAt e a' s :=
  tiers_ends (M a).I (TI a) Bf lof a e a' s h

theorem tiersD_post (tier : ∀ a, (M a).I.P.St → (M a).I.P.St) (TierOk : ∀ a, (M a).I.P.St → Prop)
    (Lv : ∀ a, (M a).I.P.St → (M a).I.G → (M a).I.P.Rec → Prop)
    (Xt : ∀ _ : CallArgs, BitVec 64 → BitVec 64 → SepProp)
    (TL : ∀ a, TierLaw (M a).I (TI a) (tier a) (TierOk a) (Lv a) (Xt a))
    (Tl : ∀ a, (M a).I.P.St → (M a).I.G → Prop) (a : CallArgs)
    (hT : ∀ (q : FrontGhost (M a).I), frontPure (M a).I a.b a.pb (Wof a) (Bf a) (lof a) q →
      ∀ g', (TL a).GtR (Wof a) (Bf a) q.σ0 q.g0 g' →
      (M a).I.V (Wof a) (Bf a) (tier a q.σ0) g' ⊢ ⌜Tl a (tier a q.σ0) g'⌝ ∗ (M a).I.V (Wof a) (Bf a) (tier a q.σ0) g')
    (e e' : MachineData) (hS : e.regs.r14.toBitVec = Wof a) :
    (tiersCD M TI Bf lof).post a e e' ∗ Xt a (Wof a) (Bf a) ⊢
      FrontOutT (M a).I (tier a) (TierOk a) (Lv a) (Tl a) a.b a.pb (Wof a) (Bf a) (lof a) e ∗ anyHeap :=
  tiers_post (M a).I (TI a) Bf lof (TL a) (Tl a) a hT e e' hS

end

/-! ## 3. `PartsC` from its parts -/

section
variable [XHost]

end

end ConLecheX86.Prove.F9.ClCheckCap
