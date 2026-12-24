import ConLecheX86.F2.Compose.Supply.TwinModelAt
import ConLecheX86.F2.Prove.F9.ClCheckCapSmall
import ConLecheX86.F2.Prove.F9.ClCheckCapTierLaw

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Prove.F9.ClCheckCap (TierI TierLaw)
open ConLecheX86.Prove.F9.Flush (FlushI)
open ConLecheX86.F2.Compose.ValueM (mapAtOf)

variable [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun]

namespace ConLecheX86.F2.Compose.Supply.HclImcMAt

/-- **`tier` per call, by arm**: the identity at a full-map call (`cap_tiers` writes nothing there), the retop
at the call's own arena words otherwise. -/
noncomputable def armTierAt (a : CallArgs) : (MMi a).I.P.St → (MMi a).I.P.St :=
  if ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw then (fun σ => σ)
  else ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M.arenaWords

/-- **`TierOk` per call, by arm.** -/
noncomputable def armOkAt (a : CallArgs) : (MMi a).I.P.St → Prop :=
  if ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw then (fun _ => True)
  else ConLecheX86.F2.Prove.F9.ClCheckCap.tierOkSm (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M.arenaWords

/-- **`TI` per call, by arm**, from the two the law file gives. -/
noncomputable def armTIAt (TIs TIf : ∀ a : CallArgs, TierI (MMi a).I) (a : CallArgs) : TierI (MMi a).I :=
  if _h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw then TIf a else TIs a

theorem armTierAt_full {a : CallArgs} (h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw) :
    armTierAt a = (fun σ => σ) := if_pos h

theorem armTierAt_small {a : CallArgs} (h : ¬ ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw) :
    armTierAt a =
      ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M.arenaWords :=
  if_neg h

theorem armOkAt_full {a : CallArgs} (h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw) :
    armOkAt a = (fun _ => True) := if_pos h

theorem armOkAt_small {a : CallArgs} (h : ¬ ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw) :
    armOkAt a =
      ConLecheX86.F2.Prove.F9.ClCheckCap.tierOkSm (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M.arenaWords :=
  if_neg h

omit [ConLecheX86.F2.Flush.Tiers.SecondRun] in
theorem armTIAt_full {TIs TIf : ∀ a : CallArgs, TierI (MMi a).I} {a : CallArgs}
    (h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw) : armTIAt TIs TIf a = TIf a := dif_pos h

omit [ConLecheX86.F2.Flush.Tiers.SecondRun] in
theorem armTIAt_small {TIs TIf : ∀ a : CallArgs, TierI (MMi a).I} {a : CallArgs}
    (h : ¬ ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw) : armTIAt TIs TIf a = TIs a := dif_neg h

section Arms

variable (L : ∀ a : CallArgs, FlushI (MMi a).I) (TIs TIf : ∀ a : CallArgs, TierI (MMi a).I)
  {XtO : ∀ a : CallArgs, BitVec 64 → BitVec 64 → (MMi a).I.P.St → (MMi a).I.G → X86WP.Heap.SepProp}
  (smallLawAt : ∀ (a : CallArgs), ¬ ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw →
    TierLaw (MMi a).I (TIs a)
      (ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M.arenaWords)
      (ConLecheX86.F2.Prove.F9.ClCheckCap.tierOkSm (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M.arenaWords)
      (L a).LiveF (XtO a))
  (fullLawAt : ∀ (a : CallArgs), ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw →
    TierLaw (MMi a).I (TIf a) (fun σ => σ) (fun _ => True) (L a).LiveF
      (XtO a))

/-- **`GtR` per call, by arm**, named apart from the law so that `hT` can read it back. -/
noncomputable def armGtRAt (a : CallArgs) : BitVec 64 → BitVec 64 →
    (MMi a).I.P.St → (MMi a).I.G → (MMi a).I.G → Prop :=
  if h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw then (fullLawAt a h).GtR
  else (smallLawAt a h).GtR

theorem armGtRAt_full {a : CallArgs} (h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw) :
    armGtRAt L TIs TIf smallLawAt fullLawAt a = (fullLawAt a h).GtR := dif_pos h

theorem armGtRAt_small {a : CallArgs} (h : ¬ ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw) :
    armGtRAt L TIs TIf smallLawAt fullLawAt a = (smallLawAt a h).GtR := dif_neg h

noncomputable def armFpAt (a : CallArgs) : (MMi a).I.P.St → (MMi a).I.G → Prop :=
  if h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw then (fullLawAt a h).Fp
  else (smallLawAt a h).Fp

theorem armFpAt_full {a : CallArgs} (h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw) :
    armFpAt L TIs TIf smallLawAt fullLawAt a = (fullLawAt a h).Fp := dif_pos h

theorem armFpAt_small {a : CallArgs} (h : ¬ ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw) :
    armFpAt L TIs TIf smallLawAt fullLawAt a = (smallLawAt a h).Fp := dif_neg h

/-- **The tier law per call, by arm**, with `GtR := armGtRAt` in both arms so that `hT` can read it back. -/
noncomputable def armLawAt (a : CallArgs) :
    TierLaw (MMi a).I (armTIAt TIs TIf a) (armTierAt a) (armOkAt a) (L a).LiveF
      (XtO a) where
  GtR := armGtRAt L TIs TIf smallLawAt fullLawAt a
  Fp := armFpAt L TIs TIf smallLawAt fullLawAt a
  v_out := by
    by_cases h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw
    · rw [armTIAt_full h, armTierAt_full h, armGtRAt_full L TIs TIf smallLawAt fullLawAt h,
        armFpAt_full L TIs TIf smallLawAt fullLawAt h]
      exact (fullLawAt a h).v_out
    · rw [armTIAt_small h, armTierAt_small h, armGtRAt_small L TIs TIf smallLawAt fullLawAt h,
        armFpAt_small L TIs TIf smallLawAt fullLawAt h]
      exact (smallLawAt a h).v_out
  ok := by
    by_cases h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw
    · rw [armOkAt_full h, armGtRAt_full L TIs TIf smallLawAt fullLawAt h]
      exact (fullLawAt a h).ok
    · rw [armOkAt_small h, armGtRAt_small L TIs TIf smallLawAt fullLawAt h]
      exact (smallLawAt a h).ok
  live := by
    by_cases h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw
    · rw [armTIAt_full h, armTierAt_full h, armGtRAt_full L TIs TIf smallLawAt fullLawAt h]
      exact (fullLawAt a h).live
    · rw [armTIAt_small h, armTierAt_small h, armGtRAt_small L TIs TIf smallLawAt fullLawAt h]
      exact (smallLawAt a h).live
  own := by
    by_cases h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw
    · rw [armTierAt_full h, armGtRAt_full L TIs TIf smallLawAt fullLawAt h]
      exact (fullLawAt a h).own
    · rw [armTierAt_small h, armGtRAt_small L TIs TIf smallLawAt fullLawAt h]
      exact (smallLawAt a h).own
  lo := by
    by_cases h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw
    · rw [armGtRAt_full L TIs TIf smallLawAt fullLawAt h]
      exact (fullLawAt a h).lo
    · rw [armGtRAt_small L TIs TIf smallLawAt fullLawAt h]
      exact (smallLawAt a h).lo

/-- `armLawAt`'s `GtR` IS `armGtRAt`, so `hT` can rewrite its hypothesis by the arm lemmas. -/
theorem armLawAt_GtR {a : CallArgs} :
    (armLawAt L TIs TIf smallLawAt fullLawAt a).GtR = armGtRAt L TIs TIf smallLawAt fullLawAt a := rfl

/-- `armLawAt`'s `Fp` IS `armFpAt`, so the tiers' `hFp` can rewrite its goal by the arm lemmas. -/
theorem armLawAt_Fp {a : CallArgs} :
    (armLawAt L TIs TIf smallLawAt fullLawAt a).Fp = armFpAt L TIs TIf smallLawAt fullLawAt a := rfl

end Arms

end ConLecheX86.F2.Compose.Supply.HclImcMAt
