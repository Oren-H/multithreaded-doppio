import ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.ArmsM
import ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.TierM
import ConLecheX86.Hand.F2.Prove.Kept.ResWalkE.All
import ConLecheX86.Hand.F2.Prove.Kept.ResWalkXMeets
import ConLecheX86.Hand.Prove.Lpu.Meets
import ConLecheX86.Hand.Prove.Lpu.Subset
import ConLecheX86.Hand.Compose.PlacedLpu
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Compose.Supply.ArmsAtMap
import ConLecheX86.F2.Compose.Supply.CcvICM
import ConLecheX86.F2.Compose.Supply.CcvEMFacts
import ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed
import ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.CodeText
import ConLecheX86.Hand.Prove.Lpu.SubsetText
import ConLecheX86.F2.Compose.Supply.ArmsAtMapText

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Model
open ConLecheX86.F2.Compose.ValueM (MapAt viewsAt)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F9.Arms (CcvI)
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt)

namespace ConLecheX86.F2.Compose.Supply.NamesConstsAt

variable {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version30.code ro]

include ro

open ConLecheX86.Hand.F2.Prove.Kept.NamesConsts in
/-- **`names_consts`' own contract** in the composed code. -/
theorem names_consts_c16 : namesConstsC.Meets 0 (Kraken.Labels.label! "names_consts") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_names_consts
  obtain ⟨_, hkl⟩ := HostOf.placed (ro := ro) ConLecheX86.Hand.Compose.PlacedLpu.inf3_lpu
  obtain ⟨_, hkr⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_res_walk
  rw [← code_eq_text] at hk
  rw [← ConLecheX86.F2.Prove.Kept.Fresh.X.code_eq_text] at hkr
  exact names_consts_meets_code hk.append_left.append_left hk.append_left.append_right hk.append_right hkr
    ⟨ConLecheX86.F2.Prove.Kept.Fresh.E.setRuns hkr, ConLecheX86.Hand.Prove.Lpu.lpu_go_meets hkl, ConLecheX86.Hand.Prove.Lpu.lpu_go_m_meets hkl⟩
    (ConLecheX86.Hand.Prove.Lpu.Sub.lpu_subset_meets hkl)

/-- **`names_consts` in the arms' form**, at every map and input length. -/
theorem names_at (P : MapAt) (n : Nat) : (ConLecheX86.F2.Prove.F9.Arms.namesConstsCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "names_consts") :=
  ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.names_arms P.M (viewsAt P.M P.Lw P.is n).O (viewsAt P.M P.Lw P.is n).LR
    (ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed.keep_viewsAt P.M P.is n)
    (ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.names_whole_meets P.M (viewsAt P.M P.Lw P.is n).WL (names_consts_c16 (ro := ro)) false)

/-- **`names_consts` at the tier, environment kept**, at every map and arena size. -/
theorem namesWE_atM (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (cap : Nat) :
    (CcvI.namesConstsWR (ConLecheX86.F2.Compose.Supply.CcvEM.theCcvEM M L cap)).Meets 0 (Kraken.Labels.label! "names_consts") :=
  ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.names_tierE M L _ (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M L) _ _ _ cap (fun _ _ _ => rfl)
    (ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.names_whole_meets M L (names_consts_c16 (ro := ro)) true)

/-- **`names_consts` at the tier**, at every map and arena size. -/
theorem namesW_atM (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (cap : Nat) :
    (CcvI.namesConstsWR (ConLecheX86.F2.Compose.Supply.CcvICM.theCcvM M L cap)).Meets 0 (Kraken.Labels.label! "names_consts") :=
  ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.names_tierR _ _ _ cap (namesWE_atM (ro := ro) M L cap)

end ConLecheX86.F2.Compose.Supply.NamesConstsAt
