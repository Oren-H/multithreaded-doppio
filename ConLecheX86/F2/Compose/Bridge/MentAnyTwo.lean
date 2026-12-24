import ConLecheX86.F2.Compose.Bridge.TwoWaysK
import ConLecheX86.F2.Compose.Bridge.MentAnyKM
import ConLecheX86.F2.Compose.Bridge.MentAnyHM
import ConLecheX86.F2.Compose.Bridge.MentAnyIM
import ConLecheX86.F2.Compose.Bridge.MentAnyBKM
import ConLecheX86.F2.Compose.Bridge.MentAnyBHM
import ConLecheX86.F2.Compose.Bridge.MentAnyBIM

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Walk (aWords)
open ConLecheX86.F2.Prove.Walk (testP)
open ConLecheX86.F2.Compose.Bridge.TwoWaysK (rmC_two ibC_two ibWC_two)

namespace ConLecheX86.F2.Compose.Bridge.MentAnyTwo

variable [XHost] {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
  {nd k : Nat} (hnd : 80 ≤ nd)
  (hwfit : ∀ fe (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ, KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ → x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64)
  (hk : XInfixAt (testP "ib_mentions_any" "ib_mentions_any_b" "ib_mentions_any__door") k)
  (hA : ConLecheX86.F2.Prove.Walk.Whole.MeetsW ConLecheX86.F2.Prove.F11.MentionsGo.mentAnyC ConLecheX86.F2.Prove.F11.MentionsAny.AnyDoor 0 (Kraken.Labels.label! "ib_mentions_any__door"))
  (hB : ConLecheX86.F2.Prove.F11.MentionsBGo.mentAnyC.Meets 0 (Kraken.Labels.label! "ib_mentions_any_b"))
include hV hnd hwfit hk hA hB

theorem mentionsAnyG_two : (G2.mentionsAnyG T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any") :=
  have h := MentAnyBKM.mentionsAnyG_of_mentAnyCM M L T hV (nd := nd) (by lia) hwfit hB
  rmC_two M L hV hk (fun _ _ _ _ h => h) (MentAnyKM.mentionsAnyG_wholeM M L T hV hnd hA h) h

theorem mentionsAnyHIC_two : (G4.P7.mentionsAnyHIC T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any") :=
  have h := MentAnyBHM.mentionsAnyHIC_of_mentAnyCM M L T hV (nd := nd) (by lia) hwfit hB
  ibWC_two M L hV hk (fun _ _ _ _ h => h) (MentAnyHM.mentionsAnyHIC_wholeM M L T hV hnd hA h) h

theorem mentionsAnyIC_two : (G4.mentionsAnyIC T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any") :=
  have h := MentAnyBIM.mentionsAnyIC_of_mentAnyCM' M L T hV (nd := nd) (by lia) hwfit hB
  ibC_two M L hV hk (fun _ _ _ _ h => h) (MentAnyIM.mentionsAnyIC_wholeM M L T hV hnd hA h) h

end ConLecheX86.F2.Compose.Bridge.MentAnyTwo
