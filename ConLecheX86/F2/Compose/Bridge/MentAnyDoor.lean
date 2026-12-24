import ConLecheX86.F2.Compose.Bridge.MentAnyTwo
import ConLecheX86.F2.Compose.Supply.OldForms
import ConLecheX86.F2.Prove.F11.MentionsAny
import ConLecheX86.F2.Prove.F11.MentionsAnyCodeText
import ConLecheX86.F2.Prove.Walk.TwoWaysAt

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Walk (aWords)

namespace ConLecheX86.F2.Compose.Bridge.MentAnyTwo

variable [XHost]

structure MentDoor : Prop where
  test : ∃ k, XInfixAt (ConLecheX86.F2.Prove.Walk.testP "ib_mentions_any" "ib_mentions_any_b" "ib_mentions_any__door") k
  door : ConLecheX86.F2.Prove.Walk.Whole.MeetsW MentionsGo.mentAnyC MentionsAny.AnyDoor 0 (Kraken.Labels.label! "ib_mentions_any__door")
  old : MentionsBGo.mentAnyC.Meets 0 (Kraken.Labels.label! "ib_mentions_any_b")

theorem mentDoor_of [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_mentions_any k)
    (hlh : ConLecheX86.Prove.F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has")) : MentDoor := by
  have hk' : XInfixAt MentionsAnyCode.code k := by rw [MentionsAnyCode.code_eq_text]; exact hk
  exact ⟨⟨k, ConLecheX86.F2.Prove.Walk.test_infix rfl hk'⟩,
    let ⟨_, hleaf⟩ := ConLecheX86.F2.Compose.Supply.ZeroWords.look_ok.2
    MentionsAny.mentAny_met hk' hleaf hlh ConLecheX86.F2.Compose.Supply.ZeroWords.bw_ok ConLecheX86.F2.Compose.Supply.ZeroWords.look_ok,
    ConLecheX86.F2.Compose.Supply.ZeroWords.mentionsAny_b hlh⟩

variable {L2 : ConLecheX86.Model.Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : TierI)
  (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd : Nat} (hnd : 80 ≤ nd)
  (hwfit : ∀ fe (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ, KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ → x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64)
  (h : MentDoor)
include hV hnd hwfit h

theorem mentionsAnyG_of_door : (G2.mentionsAnyG T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any") :=
  let ⟨_, hk⟩ := h.test
  mentionsAnyG_two M L T hV hnd hwfit hk h.door h.old

theorem mentionsAnyHIC_of_door : (G4.P7.mentionsAnyHIC T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any") :=
  let ⟨_, hk⟩ := h.test
  mentionsAnyHIC_two M L T hV hnd hwfit hk h.door h.old

theorem mentionsAnyIC_of_door : (G4.mentionsAnyIC T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any") :=
  let ⟨_, hk⟩ := h.test
  mentionsAnyIC_two M L T hV hnd hwfit hk h.door h.old

end ConLecheX86.F2.Compose.Bridge.MentAnyTwo
