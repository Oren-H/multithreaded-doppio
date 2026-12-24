import ConLecheX86.F2.Compose.Bridge.FvarTwo
import ConLecheX86.F2.Compose.Supply.OldForms
import ConLecheX86.F2.Prove.F11.G0.FvarRangeText
import ConLecheX86.F2.Prove.Walk.TwoWaysAt

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model.Ind (IndCtx)
open ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge.FvarTwo

variable [XHost]

structure FvarDoor (σ : Type) [IndCtx σ] : Prop where
  test : ∃ k, XInfixAt (ConLecheX86.F2.Prove.Walk.testP "ib_fvar_range" "ib_fvar_range_b" "ib_fvar_range__door") k
  door : ConLecheX86.F2.Prove.Walk.Whole.MeetsW (G0.fvarRangeC σ) G0.FvarRange.FvarDoor 0 (Kraken.Labels.label! "ib_fvar_range__door")
  old : (G0.fvarRangeBC σ).Meets 0 (Kraken.Labels.label! "ib_fvar_range_b")

theorem fvarDoor_of [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] {σ : Type} [IndCtx σ] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_fvar_range k) : FvarDoor σ := by
  have hk' : XInfixAt G0.FvarRangeCode.code k := by rw [G0.FvarRangeCode.code_eq_text]; exact hk
  exact ⟨⟨k, ConLecheX86.F2.Prove.Walk.test_infix rfl hk'⟩,
    G0.FvarRange.ib_fvar_range_met hk ConLecheX86.F2.Compose.Supply.ZeroWords.bw_ok ConLecheX86.F2.Compose.Supply.ZeroWords.look_ok, ConLecheX86.F2.Compose.Supply.ZeroWords.fvarRange_b⟩

variable (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
  (T : TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd : Nat} (hnd : 112 ≤ nd) (h : @FvarDoor _ ConLecheX86.Model.RState T.I)
include hV hnd h

theorem fvarRangeK_of_door : (ConLecheX86.F2.Prove.F11.fvarRangeK T nd).Meets 0 (Kraken.Labels.label! "ib_fvar_range") := by
  letI := T.I
  obtain ⟨_, hk⟩ := h.test
  exact fvarRangeK_two M L T hV hnd hk h.door h.old

theorem fvarRangeIC_of_door : (ConLecheX86.F2.Prove.F11.G4.fvarRangeIC T nd).Meets 0 (Kraken.Labels.label! "ib_fvar_range") := by
  letI := T.I
  obtain ⟨_, hk⟩ := h.test
  exact fvarRangeIC_two M L T hV hnd hk h.door h.old

end ConLecheX86.F2.Compose.Bridge.FvarTwo
