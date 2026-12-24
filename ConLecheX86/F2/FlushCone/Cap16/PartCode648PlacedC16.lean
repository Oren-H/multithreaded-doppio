import ConLecheX86Text.Version29
import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86.F2.Flush.Placed
import ConLecheX86.Compose.HostOf
import ConLecheX86.Check.Final
import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2Text

open Kraken.X64

namespace ConLecheX86.F2.Prove.Cap16.Code648PlacedC16

open X86WP ConLecheX86.Check.Final

theorem code_eq_c16 : ConLecheX86.F2.Prove.Cap16.Code.code = ConLecheX86.Text.Version29.fn.cap_promote :=
  ConLecheX86.F2.Prove.Cap16.Code.code_eq_text

theorem file_placed {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ro] :
    ∃ k, XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code k := by
  obtain ⟨k, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Flush.Placed.inf_cap_promote
  exact ⟨k, by rw [code_eq_c16]; exact hk⟩

open ConLecheX86.F2.Prove.Cap16 in
theorem placed8 {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ro] :
    (∃ k, XInfixAt Code.code_cap_promote k) ∧ (∃ k, XInfixAt Code.code_cap_promote_go k) ∧
    (∃ k, XInfixAt Code.code_cap_promote_kid k) ∧ (∃ k, XInfixAt Code.code_cap_promote_field k) ∧
    (∃ k, XInfixAt Code.code_cap_promote_list k) ∧ (∃ k, XInfixAt Code.code_cap_promote_rules k) ∧
    (∃ k, XInfixAt Code.code_cap_promote_fire k) ∧ (∃ k, XInfixAt Code.code_cap_promote_proj k) := by
  obtain ⟨k, hk⟩ := file_placed (ro := ro)
  unfold Code.code at hk
  have h7 := xinfix_append_left hk
  have h6 := xinfix_append_left h7
  have h5 := xinfix_append_left h6
  have h4 := xinfix_append_left h5
  have h3 := xinfix_append_left h4
  have h2 := xinfix_append_left h3
  exact ⟨⟨_, xinfix_append_left h2⟩, ⟨_, xinfix_append_right hk⟩, ⟨_, xinfix_append_right h3⟩,
    ⟨_, xinfix_append_right h2⟩, ⟨_, xinfix_append_right h4⟩, ⟨_, xinfix_append_right h5⟩,
    ⟨_, xinfix_append_right h6⟩, ⟨_, xinfix_append_right h7⟩⟩

end ConLecheX86.F2.Prove.Cap16.Code648PlacedC16
