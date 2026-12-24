import ConLecheX86Text.Version26
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Closed.FormerShapeC3
import ConLecheX86.F2.Compose.Closed.ib_alloc
import ConLecheX86.F2.Compose.Bridge.Alloc
import ConLecheX86.F2.Compose.Bridge.FormerShape
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.Prove.F11.Iota.FlagsAtForms

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Prove.F11.Leaf

namespace ConLecheX86.F2.Compose.Closed.CapsC3

theorem ib_caps_at_c3
    (ib_caps_at_closed_c3 : ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version26.code ro]
      (T : ConLecheX86.F2.Prove.F11.TierI) (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat),
      (ConLecheX86.F2.Prove.F11.G2.formerShapeG T nd).Meets 0 (Kraken.Labels.label! "ib_former_shape") →
      (ConLecheX86.F2.Prove.F11.G2.allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc") →
      (ConLecheX86.F2.Prove.F11.G2.flagsAtG T FA nd).Meets 0 (Kraken.Labels.label! "ib_flags_at") →
      (ConLecheX86.F2.Prove.F11.G2.capsC T FA nd).Meets 0 (Kraken.Labels.label! "ib_caps_at"))
    (ib_flags_at_closed : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_flags_at k → ∀ (nd : Nat),
      (ConLecheX86.F2.Prove.F11.G2.flagsAtG T ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0
        (Kraken.Labels.label! "ib_flags_at")) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
      (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat), 16 ≤ nd →
      (ConLecheX86.F2.Prove.F11.G2.capsC T ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0
        (Kraken.Labels.label! "ib_caps_at") := by
  intro _ _ T nd hnd
  obtain ⟨k_al, h_al⟩ := HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_ib_alloc
  obtain ⟨k_fl, h_fl⟩ := HostOf.placed
    (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_ib_flags_at
  have hfs := ConLecheX86.F2.Compose.Closed.FormerShapeC3.formerShapeC_closed_c3
    (ro := ConLecheX86.Text.Version26.rodata) T
  exact ib_caps_at_closed_c3 (ro := ConLecheX86.Text.Version26.rodata) T
    ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd
    (ConLecheX86.F2.Compose.Bridge.formerShapeG_of_formerShapeC T hnd hfs)
    (ConLecheX86.F2.Compose.Bridge.allocIC_of_ibAllocC T nd
      (ConLecheX86.F2.Compose.Closed.ib_alloc_closed h_al))
    (ib_flags_at_closed T h_fl nd)

end ConLecheX86.F2.Compose.Closed.CapsC3
