import ConLecheX86Text.Version26
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Closed.ib_alloc
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.G4.P1Spec

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed

theorem ib_gen_binders_closed
    (ib_gen_binders_meets : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_pieces k →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      (ConLecheX86.F2.Prove.F11.G4.P1.bindC T).Meets 0 (Kraken.Labels.label! "ib_gen_binders"))
    [XHost] {code ro : Program} [HostOf code ro]
    (P_ib_alloc : ConLecheX86.Text.F2.fn.ib_alloc <:+: code) :
    ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_pieces k →
      (ConLecheX86.F2.Prove.F11.G4.P1.bindC T).Meets 0 (Kraken.Labels.label! "ib_gen_binders") := by
  obtain ⟨k_ib_alloc, h_ib_alloc⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_alloc
  intro T k hk
  exact ib_gen_binders_meets T hk (ib_alloc_closed h_ib_alloc)

theorem ib_gen_binders_closed_c3
    (ib_gen_binders_meets : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_pieces k →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      (ConLecheX86.F2.Prove.F11.G4.P1.bindC T).Meets 0 (Kraken.Labels.label! "ib_gen_binders"))
    {ro : Program} :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ro] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_pieces k →
      (ConLecheX86.F2.Prove.F11.G4.P1.bindC T).Meets 0 (Kraken.Labels.label! "ib_gen_binders") := by
  intro _ _ T k hk
  exact ib_gen_binders_closed ib_gen_binders_meets (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_ib_alloc T hk

end ConLecheX86.F2.Compose.Closed
