import ConLecheX86Text.Version26
import ConLecheX86.F2.Compose.Closed.ib_gen_binders
import ConLecheX86.F2.Prove.F11.G4.P1Binders
import ConLecheX86.F2.Prove.F11.G4.P1BindersText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.ib_gen_bindersDis

theorem binders_meets : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_pieces k →
    ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
    (ConLecheX86.F2.Prove.F11.G4.P1.bindC T).Meets 0 (Kraken.Labels.label! "ib_gen_binders") := by
  intro _ T k hk hal
  exact ConLecheX86.F2.Prove.F11.G4.P1.ib_gen_binders_meets T hk hal

theorem ib_gen_binders_closed_c3 {ro : Program} :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ro] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_pieces k →
      (ConLecheX86.F2.Prove.F11.G4.P1.bindC T).Meets 0 (Kraken.Labels.label! "ib_gen_binders") :=
  ConLecheX86.F2.Compose.Closed.ib_gen_binders_closed_c3 binders_meets (ro := ro)

end ConLecheX86.F2.Compose.Closed.ib_gen_bindersDis
