import ConLecheX86.F2.Compose.Closed.F4Levels
import ConLecheX86.F2.Prove.F11.NestN.PosRoom182

open Kraken.X64

namespace ConLecheX86.F2.Compose.Closed.PartPos

open X86WP (XHost XInfixAt)

variable [XHost]

theorem ib_check_positivity_field_of (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_positivity k)
    (huni : (ConLecheX86.F2.Prove.F11.NestN.uniKC T).Meets 0 (Kraken.Labels.label! "ib_nest_uniform"))
    (hal : (ConLecheX86.F2.Prove.F11.G2.allocIC T 0).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hroot : (ConLecheX86.F2.Prove.F11.NestN.rootC T).Meets 0 (Kraken.Labels.label! "ib_nest_root"))
    (hz : (ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK T 0).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (heq : (ConLecheX86.F2.Prove.Lvl.Equiv.equivK T.V ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "lvl_equiv"))
    (hab : (ConLecheX86.F2.Prove.F11.G2.absKC T 128).Meets 0 (Kraken.Labels.label! "ib_abs_ctor_sorts"))
    (nd : Nat) (h192 : 192 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.NestN.Nctx.posC T nd).Meets 0
      (Kraken.Labels.label! "ib_check_positivity") := by
  have hjoin : (max 0 (max 0 (max 48 (64 + 128))) : Nat) = 192 := by decide
  have h : (ConLecheX86.F2.Prove.F11.NestN.Nctx.posC T (max 0 (max 0 (max 48 (64 + 128))))).Meets 0
      (Kraken.Labels.label! "ib_check_positivity") :=
    ConLecheX86.F2.Compose.Closed.F4Levels.ib_check_positivity_closed_of T hk 0 0 48 128
      (by simp only [ConLecheX86.Prove.F7.cStackSlack]; omega)
      (by simp only [ConLecheX86.Prove.F7.cStackSlack]; omega)
      (by omega) huni hal hroot hz heq hab
  rw [hjoin] at h
  exact ConLecheX86.F2.Prove.F11.NestN.Nctx.posC_mono_need T h192 h

end ConLecheX86.F2.Compose.Closed.PartPos
