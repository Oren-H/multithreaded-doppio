import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.Compose.Supply.Part227
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Placed3.Labels6
import ConLecheX86.F2.Compose.Placed3.Labels12
import ConLecheX86.F2.Compose.CutTieC3
import ConLecheX86.F2.Compose.CutTieC3C2
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.F11.G4.FireBase151
import ConLecheX86.F2.Prove.F11.G4.FireEntry151
import ConLecheX86.F2.Prove.F11.G4.FireLev151
import ConLecheX86.F2.Prove.F11.G4.FirePin151

open Kraken.X64

namespace ConLecheX86.F2.Compose.Closed.StepC3

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

variable [XHost]
  [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]

/-! ## The placements of the cut, in the shape the suppliers ask for -/

/-- `inst_rev_m`'s text, placed. -/
theorem p_inst_rev_m :
    ConLecheX86.Compose.Supply.Part227.PlacedH ConLecheX86.Text.Version37.fn.inst_rev_m :=
  ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    (F2.Compose.CutTieC3.F5B1_inst_rev_m_c3 ▸ F2.Compose.Placed3.inf3_inst_rev_m)

theorem p_st_mk_app : ConLecheX86.Compose.Supply.Part227.PlacedH ConLecheX86.Text.Version37.fn.st_mk_app :=
  ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    (F2.Compose.CutTieC3.InstRev3_st_mk_app_c3 ▸ F2.Compose.Placed3.inf3_st_mk_app)

theorem p_st_mk_lam : ConLecheX86.Compose.Supply.Part227.PlacedH ConLecheX86.Text.Version37.fn.st_mk_lam :=
  ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    (F2.Compose.CutTieC3.InstRev3_st_mk_lam_c3 ▸ F2.Compose.Placed3.inf3_st_mk_lam)

theorem p_st_mk_pi : ConLecheX86.Compose.Supply.Part227.PlacedH ConLecheX86.Text.Version37.fn.st_mk_pi :=
  ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    (F2.Compose.CutTieC3.InstRev3_st_mk_pi_c3 ▸ F2.Compose.Placed3.inf3_st_mk_pi)

theorem p_st_mk_bvar : ConLecheX86.Compose.Supply.Part227.PlacedH ConLecheX86.Text.Version37.fn.st_mk_bvar :=
  ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    (F2.Compose.CutTieC3.InstRev3_st_mk_bvar_c3 ▸ F2.Compose.Placed3.inf3_st_mk_bvar)

theorem p_st_mk_let : ConLecheX86.Compose.Supply.Part227.PlacedH ConLecheX86.Text.Version37.fn.st_mk_let :=
  ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    (F2.Compose.CutTieC3.InstRev3_st_mk_let_c3 ▸ F2.Compose.Placed3.inf3_st_mk_let)

theorem p_st_mk_proj : ConLecheX86.Compose.Supply.Part227.PlacedH ConLecheX86.Text.Version37.fn.st_mk_proj :=
  ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    (F2.Compose.CutTieC3.InstRev3_st_mk_proj_c3 ▸ F2.Compose.Placed3.inf3_st_mk_proj)

theorem p_walk_wrap : ConLecheX86.Compose.Supply.Part227.PlacedH ConLecheX86.Text.F2.fn.walk_wrap :=
  ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    (F2.Compose.CutTieC3.InstRev3_walk_wrap_c3 ▸ F2.Compose.Placed3.inf3_walk_wrap)

/-! ## The three functions (here: `ib_aux_rule_fire`; the other two wait, module doc) -/

end ConLecheX86.F2.Compose.Closed.StepC3
