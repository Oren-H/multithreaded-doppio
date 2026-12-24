import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.F11.LargeElim
import ConLecheX86.F2.Prove.F11.G0.FormerShape
import ConLecheX86.F2.Prove.Lvl.ZeronessMeets
import ConLecheX86.F2.Prove.F11.Iota.LvlEq
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.Lvl.EquivC
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.F11.Nest.InstTypeBase
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Store.Link2WF2
import ConLecheX86.M1.LinkInternAux
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.Compose.Bridge.RfvK
import ConLecheX86.F2.Prove.F11.Leaf.FieldSorts
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck
import ConLecheX86.F2.Prove.F7.KnotRefine
import ConLecheX86.F2.Compose.BridgeF4
import ConLecheX86.F2.Prove.F11.NestN.PosFinal47
import ConLecheX86Text.F2
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheckText
import ConLecheX86.F2.Prove.F11.Leaf.FieldSortsText
import ConLecheX86.F2.Prove.F11.Iota.LvlEqText
import ConLecheX86.F2.Prove.F11.LargeElimText
import ConLecheX86.F2.Prove.F11.G0.FormerShapeText
import ConLecheX86.F2.Prove.Lvl.ZeronessMeetsText

open Kraken.X64

namespace ConLecheX86.F2.Compose.F11Edges.Part208

open X86WP (XHost XInfixAt)
open ConLecheX86.Model.Ind

variable [XHost]

section Bridges

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7 (KView KArgs rmC)

end Bridges

theorem edge_ib_check_positivity__lvl_equiv
    (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_positivity k)
    (n0 n1 n2 n3 : Nat) (hn1 : n1 + 64 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hn2 : n2 + 64 ≤ ConLecheX86.Prove.F7.cStackSlack) (h48 : 48 ≤ n2)
    (huni : (ConLecheX86.F2.Prove.F11.NestN.uniKC T).Meets 0
      (Kraken.Labels.label! "ib_nest_uniform"))
    (hal : (ConLecheX86.F2.Prove.F11.G2.allocIC T n0).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hroot : (ConLecheX86.F2.Prove.F11.NestN.rootC T).Meets 0
      (Kraken.Labels.label! "ib_nest_root"))
    (hz : (ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK T n1).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (heq : (ConLecheX86.F2.Prove.Lvl.Equiv.equivK T.V ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "lvl_equiv"))
    (hab : (ConLecheX86.F2.Prove.F11.G2.absKC T n3).Meets 0
      (Kraken.Labels.label! "ib_abs_ctor_sorts")) :
    (ConLecheX86.F2.Prove.F11.NestN.Nctx.posC T (max n0 (max n1 (max n2 (64 + n3))))).Meets 0
      (Kraken.Labels.label! "ib_check_positivity") :=
  ConLecheX86.F2.Prove.F11.NestN.Nctx.ib_check_positivity_meets T hk n0 n1 n2 n3 hn1 hn2
    huni hal hroot hz (ConLecheX86.F2.Compose.Bridge.lvlEquivK_of_equivK T h48 heq) hab

/-! ## `ib_nest_inst_type → lvl_equiv` at the tier form -/

/-! ## `ib_field_sorts`: both level edges at the tier form -/

end ConLecheX86.F2.Compose.F11Edges.Part208
