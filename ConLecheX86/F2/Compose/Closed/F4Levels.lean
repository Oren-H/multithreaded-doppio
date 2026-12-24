import ConLecheX86Text.Version26
import ConLecheX86.F2.Compose.F11Edges.Part208
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq

open Kraken.X64

namespace ConLecheX86.F2.Compose.Closed.F4Levels

open X86WP (XHost XInfixAt)
open ConLecheX86.Model.Ind
open ConLecheX86.F2.Compose.F11Edges.Part208

variable [XHost]

theorem ib_check_positivity_closed_of (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_positivity k)
    (n0 n1 n2 n3 : Nat) (hn1 : n1 + 64 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hn2 : n2 + 64 ≤ ConLecheX86.Prove.F7.cStackSlack) (h48 : 48 ≤ n2)
    (huni : (ConLecheX86.F2.Prove.F11.NestN.uniKC T).Meets 0 (Kraken.Labels.label! "ib_nest_uniform"))
    (hal : (ConLecheX86.F2.Prove.F11.G2.allocIC T n0).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hroot : (ConLecheX86.F2.Prove.F11.NestN.rootC T).Meets 0 (Kraken.Labels.label! "ib_nest_root"))
    (hz : (ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK T n1).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (heq : (ConLecheX86.F2.Prove.Lvl.Equiv.equivK T.V ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "lvl_equiv"))
    (hab : (ConLecheX86.F2.Prove.F11.G2.absKC T n3).Meets 0 (Kraken.Labels.label! "ib_abs_ctor_sorts")) :
    (ConLecheX86.F2.Prove.F11.NestN.Nctx.posC T (max n0 (max n1 (max n2 (64 + n3))))).Meets 0
      (Kraken.Labels.label! "ib_check_positivity") :=
  edge_ib_check_positivity__lvl_equiv T hk n0 n1 n2 n3 hn1 hn2 h48 huni hal hroot hz heq hab

theorem ib_field_sorts_closed_of (T : ConLecheX86.F2.Prove.F11.TierI) (Lw : ConLecheX86.F2.Compose.Bridge.LvlLaws T) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_field_sorts k)
    (c nd : Nat) (hnd : 80 + c ≤ nd) (h48 : 48 ≤ c)
    (hin : (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
      (Kraken.Labels.label! "infer"))
    (hes : (ConLecheX86.F2.Prove.F11.ensureSortKC T c).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hleq : ∀ vi0 : T.V.T.Img,
      (ConLecheX86.F2.Prove.Lvl.LvlC.leqC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT (ConLecheX86.F2.Compose.Bridge.tgT T vi0))).Meets 0 (Kraken.Labels.label! "lvl_leq"))
    (hlz : (ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK T c).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (heq : (ConLecheX86.F2.Prove.Lvl.Equiv.equivK T.V ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "lvl_equiv"))
    (hlh : (ConLecheX86.F2.Prove.F11.Leaf.lpsHasK T c).Meets 0 (Kraken.Labels.label! "lps_has")) :
    (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG T nd).Meets 0 (Kraken.Labels.label! "ib_field_sorts") :=
  ConLecheX86.F2.Prove.F11.Leaf.FieldSorts.ib_field_sorts_meets T hk c nd hnd hin hes
    (ConLecheX86.F2.Compose.Bridge.lvlLeqK_of_leqC T Lw (by omega) hleq) hlz (ConLecheX86.F2.Compose.Bridge.lvlEquivK_of_equivK T h48 heq) hlh

end ConLecheX86.F2.Compose.Closed.F4Levels
