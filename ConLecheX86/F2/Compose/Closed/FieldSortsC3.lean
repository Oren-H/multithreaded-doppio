import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.BridgeF4
import ConLecheX86.F2.Compose.Bridge.B11Gen
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Compose.Bridge.MakerK
import ConLecheX86.F2.Prove.View.Laws.LKeep
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq
import ConLecheX86.F2.Compose.Placed3.New

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F11 (TierI)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.Placed3

namespace ConLecheX86.F2.Compose.Closed.FieldSortsC3

theorem leq_wTg_c3 {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version14.code ro]
    (lvl_leq_closed : ∀ {code ro : Program} [ConLecheX86.Compose.HostOf code ro],
      ConLecheX86.Text.F2.fn.lvl_simplify <:+: code → ConLecheX86.Text.Version14.fn.lvl_subst_m <:+: code →
      ConLecheX86.Text.Version14.fn.st_mk_lzero <:+: code → ConLecheX86.Text.Version14.fn.st_mk_lsucc <:+: code →
      ConLecheX86.Text.Version14.fn.st_mk_lmax <:+: code → ConLecheX86.Text.Version14.fn.st_mk_limax <:+: code →
      ConLecheX86.Text.Version14.fn.st_gen_fix <:+: code →
      ∀ {T : Tables2} (_G : ConLecheX86.F2.Compose.Bridge.B11.GenPart T)
        (_hkeep : ConLecheX86.F2.Prove.Lvl.LvlC.LKeep T) {k : Nat}
        (_hk : XInfixAt ConLecheX86.F2.Prove.Lvl.Leq.leqText k),
        (ConLecheX86.F2.Prove.Lvl.LvlC.leqC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT T)).Meets 0 (Kraken.Labels.label! "lvl_leq"))
    (vi0 : StoreTImg) :
    (ConLecheX86.F2.Prove.Lvl.LvlC.leqC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT (ConLecheX86.F2.Compose.Bridge.wTg vi0))).Meets 0
      (Kraken.Labels.label! "lvl_leq") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) inf3t_Lvl1_lvl_leq
  exact lvl_leq_closed (ro := ro)
    inf3t_Lvl1_lvl_simplify inf3_lvl_subst_m inf3t_Pa1_st_mk_lzero inf3t_Pa1_st_mk_lsucc
    inf3t_Pa1_st_mk_lmax inf3t_Pa1_st_mk_limax inf3t_F2GenD10_st_gen_fix
    (ConLecheX86.F2.Compose.Bridge.genPartG vi0)
    (fun hwf hl h => ⟨ConLecheX86.F2.Prove.View.lkeep_storeT hwf hl h.1, h.2⟩)
    hk

end ConLecheX86.F2.Compose.Closed.FieldSortsC3
