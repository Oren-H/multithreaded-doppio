import ConLecheX86.F2.Compose.Supply.CrDoorAt
import ConLecheX86.F2.Compose.Supply.BlockWalksText
import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Closed.AllLpM
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Bridge.KeptLbvM
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.F2.Compose.Bridge.LbvViewOf
import ConLecheX86.F2.Compose.Bridge.B14
import ConLecheX86.F2.Compose.Bridge.B15
import ConLecheX86.F2.Compose.Bridge.EnvFindKnot
import ConLecheX86.F2.Compose.CutTieC3
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.F9.F9ResolveM
import ConLecheX86.F2.Prove.F9.ResolveC
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tbl.CheckTables151
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F5.HasLooseBVarK
import ConLecheX86.F2.Prove.F5.HasLooseBVar2
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Env.EnvFindTable
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Compose.PlacedLpu
import ConLecheX86.Hand.Compose.PlacedLpu2
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Compose.TierF11R
import ConLecheX86.F2.Compose.Supply.LitFlagsAt
import ConLecheX86.F2.Prove.F11.Tbl.CheckTables151Text
import ConLecheX86.F2.Prove.Env.EnvFindTableText
import ConLecheX86.F2.Prove.F9.CrBin
import ConLecheX86.F2.Prove.F9.CrBridge
import ConLecheX86.F2.Prove.F5.HasLooseBVar2Text
import ConLecheX86.Hand.Compose.NamesFirstClosed

open Kraken.X64

set_option autoImplicit false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Closed.CheckTablesM

open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.CutTieC3 ConLecheX86.F2.Compose.Placed3

theorem ib_check_tables_closed_c3_fieldM {ro : Program} {V : ConLecheX86.F2.Compose.Views}
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL →
      ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_tables k → ∀ (nd : Nat), 96 ≤ nd →
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V),
      (ConLecheX86.F2.Prove.F11.Tbl.checkTablesC T nd).Meets 0 (Kraken.Labels.label! "ib_check_tables") := by
  intro _ _ T hV k hk nd h96 L
  have h32 : 32 ≤ nd := by omega
  obtain ⟨_, p_lp⟩ := HostOf.placed (ro := ro) (G9c1_all_lparams_defined_c3 ▸ inf3_all_lparams_defined)
  obtain ⟨_, p_cr⟩ := HostOf.placed (ro := ro) (G9c1_consts_resolve_c3 ▸ inf3_consts_resolve)
  obtain ⟨_, p_et⟩ := HostOf.placed (ro := ro) (G6a1_env_find_table_c3 ▸ inf3_env_find_table)
  obtain ⟨_, p_ef⟩ := HostOf.placed (ro := ro) (G6a1_env_find_c3 ▸ inf3_env_find)
  obtain ⟨_, p_hl⟩ := HostOf.placed (ro := ro) (F5B1_has_loose_bvar_c3 ▸ inf3_has_loose_bvar)
  obtain ⟨_, p_ww⟩ := HostOf.placed (ro := ro) (InstRev3_walk_wrap_c3 ▸ inf3_walk_wrap)
  have hlp : (ConLecheX86.F2.Prove.F9.Resolve.allLPDN T nd).Meets 0
      (Kraken.Labels.label! "all_lparams_defined") :=
    ConLecheX86.F2.Compose.Closed.OfM.all_lparams_defined_closedM (code := ConLecheX86.Text.Version37.code)
      (ro := ro) (InstRev3_walk_wrap_c3 ▸ inf3_walk_wrap) ConLecheX86.Hand.Compose.PlacedLpu.inf3_lpu ConLecheX86.Hand.Compose.PlacedLpu2.inf3_lpu2 T M nd h96 V.WL hV p_lp
      (ConLecheX86.Hand.Compose.NamesFirstClosed.names_first_at (ro := ro))
  have hcr : (ConLecheX86.F2.Prove.F9.Resolve.constsResolveDC T nd).Meets 0
      (Kraken.Labels.label! "consts_resolve") :=
    (ConLecheX86.F2.Compose.Supply.crDoor_at ro).knot M V.WL T hV (by omega)
  have Lb : ConLecheX86.F2.Prove.F5.HasLooseBVar.LbvView T.V :=
    cast (congrArg ConLecheX86.F2.Prove.F5.HasLooseBVar.LbvView hV.symm)
      (ConLecheX86.F2.Compose.Bridge.Kept.lbvViewOf (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL)
        (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptLbvM M V.WL))
  exact ConLecheX86.F2.Prove.F11.Tbl.CheckTables151.ib_check_tables_meets T hk nd
    (ConLecheX86.F2.Compose.Bridge.B14.allLPK_of_allLPDN hlp)
    (ConLecheX86.F2.Compose.Bridge.B15.constsResolveK_of_constsResolveDC hcr (Nat.le_refl nd))
    (ConLecheX86.F2.Prove.F5.HasLooseBVar.hlbInKV_of_readC Lb
      (ConLecheX86.F2.Prove.F5.HLB.has_loose_bvar_in_meets p_hl (ConLecheX86.F2.Prove.F5.HLB.goMC_meets p_hl)))
    (ConLecheX86.F2.Compose.Bridge.EnvFindKnot.tblEnvFindK_of_envFindC T L nd
      (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets p_ef))
    (ConLecheX86.F2.Compose.Bridge.EnvFindKnot.tblEnvFindTableK_of_envFindTableC T L nd
      (ConLecheX86.F2.Prove.Env.FindTable.env_find_table_meets p_et))

/-- **The tail's `h_tab` at the map**. -/
theorem h_tab_atM {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    ∀ nT : Nat, 96 ≤ nT →
      (ConLecheX86.F2.Prove.F11.Tbl.checkTablesC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nT).Meets 0
        (Kraken.Labels.label! "ib_check_tables") := by
  intro nT h96
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) (F11Tbl1_ib_check_tables_c3 ▸ inf3_ib_check_tables)
  exact ib_check_tables_closed_c3_fieldM (ro := ro) (V := V) M (ConLecheX86.F2.Compose.TierM.tierOfMR M V) rfl
    hk nT h96 (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))

end ConLecheX86.F2.Compose.Closed.CheckTablesM
