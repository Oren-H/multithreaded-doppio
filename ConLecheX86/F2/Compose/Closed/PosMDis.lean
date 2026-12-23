import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Closed.PosM
import ConLecheX86.F2.Compose.Supply.CbPsPortsMDis
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.PosMDis

open ConLecheX86.F2.Compose.Closed.PosM

theorem pos_c3M
    (M : LMap)
    {Lb : Nat}
    (hM : M.Is Lb)
    (V : ConLecheX86.F2.Compose.Views) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata],
      (ConLecheX86.F2.Prove.F11.NestN.nestOccKR (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 48).Meets 0
        (Kraken.Labels.label! "ib_nest_occ") →
      (ConLecheX86.F2.Prove.F11.NestN.instLPK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 32).Meets 0
        (Kraken.Labels.label! "inst_lparams") →
      (ConLecheX86.F2.Prove.F11.Nest.nccKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 72).Meets 0
        (Kraken.Labels.label! "ib_nest_canon_crest") →
      (ConLecheX86.F2.Prove.F11.Nest.ncsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        (ConLecheX86.F2.Prove.F9.UcM.envLinkWholeM M V.WL) 4096).Meets 0 (Kraken.Labels.label! "ib_nest_ctors") →
      (ConLecheX86.F2.Prove.F11.openPisEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 128).Meets 0
        (Kraken.Labels.label! "ib_open_pis") →
      (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 128).Meets 0
        (Kraken.Labels.label! "ib_field_sorts") →
      ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL →
      ∀ (T : ConLecheX86.F2.Prove.F11.TierI), T = (ConLecheX86.F2.Compose.TierM.tierOfMR M V) →
      ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_positivity k →
      ∀ nd : Nat, 192 ≤ nd →
      (ConLecheX86.F2.Prove.F11.NestN.Nctx.posC T nd).Meets 0 (Kraken.Labels.label! "ib_check_positivity") :=
  ConLecheX86.F2.Compose.Closed.PosM.pos_c3M
    (M := M)
    (Lb := Lb)
    (hM := hM)
    (V := V)
    (pos_tierOfM := (by intro _ _ M V huni hroot hab nd h192; exact ConLecheX86.F2.Compose.Supply.CbPsPortsMDis.pos_tierOfM M V huni hroot hab nd h192))

end ConLecheX86.F2.Compose.Closed.PosMDis
