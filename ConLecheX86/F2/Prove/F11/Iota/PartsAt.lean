import ConLecheX86.F2.Prove.F11.Iota.PartsAtNone
import ConLecheX86.F2.Prove.F11.Iota.PartsAtBv
import ConLecheX86.F2.Prove.F11.Iota.PartsAtNbv
import ConLecheX86.F2.Prove.F11.Iota.PartsAtPd
import ConLecheX86.F2.Prove.F11.Iota.PartsAtDd
import ConLecheX86.F2.Prove.F11.Iota.PartsAtPcp198
import ConLecheX86.F2.Prove.F11.Iota.PartsAtNlp
import ConLecheX86.F2.Prove.F11.Iota.PartsAtLv
import ConLecheX86.F2.Prove.F11.Iota.PartsAtEntry
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F10.B3Read
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Lemmas
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFormerTy
import ConLecheX86.F2.Prove.F11.G4T.Common
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsAtCode
import ConLecheX86.F2.Prove.F11.Iota.PartsAtCuts
import ConLecheX86.F2.Prove.F11.Iota.PartsAtDdLemmas
import ConLecheX86.F2.Prove.F11.Iota.PartsAtForms
import ConLecheX86.F2.Prove.F11.Iota.PartsAtModel
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevels
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsCode
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.ProjLit
import ConLecheX86.F2.Prove.F7.ReduceProjC
import ConLecheX86.F2.Prove.F9.LpCuts
import ConLecheX86.F2.Prove.F9.LpShape
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.PA
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PA

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)
open ConLecheX86.F2.Prove.F11.Iota.IotaPartsAtB (code)

variable [XHost] (T : TierI) (L : EnvLink T.V)

/-- **The regions give the contract**, each region given the call's arguments. -/
theorem meets_of_regionsA (nd : Nat)
    (hR : ∀ (a : IArgs T PA) (R : SepProp) (ra : Int64) (t : MachineData), (iotaPartsAtLL T L nd).args a t →
      ∀ c : Cut T, (cuts T L nd a R ra t).Region ((iotaPartsAtLL T L nd).Outcome 0 a R ra t) c) :
    (iotaPartsAtLL T L nd).Meets 0 (Kraken.Labels.label! "ib_iota_parts_at") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T L nd x R ra t).runs_label (hR x R ra t hargs) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **The assembly**: the regions `entry`, `none`, `bv`, `nbv`, `pd`, `dd`, `pcp`, `nlp`, `lv` proved here; `plp`
given. -/
theorem meets_of_nine {k : Nat} (hk : XInfixAt code k) (nd n0 n1 n3 n4 n5 n6 n7 n8 : Nat) (h0 : 112 + n0 ≤ nd)
    (h1 : 112 + n1 ≤ nd) (h3 : 112 + n3 ≤ nd) (h4 : 112 + n4 ≤ nd) (h5 : 112 + n5 ≤ nd) (h6 : 112 + n6 ≤ nd) (h7 : 112 + n7 ≤ nd)
    (h8 : 112 + n8 ≤ nd)
    (hal : (allocKW T n0).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hll : (mkLListXK T L n1).Meets 0 (Kraken.Labels.label! "st_mk_llist"))
    (hbv : (mkBVarK T n3).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (hilp : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L n4).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hsp : (stripPisKW T n5).Meets 0 (Kraken.Labels.label! "ib_strip_pis"))
    (hil : (instLiftXK T L n6).Meets 0 (Kraken.Labels.label! "inst_lift"))
    (hsl : (spineLenK T n7).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (ConLecheX86.F2.Prove.F11.G2.spineFillG T n8).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hPlp : ∀ (a : IArgs T PA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (us : List Handle)
      (A : BitVec 64), (cuts T L nd a R ra t).Region ((iotaPartsAtLL T L nd).Outcome 0 a R ra t) (.plp g us A)) :
    (iotaPartsAtLL T L nd).Meets 0 (Kraken.Labels.label! "ib_iota_parts_at") := by
  refine meets_of_regionsA T L nd fun a R ra t hargs c => ?_
  obtain ⟨-, -, -, hpos⟩ := id hargs
  cases c with
  | entry => exact r_entry T L hk nd n0 n1 h0 h1 hal hll a R ra t
  | plp g us A => exact hPlp a R ra t g us A
  | lv g lvls => exact r_lv T L hk nd n0 h0 hal a R ra t g lvls
  | nbv g lvls => exact r_nbv T L hk nd n0 h0 hal a R ra t g lvls
  | bv g lvls bvs => exact r_bv T L hk nd n3 h3 hbv a R ra t g lvls bvs
  | pcp g lvls pins i A => exact r_pcp T L hk nd (by omega) a R ra t g lvls pins i A
  | pd g lvls params => exact r_pd T L hk nd (by omega) a R ra t g lvls params
  | nlp g lvls params vs =>
    exact r_nlp T L hk nd n0 n4 n5 n6 n7 n8 h0 h4 h5 h6 h7 h8 hal hilp hsp hil hsl hsf a R ra t g lvls params vs
  | dd g lvls params pd fd args => exact r_dd T L hk nd (by omega) a hpos R ra t g lvls params pd fd args
  | none g => exact r_none T L hk nd (by omega) a R ra t g

/-- **`ib_iota_parts_at` meets `iotaPartsAtL`** in the final theorem's form (the pinned text placed, the nine callees
in their call forms), the region still to land (`plp`) given at the theorem's `nd`. -/
theorem ib_iota_parts_at_meets_of {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_iota_parts_at k)
    (n0 n3 n1 n2 n4 n5 n6 n7 n8 : Nat)
    (hal : (allocKW T n0).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hll : (mkLListXK T L n1).Meets 0 (Kraken.Labels.label! "st_mk_llist"))
    (hbv : (mkBVarK T n3).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (hilp : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L n4).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hsp : (stripPisKW T n5).Meets 0 (Kraken.Labels.label! "ib_strip_pis"))
    (hil : (instLiftXK T L n6).Meets 0 (Kraken.Labels.label! "inst_lift"))
    (hsl : (spineLenK T n7).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (ConLecheX86.F2.Prove.F11.G2.spineFillG T n8).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hPlp : ∀ (a : IArgs T PA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (us : List Handle)
      (A : BitVec 64),
      (cuts T L (112 + max n0 (max n1 (max n2 (max n3 (max n4 (max n5 (max n6 (max n7 n8)))))))) a R ra t).Region
        ((iotaPartsAtLL T L (112 + max n0 (max n1 (max n2 (max n3 (max n4 (max n5 (max n6 (max n7 n8)))))))))
          |>.Outcome 0 a R ra t) (.plp g us A)) :
    (iotaPartsAtL T L (112 + max n0 (max n1 (max n2 (max n3 (max n4 (max n5 (max n6 (max n7 n8))))))))).Meets 0
      (Kraken.Labels.label! "ib_iota_parts_at") :=
  meets_of_nine T L (F2.Prove.F11.Iota.IotaPartsAtB.code_eq_text ▸ hk) _ n0 n1 n3 n4 n5 n6 n7 n8
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hal hll hbv hilp hsp hil hsl hsf hPlp

end ConLecheX86.F2.Prove.F11.Iota.PA
