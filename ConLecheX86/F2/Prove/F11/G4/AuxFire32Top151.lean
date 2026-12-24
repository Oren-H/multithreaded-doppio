import ConLecheX86.F2.Prove.F11.G4.FireEntry32127
import ConLecheX86.F2.Prove.F11.G4.LevFire32293
import ConLecheX86.F2.Prove.F11.G4.AuxFire32Levpad14
import ConLecheX86.F2.Prove.F11.G4.AuxFire32Pin151
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.FireBase151
import ConLecheX86.F2.Prove.F11.G4.FireEntry151
import ConLecheX86.F2.Prove.F11.G4.FireLem151
import ConLecheX86.F2.Prove.F11.G4.FireLev151
import ConLecheX86.F2.Prove.F11.G4.FirePin151
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.RecsIC32283
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.G4.FireBase151Text

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G4.AuxFire32Top151
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4

open ConLecheX86.F2.Prove.F11.G4.AuxFire151
open_if_ns ConLecheX86.F2.Prove.F11.G4
open ConLecheX86.F2.Prove.F11.G4.AuxFire32151 (cuts32)

theorem fire32_meets_code [XHost] {k : Nat} (hk : XInfixAt code k) (T : TierI) (nd dR : Nat)
    (hnd : 48 + dR ≤ nd)
    (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hr : (ConLecheX86.F2.Prove.F11.Leaf.absRangeK T dR).Meets 0 (Kraken.Labels.label! "abs_range")) :
    (auxFireIC32 T fireFR32 nd).Meets 0 (Kraken.Labels.label! "ib_aux_rule_fire") := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts32 T nd y R ra t).runs_label
    (fun | .entry => FireEntry32127.r_entry32 T hk nd dR hnd ha y R ra t
         | .lev => LevFire32293.r_lev32 T hk nd (by omega) y R ra t
         | .levpad => AuxFire32Levpad14.r_levpad32 T hk nd (by omega) y R ra t
         | .pin xs σc xc φc => AuxFire32Pin151.r_pin32 T hk nd dR hnd hr y R ra t xs σc xc φc)
    .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk, rfl, rfl⟩ hmem

theorem ib_aux_rule_fire32_meets [XHost] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_aux_rule_fire k)
    (T : TierI) (nd dR : Nat) (hnd : 48 + dR ≤ nd)
    (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hr : (ConLecheX86.F2.Prove.F11.Leaf.absRangeK T dR).Meets 0 (Kraken.Labels.label! "abs_range")) :
    (auxFireIC32 T fireFR32 nd).Meets 0 (Kraken.Labels.label! "ib_aux_rule_fire") :=
  fire32_meets_code (code_eq_text ▸ hk) T nd dR hnd ha hr

end ConLecheX86.F2.Prove.F11.G4.AuxFire32Top151
