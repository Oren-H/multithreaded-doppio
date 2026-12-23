import ConLecheX86.F2.Prove.F11.Iota.PartsOfEntry
import ConLecheX86.F2.Prove.F11.Iota.PartsOfNone
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsOfForms
import ConLecheX86.F2.Prove.F11.KCallees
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
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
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
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Iota.PartsOfEntry
import ConLecheX86.Prove.F11.Iota.PartsOfNone

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.PartsOf
open_if_ns ConLecheX86.Prove.F11.Iota.PartsOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PartsOf

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Iota

variable [XHost] (T : TierI)

/-- The code meets `iotaPartsOfC T nd` once the two loop heads' regions hold. -/
theorem meets_of_loops {k : Nat} (hk : XInfixAt PartsOfT.code k) (nd : Nat)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsp : (@ConLecheX86.F2.Prove.F11.G0.stripPisC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis"))
    (hfd : ∀ (a : IArgs T PO) (R : SepProp) (ra : Int64) (t : MachineData) (tys : List Handle) (inner : Handle)
      (j : Nat) (out : List Handle) (σj : RState) (xj : KImg T.V) (φj : Nat),
      (cuts2 T nd a R ra t).Region ((iotaPartsOfC T nd).Outcome 0 a R ra t) (.fd tys inner j out σj xj φj))
    (hidx : ∀ (a : IArgs T PO) (R : SepProp) (ra : Int64) (t : MachineData) (tys : List Handle) (inner : Handle)
      (fds : List Handle) (tt : Nat × Handle) (args : List Handle) (kk : Nat) (outI : List Handle) (σk : RState)
      (xk : KImg T.V) (φk : Nat),
      (cuts2 T nd a R ra t).Region ((iotaPartsOfC T nd).Outcome 0 a R ra t)
        (.idx tys inner fds tt args kk outI σk xk φk)) :
    (iotaPartsOfC T nd).Meets 0 (Kraken.Labels.label! "ib_iota_parts_of") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal16, hdf, _⟩ := hcall
  exact (cuts2 T nd x R ra t).runs_label
    (fun
      | .entry => r_entry T hk nd hal hsp x R ra t
      | .none => r_none T hk nd x R ra t
      | .fd tys inner j out σj xj φj => hfd x R ra t tys inner j out σj xj φj
      | .idx tys inner fds tt args kk outI σk xk φk => hidx x R ra t tys inner fds tt args kk outI σk xk φk)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal16, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.Iota.PartsOf
