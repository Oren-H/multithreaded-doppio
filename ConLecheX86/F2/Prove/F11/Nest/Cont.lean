import ConLecheX86.F2.Prove.F11.Nest.ContCuts
import ConLecheX86.F2.Prove.F11.Nest.ContOccBridge
import ConLecheX86.F2.Prove.F11.Nest.ContREntry
import ConLecheX86.F2.Prove.F11.Nest.ContRIdx
import ConLecheX86.F2.Prove.F11.Nest.ContRQuot
import ConLecheX86.F2.Prove.F11.Nest.ContRPc
import ConLecheX86.F2.Prove.F11.Nest.ContRFv
import ConLecheX86.F2.Prove.F11.Nest.ContRCopy
import ConLecheX86.F2.Prove.F11.Nest.ContInst
import ConLecheX86.F2.Prove.F11.Nest.ContRKey
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.CtorResidCode
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.GrowGroupKC
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestOccC
import ConLecheX86.F2.Prove.F11.NestOccCode
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F7.MajorIsProof
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.Cont
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Cont

open ConLecheX86.F2.Prove.F11.Nest.PosFileCode
open_if_ns ConLecheX86.F2.Prove.F11.Nest

variable (T : TierI) [XHost]

theorem r_inst {k : Nat} (hk : XInfixAt contCode k) (nd ndi ndk f : Nat)
    (hnd : 112 + ndi ≤ nd) (hnd' : 112 + ndk ≤ nd)
    (hit : ∀ mode, (instTypeKC T mode ndi).Meets 0 (Kraken.Labels.label! "ib_nest_inst_type"))
    (hck : (nckCf T ndk f).Meets 0 (Kraken.Labels.label! "ib_nest_cont_key"))
    (x : IArgs T NCA) (R : SepProp) (ra : Int64) (t : MachineData) (g : Mid T) (K : BitVec 64)
    (hfuel : x.a.fuel ≤ f) :
    (cuts2 T nd x R ra t).Region ((ncC T nd).Outcome 0 x R ra t) (.inst g K) :=
  r_inst' T hk nd ndi ndk f hnd hnd' hit hck x R ra t g K hfuel

/-- **`ib_nest_cont` meets `ncCf T nd f`**, the fuel-indexed form: as `cont_meets_code`, with `ib_nest_cont_key`
asked at the same bound `f` (the model's stage order puts cont_key before cont at one fuel). -/
theorem cont_meets_code_fuel {k : Nat} (hk : XInfixAt contCode k)
    (nd ndc ndo ndh ndf nda ndi ndk f : Nat)
    (hnd : 112 + (ndc + ndo + ndh + ndf + nda + ndi + ndk) ≤ nd)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (hq : QuotSlotF2 T.V) (hpq : PinQuotHitF2 T)
    (hct : (nestContainerC T L ndc).Meets 0 (Kraken.Labels.label! "ib_nest_container"))
    (hno : (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T ndo).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hhl : (hasLooseBVarInK T ndh).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hfr : (fvarRangeK T ndf).Meets 0 (Kraken.Labels.label! "ib_fvar_range"))
    (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hit : ∀ mode, (instTypeKC T mode ndi).Meets 0 (Kraken.Labels.label! "ib_nest_inst_type"))
    (hck : (nckCf T ndk f).Meets 0 (Kraken.Labels.label! "ib_nest_cont_key")) :
    (ncCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_cont") := by
  intro x R ra t hcall hargsf hacc hstk
  obtain ⟨hargs, hfuel⟩ := hargsf
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts2 T nd x R ra t).runs_label
    (fun
      | .entry => r_entry T hk nd ndc (by omega) L hct x R ra t
      | .idx g i => r_idx T hk nd ndo (by omega) (nestOccKn_of_KR T hno) x R ra t g i
      | .quot g => r_quot T hk nd (by omega) hq hpq x R ra t g
      | .pc g j => r_pc T hk nd ndh (by omega) hhl x R ra t g j
      | .fv g j => r_fv T hk nd ndf (by omega) hfr x R ra t g j
      | .key g => r_key T hk nd nda (by omega) ha x R ra t g
      | .copy g K m => r_copy T hk nd (by omega) x R ra t g K m
      | .inst g K => r_inst T hk nd ndi ndk f (by omega) (by omega) hit hck x R ra t g K hfuel)
    .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk,
        hargs.1.2.2.1⟩ hmem

/-- **`ib_nest_cont` meets `ncCf T nd f`** at the pinned text: the form `cycleN_induct`'s `hC` asks for, at
`N.nC := nd` and `N.nK := ndk`. -/
theorem ib_nest_cont_meets_fuel {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k)
    (nd ndc ndo ndh ndf nda ndi ndk f : Nat)
    (hnd : 112 + (ndc + ndo + ndh + ndf + nda + ndi + ndk) ≤ nd)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (hq : QuotSlotF2 T.V) (hpq : PinQuotHitF2 T)
    (hct : (nestContainerC T L ndc).Meets 0 (Kraken.Labels.label! "ib_nest_container"))
    (hno : (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T ndo).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hhl : (hasLooseBVarInK T ndh).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hfr : (fvarRangeK T ndf).Meets 0 (Kraken.Labels.label! "ib_fvar_range"))
    (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hit : ∀ mode, (instTypeKC T mode ndi).Meets 0 (Kraken.Labels.label! "ib_nest_inst_type"))
    (hck : (nckCf T ndk f).Meets 0 (Kraken.Labels.label! "ib_nest_cont_key")) :
    (ncCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_cont") := by
  have h := ConLecheX86.F2.Prove.F11.Nest.PosFileCode.code_eq_text ▸ hk
  rw [code_split] at h
  exact cont_meets_code_fuel T h.append_right.append_left nd ndc ndo ndh ndf nda ndi ndk f hnd L hq hpq hct hno
    hhl hfr ha hit hck

end ConLecheX86.F2.Prove.F11.Nest.Cont
