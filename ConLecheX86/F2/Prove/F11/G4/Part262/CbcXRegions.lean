import ConLecheX86.F2.Prove.F11.G4.Part262.CbcXCuts
import ConLecheX86.F2.Prove.F11.G4.Part144.CbcREntry90
import ConLecheX86.F2.Prove.F11.G4.Part144.CbcRCanon
import ConLecheX86.F2.Prove.F11.G4.Part144.CbcRClosed
import ConLecheX86.F2.Prove.F11.G4.Part144.CbcRCount
import ConLecheX86.F2.Prove.F11.G4.Part144.CbcRMember
import ConLecheX86.F2.Prove.F11.G4.Part144.CbcRSlot
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpec
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpecX
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.EFormX
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamClosed
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F11.Tbl.SpbCuts
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part262.CbcX
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4

open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G4.P4
open_if_ns ConLecheX86.F2.Prove.F11.G4.P4
open ConLecheX86.F2.Prove.F11.G4.Part144.Cbc (Cut cuts code)

variable (T : TierI) [XHost] (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

theorem r_entryX {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (halloc : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hread : (ConLecheX86.F2.Prove.F11.Dread.readC T nd).Meets 0 (Kraken.Labels.label! "ib_class_read"))
    (a : IArgs T CbA) (R : SepProp) (ra : Int64) (t : MachineData) :
    RegionX T L nd a R ra t .entry :=
  Part144.Cbc.Part90.r_entry_w90_gen T hk L nd halloc hread a R ra t
    (fun i s => (cuts T L nd a R ra t).pre i s ∧ XTie T L i) (fun _ h => h.1)
    (fun _ _ h => ⟨h, trivial⟩) (PostX T L nd a R ra t)
    (fun hg h14 h15 hdf hk' hm => Or.inr ⟨⟨hg, h14, h15, hdf, hk'⟩, hm⟩)
    (fun hg h14 h15 hk' hm => ConLecheX86.F2.Prove.F11.ibXEC.out_end_of T hg h14 h15 hk' hm)

theorem r_canonX {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hrep : (ConLecheX86.F2.Prove.F11.G4.replaceFVarsIC T nd).Meets 0 (Kraken.Labels.label! "ib_replace_fvars"))
    (a : IArgs T CbA) (R : SepProp) (ra : Int64) (t : MachineData) (g : Part144.Cbc.KGh T) :
    RegionX T L nd a R ra t (.canon g) :=
  Part144.Cbc.r_canon_gen T hk L nd hrep a R ra t g
    (fun i s => (cuts T L nd a R ra t).pre i s ∧ XTie T L i) (fun _ h => h.1)
    (fun _ _ h => ⟨h, trivial⟩) (fun _ _ h => ⟨h, trivial⟩) (PostX T L nd a R ra t)
    (fun hg h14 h15 hk' hm => ConLecheX86.F2.Prove.F11.ibXEC.out_end_of T hg h14 h15 hk' hm)

theorem r_countX {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (a : IArgs T CbA) (R : SepProp) (ra : Int64) (t : MachineData) (g : Part144.Cbc.MGh T) :
    RegionX T L nd a R ra t (.count g) :=
  Part144.Cbc.r_count_gen T hk L nd a R ra t g
    (fun i s => (cuts T L nd a R ra t).pre i s ∧ XTie T L i) (fun _ h => h.1)
    (L.img g.x.env = g.E) (fun _ h => h.2)
    (fun _ he h => ⟨h, he⟩) (fun _ _ _ he h => ⟨h, he⟩) (PostX T L nd a R ra t)
    (fun hg h14 h15 hdf hk' hm => Or.inr ⟨⟨hg, h14, h15, hdf, hk'⟩, hm⟩)

/-- **The X slot region.** The one region that MAKES the tie: its majors call is at `mjEC` through
`xcallIWEL`, whose `hret` hands back `L.img x2.env = L.img g.x.env`, and `hup_member` takes exactly that. -/
theorem r_slotX {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (halloc : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hmj : (mjEC T L nd).Meets 0 (Kraken.Labels.label! "ib_class_majors"))
    (a : IArgs T CbA) (R : SepProp) (ra : Int64) (t : MachineData) (g : Part144.Cbc.SG T) :
    RegionX T L nd a R ra t (.slot g) :=
  Part144.Cbc.r_slot_gen T hk L nd halloc hmj a R ra t g
    (fun i s => (cuts T L nd a R ra t).pre i s ∧ XTie T L i) (fun _ h => h.1)
    (fun _ _ h => ⟨h, trivial⟩) (fun _ _ h => ⟨h, trivial⟩) (fun _ _ h he => ⟨h, he⟩)
    (PostX T L nd a R ra t) (fun hg h14 h15 hk' hm => ConLecheX86.F2.Prove.F11.ibXEC.out_end_of T hg h14 h15 hk' hm)

theorem r_memberX {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (a : IArgs T CbA) (R : SepProp) (ra : Int64) (t : MachineData) (g : Part144.Cbc.MGh T) :
    RegionX T L nd a R ra t (.member g) :=
  Part144.Cbc.r_member_gen T hk L nd a R ra t g
    (fun i s => (cuts T L nd a R ra t).pre i s ∧ XTie T L i) (fun _ h => h.1)
    (L.img g.x.env = g.E) (fun _ h => h.2) (fun he _ h => ⟨h, he⟩)
    (cbcXC T L (nd + 96)) (cbcXOut T L)
    (fun he s' => by
      show cbcOutE g.E a.a (g.rd, g.ms) s' a.rt g.rt ⊢ cbcXOut T L a.a (g.rd, g.ms) s' a.rt g.rt g.x
      unfold ConLecheX86.F2.Prove.F11.G4.P4.cbcXOut
      rw [he]
      exact fun _ h => h)
    (fun v σ' x' φ' rt' {_st} hrsp hdf hsaved hkept hres hm =>
      ConLecheX86.F2.Prove.F11.ibXEC.out_ret T v σ' x' φ' rt' hrsp hdf hsaved hkept hres trivial hm)

theorem r_closedX {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hlb : (hasLooseBVarInK T nd).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hfr : (ConLecheX86.F2.Prove.F11.G4.fvarRangeIC T nd).Meets 0 (Kraken.Labels.label! "ib_fvar_range"))
    (a : IArgs T CbA) (R : SepProp) (ra : Int64) (t : MachineData) (g : Part144.Cbc.KGh T) :
    RegionX T L nd a R ra t (.closed g) :=
  Part144.Cbc.r_closed_gen T hk L nd hlb hfr a R ra t g
    (fun i s => (cuts T L nd a R ra t).pre i s ∧ XTie T L i) (fun _ h => h.1)
    (fun _ _ h => ⟨h, trivial⟩) (fun _ _ h => ⟨h, trivial⟩) (PostX T L nd a R ra t)
    (fun hg h14 h15 hdf hk' hm => Or.inr ⟨⟨hg, h14, h15, hdf, hk'⟩, hm⟩)
    (fun hg h14 h15 hk' hm => ConLecheX86.F2.Prove.F11.ibXEC.out_end_of T hg h14 h15 hk' hm)

end ConLecheX86.F2.Prove.F11.G4.Part262.CbcX
