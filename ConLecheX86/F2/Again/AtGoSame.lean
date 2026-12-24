import ConLecheX86.F2.Again.Head
import ConLecheX86.F2.Again.Outside

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Exit
open ConLecheX86.Isa.OutKeep (SameOut)
open ConLecheX86.Check.V2.DomKeep (SameKeys)

namespace ConLecheX86.F2.Again

/-- The stretches of `keptParts` that `cap_restart` is not handed: the names' handles, DECL, BLOCK, ORDER. -/
def frameParts (p : Places) : List (BitVec 64 × Nat) := [(p.S + 8192#64, 4 * p.nh), (p.db, p.dl), (p.bb, p.bl), (p.ob, p.ol)]

/-- **A byte that neither the first fold nor `cap_restart` may touch**: outside the call's work region, or in one of these stretches. -/
def Untouched (p : Places) (a : BitVec 64) : Prop := ¬ InRegion p.W p.L a ∨ ∃ q ∈ frameParts p, InRegion q.1 q.2 a

/-- One heap at most satisfies it: its bytes are known. -/
def Single (P : SepProp) : Prop := ∀ h h', P.holds h → P.holds h' → h = h'

/-- **What is known of the memory `m0` where the first fold began and of the memory `mg` where it gave up.** `hF`: the bytes of `mg` that are not handed over. -/
structure Since (x : HeadArgs) (p : Places) (m0 mg : DataMem) (hF : Heap) : Prop where
  /-- the places are those of the call -/
  S : p.S = x.S
  B : p.B = x.B
  ib : p.ib = x.ib
  n : p.n = x.n
  top : p.top = x.st.top
  /-- at the first start: the state block has the copy's words, each area and the instantiation memo are zero, the units are the reading's -/
  block : m0 ⊨ (x.S ↦₆₄* x.ws) ∗ anyHeap
  areas : ∀ q ∈ restartAreas.filter (fun q => q.1 ≠ bvarOff), m0 ⊨ ((x.S + BitVec.ofNat 64 q.1) ↦₆₄* List.replicate (q.2 / 8) 0#64) ∗ anyHeap
  memo : m0 ⊨ (x.ib ↦₆₄* List.replicate (x.n / 8) 0#64) ∗ anyHeap
  units : m0 ⊨ (X86WP.Heap.pointsToWords32 x.B x.img0.us) ∗ anyHeap
  /-- the rest of the state block is known byte by byte (`exactly` some heap) -/
  rst : Single x.Rst
  /-- the first fold: the mapped addresses -/
  keys : SameKeys m0 mg
  /-- it left alone what must stay and is not made again -/
  kept : ∀ a : BitVec 64, Untouched p a → mg[a]? = m0[a]?
  /-- of these the mapped bytes are in what is not handed over, or are the return cell -/
  frame : ∀ a : BitVec 64, Untouched p a → a ∈ mg → InRegion x.w.ersp 8 a ∨ hF.phys a ≠ none

variable [XHost]

/-- **At `cl_again__go`**: the mapped addresses of the first start, and its bytes but where they may differ. -/
def AtGoSame : Prop := ∀ (x : HeadArgs) (p : Places) (m0 mg : DataMem) (hF : Heap) (ra : BitVec 64) (s : MachineData) (st : MachineState),
  capRestartC.args x.toRsArgs s → Since x p m0 mg hF → mg ⊨ x.mem ∗ ((x.w.ersp ↦₆₄ ra) ∗ exactly hF) → SameKeys mg st.data.dmem → AtGo x ((x.w.ersp ↦₆₄ ra) ∗ exactly hF) st →
    SameKeys m0 st.data.dmem ∧ SameOut (Outside1 p) m0 st.data.dmem

end ConLecheX86.F2.Again
