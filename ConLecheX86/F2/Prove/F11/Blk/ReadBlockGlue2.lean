import ConLecheX86.F2.Prove.F11.Blk.ReadBlockComp2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.F11 (TierI IArgs)

namespace ConLecheX86.F2.Prove.F11.Blk.RbCut
open_if_ns ConLecheX86.Prove.F11.Blk.RbCut ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

variable [XHost] (T : TierI) (nd : Nat)

/-- **The regions give the contract**: a region lemma for each loop cut of the table; the tail cuts are vacuous. -/
theorem rb_meets_of
    (hent : ∀ (a : IArgs T RbA) (R : SepProp) (ra : Int64) (t : MachineData),
      (cuts T nd a R ra t).Region ((readBlockIC T nd).Outcome 0 a R ra t) .entry)
    (hms : ∀ (a : IArgs T RbA) (R : SepProp) (ra : Int64) (t : MachineData) (m : Nat) (w : W T),
      (cuts T nd a R ra t).Region ((readBlockIC T nd).Outcome 0 a R ra t) (.ms m w))
    (hmsE : ∀ (a : IArgs T RbA) (R : SepProp) (ra : Int64) (t : MachineData) (w : W T),
      (cuts T nd a R ra t).Region ((readBlockIC T nd).Outcome 0 a R ra t) (.msEnd w))
    (hrs : ∀ (a : IArgs T RbA) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (w : W T),
      (cuts T nd a R ra t).Region ((readBlockIC T nd).Outcome 0 a R ra t) (.rs j w))
    (hrsE : ∀ (a : IArgs T RbA) (R : SepProp) (ra : Int64) (t : MachineData) (w : W T),
      (cuts T nd a R ra t).Region ((readBlockIC T nd).Outcome 0 a R ra t) (.rsEnd w))
    (htl : ∀ (a : IArgs T RbA) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) (ns : List Nat) (w : W T),
      (cuts T nd a R ra t).Region ((readBlockIC T nd).Outcome 0 a R ra t) (.tl i ns w))
    (htlE : ∀ (a : IArgs T RbA) (R : SepProp) (ra : Int64) (t : MachineData) (ns : List Nat) (w : W T),
      (cuts T nd a R ra t).Region ((readBlockIC T nd).Outcome 0 a R ra t) (.tlEnd ns w))
    (hcp : ∀ (a : IArgs T RbA) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (ns : List Nat) (w : W T),
      (cuts T nd a R ra t).Region ((readBlockIC T nd).Outcome 0 a R ra t) (.cp j ns w))
    (hcpE : ∀ (a : IArgs T RbA) (R : SepProp) (ra : Int64) (t : MachineData) (ns : List Nat) (w : W T),
      (cuts T nd a R ra t).Region ((readBlockIC T nd).Outcome 0 a R ra t) (.cpEnd ns w))
    (hcl : ∀ (a : IArgs T RbA) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (ns : List Nat) (w : W T),
      (cuts T nd a R ra t).Region ((readBlockIC T nd).Outcome 0 a R ra t) (.cl j ns w))
    (hclE : ∀ (a : IArgs T RbA) (R : SepProp) (ra : Int64) (t : MachineData) (ns : List Nat) (w : W T),
      (cuts T nd a R ra t).Region ((readBlockIC T nd).Outcome 0 a R ra t) (.clEnd ns w)) :
    (readBlockIC T nd).Meets 0 (Kraken.Labels.label! "ib_read_block") :=
  rb_meets_regions T nd fun a R ra t i => by
    cases i with
    | entry => exact hent a R ra t
    | ms m w => exact hms a R ra t m w
    | msEnd w => exact hmsE a R ra t w
    | rs j w => exact hrs a R ra t j w
    | rsEnd w => exact hrsE a R ra t w
    | tl i ns w => exact htl a R ra t i ns w
    | tlEnd ns w => exact htlE a R ra t ns w
    | cp j ns w => exact hcp a R ra t j ns w
    | cpEnd ns w => exact hcpE a R ra t ns w
    | cl j ns w => exact hcl a R ra t j ns w
    | clEnd ns w => exact hclE a R ra t ns w
    | s0 g => exact r_vac T nd (fun _ h => h)
    | z g => exact r_vac T nd (fun _ h => h)
    | small g => exact r_vac T nd (fun _ h => h)
    | flags g => exact r_vac T nd (fun _ h => h)

end ConLecheX86.F2.Prove.F11.Blk.RbCut
