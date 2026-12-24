import ConLecheX86.F2.Again.AroundText
import ConLecheX86.F2.Again.Open
import ConLecheX86.F2.Compose.SketchCText
import ConLecheX86.F2.Entries.JunctionAreas

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check.V2.DomKeep (SameKeys)
open ConLecheX86.Check (CallArgs Code)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Compose.B (RO2 C R foldHostOK_of_acc htbl_f2 htbl2_of_htbl)
open ConLecheX86.F2.Compose.C (PartsF2 JAC)

namespace ConLecheX86.F2.Again

def RetryAt [X : XHost] {code ro : Program} {k0 k1 : Nat} [hX : HostOf code ro] (P : AllParts code ro k0 k1) (hc : Code code k0) (hr : Code ro k1) (Inv : CallArgs → List (BitVec 8) → Prop) : Prop :=
  ∀ (x : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData) (hT hE hF : Heap) (ws : List (BitVec 64)) (m0 : DataMem),
    (clFoldC code ro k0 k1 Inv).args x t → (clFoldC code ro k0 k1 Inv).acc x t → @Marked1 X (sign false) _ _ _ _ (@P X _ (sign false) hc hr) x (savedOf t) hT hE ws →
    (FirstFrame code ro k0 k1 x (savedOf t) ra.toBitVec (ws.getD 273 0#64) hE ws R).holds hF → SameKeys t.dmem m0 → t.dmem ⊨ callPreFold code ro k0 k1 Inv x ∗ anyHeap →
    m0 ⊨ (exactly hT ∗ memRegion (@topOf X (sign false) _ _ _ _ (@P X hX (sign false) hc hr) x - 8#64) 8 ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells) ∗ exactly hF →
    @Reads X (sign false) _ _ _ _ (@P X hX (sign false) hc hr) x ∧ Rounds X P hc hr x (savedOf t) ra.toBitVec R (ws.getD 273 0#64) m0

/-- **The memory's part for a supplier's parts**, at every host where the text is placed. -/
def RetryS (S : ∀ (k0 k1 : Nat) [XHost] [HostOf C R] [ConLecheX86.F2.Flush.Tiers.SecondRun], Code C k0 → Code R k1 → PartsF2 C R k0 k1) : Prop :=
  ∀ [XHost] [HostOf C R] (k0 k1 : Nat) (hc : Code C k0) (hr : Code R k1), RetryAt (S k0 k1) hc hr (InvOfH C R k0 k1 (JAC S k0 k1))

set_option maxHeartbeats 1000000 in
theorem foldWalkF2 (S : ∀ (k0 k1 : Nat) [XHost] [HostOf C R] [ConLecheX86.F2.Flush.Tiers.SecondRun], Code C k0 → Code R k1 → PartsF2 C R k0 k1) (hretry : RetryS S)
    [XHost] [HostOf C R] (k0 k1 : Nat) (hc : Code C k0) (hr : Code R k1) : GoalFold C R k0 k1 (InvOfH C R k0 k1 (JAC S k0 k1)) := by
  have hR := hretry k0 k1 hc hr
  have hA : Around := around_at (ro := R)
  have ht : ∀ a, RO2 C R k0 k1 a ⊢ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ RO2 C R k0 k1 a := fun a => htbl2_of_htbl (htbl_f2 k0 k1 hc hr) a
  have G := fold_twice ‹XHost› (S k0 k1) hc hr (InvOfH C R k0 k1 (JAC S k0 k1)) hA
  refine G (fun x w s hacc hI => ?_) ht hR
  refine entails_trans (pre_of_invOfH _ (foldHostOK_of_acc hacc) ‹_› hI) (sepConj_mono_left ?_)
  letI := ConLecheX86.F2.Flush.Tiers.firstRun
  exact entails_trans (jOfPartsA_out (fun hc hr => S k0 k1 hc hr) hc hr x) (Entails.of_eq (ja_again (S k0 k1 hc hr) x))

end ConLecheX86.F2.Again
