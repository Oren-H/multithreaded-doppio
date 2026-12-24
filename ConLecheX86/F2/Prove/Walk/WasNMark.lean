import ConLecheX86.F2.Prove.Walk.WnGMark
import ConLecheX86.F2.Prove.Walk.WasNBase
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Walk.WasNCuts
import ConLecheX86.F2.Prove.Walk.WnWasCode
open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN.Was
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

def DeepOK [XHost] (V : Tables2) (dm dd : Nat) : Prop :=
  ∀ (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData), (goMC V dm true dd).args x t.noMem → (goMC V dm true dd).acc x t.noMem → StackOK dd t → dd < 2 ^ 64 →
    (dm ≤ dd ∧ dm ≤ t.regs.rsp.toBitVec.toNat) → t.regs.rsp.toBitVec.toNat % 16 = 8 → Wn.IsPlace x.pl → ∀ s, (cuts V dd x R ra t).pre .miss s → (cuts V dd x R ra t).mem .miss s s.dmem →
      Runs (Kraken.Labels.label! "cl_exhausted") s (Post V dm dd x R ra t)

theorem deep_ok [XHost] {V : Tables2} {dm dd : Nat} : DeepOK V dm dd := by
  intro x R ra t _ _ _ _ _ _ _ s hpre hm
  obtain ⟨-, ⟨-, -, -, -, h14, h15⟩, hdf, hkept, -⟩ := hpre
  exact Runs.done (go_exh h14 h15 hdf hkept (GoM.any_absorb (GoM.any_absorb (GoM.any_frame hm))))

end ConLecheX86.F2.Prove.Walk.GoN.Was
