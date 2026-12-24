import ConLecheX86Text.Version30
import ConLecheX86.Prove.F9.ClFixed
import ConLecheX86.F2.Compose.Bridge.FrPreHcellsRo
import ConLecheX86.F2.Prove.F9.RoChunks113
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Bridge.FrPreHcellsRoText
import ConLecheX86.F2.Prove.F9.RoChunks113Text

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs Code)
open ConLecheX86.Prove.F9.ClCheck (RO3)
open ConLecheX86.Prove.F9.ClCheck.Fix (ro3_chunk_keep)
open ConLecheX86.Prove.F10.Hoist (depsA depsBytes)

namespace ConLecheX86.F2.Compose.Values.FrPreH

variable [XHost]

theorem deps_keep3 {code : Program} {k0 k1 : Nat} (a : CallArgs) (hro : Code ConLecheX86.Text.Version30.rodata k1) :
    RO3 code ConLecheX86.Text.Version30.rodata k0 k1 a ⊢
      (depsA ↦ᵣ depsBytes) ∗ RO3 code ConLecheX86.Text.Version30.rodata k0 k1 a := by
  obtain ⟨X, hX⟩ := ConLecheX86.F2.Compose.Bridge.FrPreHcellsRo.deps_split (code := code) (k0 := k0) hro
    ConLecheX86.F2.Prove.F9.RoChunks.rodata_data
  exact ro3_chunk_keep a _ X (ROPlain.pointsToBytesRO _ _) hX

end ConLecheX86.F2.Compose.Values.FrPreH
