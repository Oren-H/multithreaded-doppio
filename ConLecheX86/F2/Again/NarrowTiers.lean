import ConLecheX86.F2.Again.NarrowStart
import ConLecheX86.F2.Compose.Supply.ArenaAt

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi armTIAt armTIAt_full armTIAt_small)
open ConLecheX86.F2.Compose.Supply.S5LawsAt
open ConLecheX86.F2.Compose.HostT2
open ConLecheX86.F2.Compose.ValueM (mapAtOf mapAtOf_M)

namespace ConLecheX86.F2.Again.Narrow

variable [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun]

/-- **The arena's top is the state's**, at both maps. -/
theorem arm_top (a : CallArgs) (σ : (MMi a).I.P.St) : (armTIAt tiCMAt tiAtF a).topOf σ = (stOf a σ).top := by
  by_cases h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw
  · rw [armTIAt_full h, tiAtF_full h]; rfl
  · rw [armTIAt_small h]; rfl

/-- **The arena's units and the room behind them are the map's.** -/
theorem arm_n {a : CallArgs} (hok : ElOK a) : (ConLecheX86.F2.Compose.Supply.ArenaAt.armArenaAt a).n ≤ (mapOf a).arenaWords := by
  rw [ConLecheX86.F2.Compose.Supply.ArenaAt.armArenaAt_n, mapAtOf_M hok]
  exact Nat.le_refl _

end ConLecheX86.F2.Again.Narrow
