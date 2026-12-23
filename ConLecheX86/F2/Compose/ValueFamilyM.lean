import ConLecheX86.F2.Compose.ValueViewsM
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.M4a.FrontLinks
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.RetopLink
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.M3RU5R
import ConLecheX86.Hand.F2.Prove.F9.RetopLinkR
import ConLecheX86.Hand.F2.Model2.CopyR

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full full_is)
open ConLecheX86.Prove.F9.ClCheck (Lof)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (mapOf ElOK mapOf_is)

namespace ConLecheX86.F2.Compose.ValueM

instance instDecElOK (a : CallArgs) : Decidable (ElOK a) :=
  inferInstanceAs (Decidable (ConLecheX86.F2.Model.Layout.W_SMALL_MIN ≤ Lof a))

/-- **A map, the length it is laid out at, and that it is the layout's map there**. -/
structure MapAt where
  M : LMap
  Lw : Nat
  is : M.Is Lw

def mapAtFull : MapAt := ⟨full, ConLecheX86.F2.Model.Layout.W_END, full_is (Nat.le_refl _)⟩

/-- **The map a call is read at**: its own at `ElOK a`, the full map at `W_END` otherwise. -/
def mapAtOf (a : CallArgs) : MapAt :=
  if h : ElOK a then ⟨mapOf a, Lof a, mapOf_is h⟩ else mapAtFull

theorem mapAtOf_ok {a : CallArgs} (h : ElOK a) : mapAtOf a = ⟨mapOf a, Lof a, mapOf_is h⟩ := dif_pos h

/-- At a call the capped layout returns from, its map is the call's map. -/
theorem mapAtOf_M {a : CallArgs} (h : ElOK a) : (mapAtOf a).M = mapOf a := by rw [mapAtOf_ok h]

/-! ## The interface family -/

/-- **The interface at a call**: `imAt` at the map the call is read at and the call's input length. -/
noncomputable def IM [XHost] (a : CallArgs) : ConLecheX86.Prove.F9.Decl.Iface :=
  imAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size

/-- `IM a` unfolded: `imAt` at the call's `MapAt` and input length. -/
theorem IM_eq [XHost] (a : CallArgs) :
    IM a = imAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size := rfl

/-! ## The model family's room -/

/-- The parse's room at a call: the arena limit of the map it is read at (4-byte units); a store capacity at
every call. -/
theorem capAt_range (a : CallArgs) : 1 ≤ (mapAtOf a).M.arenaLimit ∧ (mapAtOf a).M.arenaLimit ≤ 2 ^ 32 :=
  (mapAtOf a).is.limit_range

/-- **`IM` with the call first**: the same values, `IMc a = IM a` under every host. -/
noncomputable abbrev IMc : CallArgs → ∀ [XHost], ConLecheX86.Prove.F9.Decl.Iface := fun a => IM a

end ConLecheX86.F2.Compose.ValueM
