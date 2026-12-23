import ConLecheX86.Compose.ValueViewsM
import ConLecheX86.Prove.F9.TopModelM3

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F0.LayoutMap (LMap full full_is)
open ConLecheX86.Prove.F9.ClCheck (Lof)
open ConLecheX86.Prove.F9.ClCheck.ELM (mapOf ElOK mapOf_is)

namespace ConLecheX86.Compose.ValueM

/-- `ElOK a` is decided (it is `W_SMALL_MIN ≤ Lof a`). -/
instance instDecElOK (a : CallArgs) : Decidable (ElOK a) :=
  inferInstanceAs (Decidable (ConLecheX86.Model.Layout.W_SMALL_MIN ≤ Lof a))

/-- **A map, the length it is laid out at, and that it is the layout's map there.** -/
structure MapAt where
  M : LMap
  Lw : Nat
  is : M.Is Lw

/-- The full map at `W_END`. -/
def mapAtFull : MapAt := ⟨full, ConLecheX86.Model.Layout.W_END, full_is (Nat.le_refl _)⟩

/-- **The map a call is read at**: its own at `ElOK a`, the full map at `W_END` otherwise (no call the capped
layout returns from). -/
def mapAtOf (a : CallArgs) : MapAt :=
  if h : ElOK a then ⟨mapOf a, Lof a, mapOf_is h⟩ else mapAtFull

theorem mapAtOf_ok {a : CallArgs} (h : ElOK a) : mapAtOf a = ⟨mapOf a, Lof a, mapOf_is h⟩ := dif_pos h

/-- At a call the capped layout returns from, its map is the call's map. -/
theorem mapAtOf_M {a : CallArgs} (h : ElOK a) : (mapAtOf a).M = mapOf a := by rw [mapAtOf_ok h]

/-! ## The interface family -/

/-- **The interface at a call**: `imAt` at the map the call is read at. -/
noncomputable def IM [XHost] (a : CallArgs) : ConLecheX86.Prove.F9.Decl.Iface :=
  imAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is

/-! ## The model family -/

/-- The parse's room at a call: the arena limit of the map it is read at; a store capacity at every call. -/
theorem capAt_range (a : CallArgs) : 1 ≤ (mapAtOf a).M.arenaLimit ∧ (mapAtOf a).M.arenaLimit ≤ 2 ^ 32 :=
  (mapAtOf a).is.limit_range

/-- **The model at a call** (`PartsC.M`'s shape): `topModelM3` at `IM a`. -/
noncomputable def MM [XHost] (a : CallArgs) : ConLecheX86.Prove.F9.Top.TopModel :=
  ConLecheX86.Prove.F9.Top.topModelM3 (IM a) rfl ConLecheX86.Prove.F1.Lines.rdSpec_sound (capAt_range a).1
    (capAt_range a).2

end ConLecheX86.Compose.ValueM
