import ConLecheX86.Compose.Views
import ConLecheX86.Compose.OuterCap
import ConLecheX86.Compose.OuterF11
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Compose.ValuePrelude
import ConLecheX86.Prove.View.WholeLaws
import ConLecheX86.Prove.F1.Lines
import ConLecheX86.Prove.F9.ClPartsELM
import ConLecheX86.Prove.F9.IfaceWholeM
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

/-! ## The interface family -/

/-! ## The model family -/

end ConLecheX86.Compose.ValueM
