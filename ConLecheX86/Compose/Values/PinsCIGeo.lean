import ConLecheX86.Compose.Values.ArmsGeo
import ConLecheX86.Compose.Bridge.DeclT
import ConLecheX86.Compose.Bridge.WTg
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.F9.PinsB.Iface
import ConLecheX86.Prove.F9.Words32Bridge
import ConLecheX86.Compose.OuterKeep
import ConLecheX86.Prove.View.WholeLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9.PinsC
open ConLecheX86.Prove.F9.IfaceWhole
open ConLecheX86.Prove.F9.Arms.Whole
open ConLecheX86.Prove.View
open ConLecheX86.Compose.Bridge (wTg dwT)
open ConLecheX86.Compose.Values.ArmsGeo
open ConLecheX86.Compose.OuterAll (PinsSame KeepAcross)

namespace ConLecheX86.Compose.Values.PinsCIGeo

/-! ## Pure facts -/

/-- `cacheWordsQ` is the knot's `cacheWords` (the same definition). -/
theorem cacheWordsQ_eq (n : Node) : cacheWordsQ n = ConLecheX86.Prove.F7.cacheWords n := by
  cases n with
  | e v => cases v <;> rfl
  | _ => rfl

theorem ac_pure (WC KW OC P : SepProp) : (WC ∗ KW ∗ OC ∗ P) = (P ∗ (WC ∗ KW ∗ OC)) := by
  ac_rfl

variable [XHost]

section View

variable (O : Outer)

end View

/-! ## The instance -/

section Inst

variable (O : Outer) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLaws rd room cap preB)

end Inst

end ConLecheX86.Compose.Values.PinsCIGeo
