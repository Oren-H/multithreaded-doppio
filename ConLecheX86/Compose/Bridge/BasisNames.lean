import X86WP.Mech.Conseq
import ConLecheX86.Prove.F9.IfaceWhole
import ConLecheX86.Prove.F9.BasisNamesOk
import ConLecheX86.Prove.F9.Words32Bridge
import ConLecheX86.Compose.Views

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.Store (StoreCells StoreImg StoreImgOK StoreAcc)
open ConLecheX86.Prove.View
open ConLecheX86.Prove.F9.IfaceWhole
open ConLecheX86.Prove.F9.Exh (exh)
open ConLecheX86.Prove.F9.Pin (PinsOK words32_eq)
open ConLecheX86.Prove.F9.PinsB (LimitCell HCells)
open ConLecheX86.Prove.F9.BasisNames (BArgs BCells Facts basisNamesC)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)
open ConLecheX86.Model.Layout (W_END)

namespace ConLecheX86.Compose.Bridge.Basis

open ConLecheX86.Prove.F9.Decl (KArgs basisC StackCells)

/-- A pure fact at the head of an entry's memory. -/
theorem sat_pure_of {φ : Prop} {P R : SepProp} {m : Mem 64} (h : m ⊨ (⌜φ⌝ ∗ P) ∗ R) : φ := by
  obtain ⟨hh, hp, -⟩ := h
  rw [sepConj_assoc, pure_sepConj] at hp
  exact (show φ ∧ _ from hp).1

section
variable [XHost] (O : Outer) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLaws rd room cap preB)

end

end ConLecheX86.Compose.Bridge.Basis
