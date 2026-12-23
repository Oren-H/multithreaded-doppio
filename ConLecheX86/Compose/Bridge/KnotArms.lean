import ConLecheX86.Prove.F9.ArmsWholeStated
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Compose.OuterKeep
import ConLecheX86.Compose.Views
import ConLecheX86.Prove.F10.B3Read
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F9.IfaceWhole
open ConLecheX86.Prove.View
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)
open ConLecheX86.Model.Layout (W_END)
open ConLecheX86.Compose.OuterAll (KeepAcross PinsSame)

namespace ConLecheX86.Compose.Bridge.KnotArms

open ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9.Arms.Whole

section
variable [XHost] (O : Outer) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLaws rd room cap preB) {l : Int64}

/-! ## 1. What the lift needs of the arms' view and of the outer areas -/

omit [XHost] in
/-- An equation as an entailment. -/
theorem ent_of_eq {P Q : SepProp} (h : P = Q) : P ⊢ Q := h ▸ entails_refl P

/-! ## 2. The knot's view at the whole view, and the call's ghost -/

/-- The knot's view at the whole view (the Views' `V.K7`). -/
abbrev KV (WL : WholeLaws) : ConLecheX86.Prove.F7.KView :=
  ConLecheX86.Prove.F7.KView.withEnv (wholeKView WL)

/-! ## 3. The lift of any knot entry -/

/-! ## 4. `infer` -/

/-- The knot's arguments of the arms' `infer(rdi a, rsi 0, rdx 0)`: the term, the `infer` slot, depth 0. -/
def inferK (a : Handle) : ConLecheX86.Prove.F7.HFD := ⟨a, false, 0⟩

/-- The core's `infer` under a constant name: the kernel then compares two calls argument by argument instead of
unfolding the knot (a comparison of `(armsWhole O L).C.infer ..` with `CW.infer ..` at different but equal arguments
otherwise runs into the kernel's recursion limit). -/
def coreInfer (C : CoreI) : EnvV → Nat → Handle → WM C.CS Handle := C.infer

omit [XHost] in
/-- A successful core call, lifted. -/
theorem liftC_ok {C : CoreI} {α : Type} {m : WM C.CS α} {σ : DS C} {v : α} {c : C.CS}
    (h : m σ.core = .ok (v, c)) : liftC C m σ = .ok (v, { σ with core := c }) := by
  simp only [liftC, h]

end

end ConLecheX86.Compose.Bridge.KnotArms
