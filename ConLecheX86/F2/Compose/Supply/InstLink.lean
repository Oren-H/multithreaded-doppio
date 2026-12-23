import ConLecheX86.F2.Compose.Supply.InstCells
import ConLecheX86.F2.Compose.Supply.Edges
import ConLecheX86.F2.Compose.Supply.InstWhole
import ConLecheX86.F2.Compose.Bridge.InstBridgeWhole
import ConLecheX86.Compose.Bridge.InstBridgeWhole
import ConLecheX86.Prove.View.LitInstall
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.F2.Prove.F9.Arms.Whole (armsWhole)
open ConLecheX86.F2.Prove.Env.InstallV (installVC IVArgs)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)
open ConLecheX86.Prove.Store (StoreImg2)
open ConLecheX86.Prove.Env (EnvImg)
open ConLecheX86.F2.Compose.Supply.InstCells (frameI instAfter pre_inst acc_inst post_inst_cells outer_inst)

namespace ConLecheX86.F2.Compose.Supply.InstLink

/-! ## The two decoders are one function -/

/-- **`installCI` and `recCI` are the same function**: the arms' decoder of the constant an install pushes and the view's. -/
theorem installCI_eq_recCI :
    ∀ r : DeclH, ConLecheX86.F2.Prove.F9.Arms.installCI r = ConLecheX86.Prove.Env.InstallV.recCI r
  | .axiomDecl _ => rfl
  | .defnDecl .. => rfl
  | .thmDecl .. => rfl
  | .opaqueDecl .. => rfl
  | .quotDecl .. => rfl
  | .indDecl .. => rfl

/-- **A record of one of the four install kinds has a constant.** `declTag` is 1 for an axiom, 2 for a defn, 3
for a thm and 4 for an opaque record, and `installCI` answers `some` on exactly those four constructors. -/
theorem installCI_isSome_of_declTag {r : DeclH} {tag : Nat}
    (h : ConLecheX86.Prove.F1.Decl.declTag r = tag) (h1 : tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4) :
    (ConLecheX86.F2.Prove.F9.Arms.installCI r).isSome := by
  cases r <;> simp_all [ConLecheX86.Prove.F1.Decl.declTag, ConLecheX86.F2.Prove.F9.Arms.installCI] <;> omega

theorem installCI_eq_some_of_declTag {r : DeclH} {tag : Nat}
    (h : ConLecheX86.Prove.F1.Decl.declTag r = tag) (h1 : tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4) :
    ConLecheX86.F2.Prove.F9.Arms.installCI r =
      some ((ConLecheX86.F2.Prove.F9.Arms.installCI r).getD default) := by
  have hs := installCI_isSome_of_declTag h h1
  cases hr : ConLecheX86.F2.Prove.F9.Arms.installCI r with
  | none => rw [hr] at hs; exact absurd hs (by simp)
  | some c => simp [hr]

variable [XHost] {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

omit O L in
theorem ccv_live {A : ConLecheX86.F2.Prove.F9.Arms.ArmsIR} {σ : DS A.C} {r : DeclH} {c : CInfoH}
    (hci : ConLecheX86.F2.Prove.F9.Arms.installCI r = some c)
    (hl : ConLecheX86.F2.Prove.F9.Arms.RecLiveR A σ r) :
    (∃ v, (A.C.store σ.core).node? c.cv.name = some (.n v)) ∧ c.cv.type < 2 ^ 32 := by
  cases r with
  | defnDecl cv v h =>
    simp only [ConLecheX86.F2.Prove.F9.Arms.installCI, Option.some.injEq] at hci
    subst hci; exact ⟨hl.1.1.2, A.live_lt hl.1.2.1⟩
  | thmDecl cv v =>
    simp only [ConLecheX86.F2.Prove.F9.Arms.installCI, Option.some.injEq] at hci
    subst hci; exact ⟨hl.1.1.2, A.live_lt hl.1.2.1⟩
  | opaqueDecl cv v =>
    simp only [ConLecheX86.F2.Prove.F9.Arms.installCI, Option.some.injEq] at hci
    subst hci; exact ⟨hl.1.1.2, A.live_lt hl.1.2.1⟩
  | axiomDecl cv =>
    simp only [ConLecheX86.F2.Prove.F9.Arms.installCI, Option.some.injEq] at hci
    subst hci; exact ⟨hl.1.2, A.live_lt hl.2.1⟩
  | quotDecl q cv => exact absurd hci (by simp [ConLecheX86.F2.Prove.F9.Arms.installCI])
  | indDecl b nP => exact absurd hci (by simp [ConLecheX86.F2.Prove.F9.Arms.installCI])

/-! ## The view's ghost -/

/-! ## Three of the bundle's four fields -/

/-! ## The bundle -/

end ConLecheX86.F2.Compose.Supply.InstLink
