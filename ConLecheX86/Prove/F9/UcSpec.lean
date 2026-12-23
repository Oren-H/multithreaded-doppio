import ConLecheX86.Prove.F9.LpSpec
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Loop.Tactic

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store X86WP.Heap X86WP.Mech X86WP.Loop ConLecheX86.Prove.Walk
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F9.Lp (andA)

namespace ConLecheX86.Prove.F9.Uc

/-! ## The answer and its one-level equations -/

/-- The answer of the walk at a literal node whose word 1 is `w`: a byte array literal is no string literal and
mentions no constant (`true` in both modes); a string literal ends the string-literal walk (`md = 0`) with `false`. -/
def litAns (md w : Nat) : Bool := md != 0 || !decide (w < byteMark)

/-- One level of the walk at a node `v`, mode `md`, from the children's answers (the text's leaf answers:
`bvar`, `sort`, `natlit` → 1; a literal over bytes → `litAns` of its word 1; `const n` → `n ≠ md`; `proj sn` → 0 if `sn = md`). -/
def stepU (md : Nat) (ans : Handle → Option Bool) : Node → Option Bool
  | .e (.bvar _) | .e (.sort _) | .e (.natLit _) => some true
  | .e (.strLit w) => some (litAns md w)
  | .e (.const n _) => some (n != md)
  | .e (.fvar _ ty) => ans ty
  | .e (.app f a) => andA (ans f) (ans a)
  | .e (.lam t b) | .e (.forallE t b) => andA (ans t) (ans b)
  | .e (.letE t v b) => andA (ans t) (andA (ans v) (ans b))
  | .e (.proj sn _ e) => if sn = md then some false else ans e
  | _ => none

/-- **The one-level equations of the walk** at every live node. -/
def UcSpec (st : Store) (md : Nat) (ans : Handle → Option Bool) : Prop :=
  ∀ h v, st.node? h = some v → ans h = stepU md ans v

/-! ## The memo of kind 5 -/

/-- The T14 kind of `consts_resolve` and `unres_class` (R0 `WM_OFF_CRES` = 5 * C_WALK_BYTES = 5242880). -/
abbrev ucKind : Nat := 5

/-- **What a live slot of kind 5 holds** during one walk: its key's answer is `true`. -/
def UcP (ans : Handle → Option Bool) (key : BitVec 64) (_res : BitVec 32) : Prop := ans key.toNat = some true

/-! ## The contract -/

variable [XHost]

end ConLecheX86.Prove.F9.Uc
