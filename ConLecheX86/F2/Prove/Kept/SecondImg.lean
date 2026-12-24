import ConLecheX86.Prove.Kept.Keep
import ConLecheX86.Prove.Kept.Path
import ConLecheX86.Prove.Kept.Halves
import ConLecheX86.M3k.FormSets

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.F2.Prove.Kept.SecondX

open ConLecheX86.Prove.Kept
open ConLecheX86.Model.FormSets (Sets Four count at' setOf look put)

/-- The log of the number of places. -/
def x2Lg : Nat := 24

def x2Bytes : Nat := 134217728

theorem x2Bytes_eq : x2Bytes = 134217728 := rfl

def x2Top : Nat := 3

structure X2Img where
  base : BitVec 64
  ws : List (BitVec 64)
  top : Nat
  on : BitVec 32

def placeOf (w : BitVec 64) : Option (Nat × Nat) := if w = 0#64 then none else some (lo32 w, hi32 w)

def fourOf (ws : List (BitVec 64)) (q : Nat) : Four :=
  ⟨placeOf (ws.getD (4 * q) 0#64), placeOf (ws.getD (4 * q + 1) 0#64), placeOf (ws.getD (4 * q + 2) 0#64), placeOf (ws.getD (4 * q + 3) 0#64)⟩

/-- Its cells. -/
def X2Cells (S : BitVec 64) (t : X2Img) : SepProp :=
  ((S + 3892#64) ↦₃₂ t.on) ∗ ((S + 3876#64) ↦₃₂ BitVec.ofNat 32 t.top) ∗ ((S + 3880#64) ↦₆₄ t.base) ∗ (t.base ↦₆₄* t.ws)

structure X2Core (t : X2Img) (m : Sets) : Prop where
  len : t.ws.length = 2 ^ x2Lg
  wrap : t.base.toNat + x2Bytes < 2 ^ 64
  key : ∀ i, i < 2 ^ x2Lg → t.ws.getD i 0#64 ≠ 0#64 → lo32 (t.ws.getD i 0#64) ≠ 0 ∧ hi32 (t.ws.getD i 0#64) ≠ 0
  says : ∀ q, q < count → fourOf t.ws q = at' m q

structure X2Rel (t : X2Img) (m : Sets) : Prop extends X2Core t m where
  top : t.top = if m.isEmpty then 1 else 2
  on : t.on = if m.isEmpty then 0#32 else 1#32

def X2Is (off : Bool) (t : X2Img) (m : Sets) : Prop := if off then t.top = x2Top ∧ t.on = 0#32 ∧ m = ∅ ∧ ∃ m', X2Core t m' else X2Rel t m

def takeIs (off : Bool) (m : Sets) (h : Nat) (v : BitVec 32) : Sets := if off then m else put m h v.toNat

theorem takeIs_on {off : Bool} (h0 : off = false) (m : Sets) (h : Nat) (v : BitVec 32) : takeIs off m h v = put m h v.toNat := by rw [h0]; rfl
theorem takeIs_off {off : Bool} (h0 : off = true) (m : Sets) (h : Nat) (v : BitVec 32) : takeIs off m h v = m := by rw [h0]; rfl

def X2Held (S b : BitVec 64) (m : Sets) : SepProp := ∃∗ t : X2Img, ⌜X2Rel t m ∧ t.base = b⌝ ∗ X2Cells S t

def X2HeldIs (S b : BitVec 64) (off : Bool) (m : Sets) : SepProp := ∃∗ t : X2Img, ⌜X2Is off t m ∧ t.base = b⌝ ∗ X2Cells S t

end ConLecheX86.F2.Prove.Kept.SecondX
