import ConLecheX86.Prove.Lvl.LvlC
import ConLecheX86.Prove.Kept.Direct
import ConLecheX86.Prove.Kept.LeqvGet
import ConLecheX86.M3c.Iface

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept

namespace ConLecheX86.Prove.Lvl.EquivN

open ConLecheX86.Prove.Lvl.LvlC

/-- One slot of T12 against the model's cell. -/
def SlotRel : Option ((Handle × Handle) × Bool) → BitVec 64 → BitVec 64 → Prop
  | none, w0, _ => w0 = 0#64
  | some ((a, b), r), w0, w1 => 1 ≤ a ∧ a < 2 ^ 32 ∧ b < 2 ^ 32 ∧ w0 = keyW a b ∧ w1 = BitVec.ofNat 64 (1 + r.toNat)

/-- **The machine's T12 EQUALS the model's `leqvC`** (the table's size is the model's `sideLog`). -/
structure LeqvRel (σ : RState) (t : DImg) : Prop where
  lg : t.lg = σ.sideLog
  slot : ∀ i, i < t.cap → SlotRel σ.leqvC[i]? (t.w0 i) (t.w1 i)
  big : ∀ i, t.cap ≤ i → σ.leqvC[i]? = none

/-- T12's cells at `S` (R0 `S_LEQV_BASE` 912, `S_LEQV_MASK` 624, `S_LEQV_SHIFT` 632). -/
abbrev TCells (S : BitVec 64) (t : DImg) : SepProp := DCells S 912#64 624#64 632#64 t

variable [XHost]

end ConLecheX86.Prove.Lvl.EquivN
