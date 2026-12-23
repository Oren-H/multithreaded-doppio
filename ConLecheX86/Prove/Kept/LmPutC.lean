import ConLecheX86.Prove.Kept.View
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Kept

/-- The image of T15: the base `S_LOCAL_BASE`, the log of the set count, the generation `S_OVL_GEN` the call reads
(the cell `(S + 528) ↦₃₂ gen`, not one of `LCells`), and the words of the sets. -/
structure LImg where
  base : BitVec 64
  lg : Nat
  gen : Nat
  ws : List (BitVec 64)

namespace LImg

/-- The whole key of handle `h` and memo `sid` at the image's generation: `h | sid << 32 | gen << 35` (for
`h < 2 ^ 32` and `sid < 8` the three fields do not overlap, so the `or` is this sum, modulo `2 ^ 64`). -/
def key (l : LImg) (sid h : Nat) : BitVec 64 := BitVec.ofNat 64 (h + 2 ^ 32 * sid + 2 ^ 35 * l.gen)

/-- The set of a key: `(key * HC) >> (64 - lg)` (the machine's `>> (59 - lg)`, then `& -32`, is `32 *` it). -/
def set (l : LImg) (sid h : Nat) : Nat := (HC * l.key sid h).toNat / 2 ^ (64 - l.lg)

def word (l : LImg) (i : Nat) : BitVec 64 := l.ws.getD i 0#64

/-- **`lm_put`'s effect**: in the key's set way 0 moves to way 1, way 0 := the key and the value word `v`. -/
def put (l : LImg) (sid h : Nat) (v : BitVec 64) : LImg :=
  let j := 4 * l.set sid h
  { l with ws := (((l.ws.set (j + 2) (l.word j)).set (j + 3) (l.word (j + 1))).set j (l.key sid h)).set (j + 1) v }

end LImg

/-- The cells of T15: the two state-block words of its geometry (`S_LOCAL_SHIFT` at `S + 664`, `S_LOCAL_BASE` at
`S + 1480`), the sets, and the MASK word `S_LOCAL_MASK` (`S + 656`) the cap16 zero side reads, LAST so that the
three of before split off as they did. The mask is `(2 ^ lg - 1) * 32` for T15's four-word entries, the value
`entry_layout.s:357-359` writes and `cap_zero_side.s:135-138` reads back as `((m >>> 5) + 1) <<< 5`; it is a function of `lg`, as the shift word is. The generation word is
not here (see the module's head). -/
def LCells (S : BitVec 64) (l : LImg) : SepProp :=
  ((S + 664#64) ↦₆₄ BitVec.ofNat 64 (59 - l.lg)) ∗ ((S + 1480#64) ↦₆₄ l.base) ∗ (l.base ↦₆₄* l.ws) ∗
    ((S + 656#64) ↦₆₄ BitVec.ofNat 64 ((2 ^ l.lg - 1) * 32))

/-- **What T15 keeps** (the safety part): the geometry (`lg ≤ 22`, R0 `C_LOCAL_MAXLOG`), the generation a `u32`,
no address wraps. -/
structure LOK (l : LImg) : Prop where
  lg_le : l.lg ≤ 22
  len : l.ws.length = 4 * 2 ^ l.lg
  gen_lt : l.gen < 2 ^ 32
  wrap : l.base.toNat + 8 * l.ws.length < 2 ^ 64

namespace LmPut

/-- The ghost values of a call: the image (with the generation it reads), the key, the memo. -/
structure Args where
  l : LImg
  h : Nat
  sid : Nat

variable [XHost]

/-- The contract of `lm_put` (a leaf). The generation cell is read and given back unchanged. -/
def lmPutC : Contract Args where
  pre x t := LCells t.regs.r14.toBitVec x.l ∗ ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)
  args x t := LOK x.l ∧ t.regs.rdi.toBitVec.toNat % 2 ^ 32 = x.h ∧ t.regs.r9.toBitVec.toNat % 2 ^ 32 = x.sid ∧
    x.sid < 8
  post x t _ := LCells t.regs.r14.toBitVec (x.l.put x.sid x.h t.regs.rdx.toBitVec) ∗
    ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)
  acc x t := RdOK t.regs.r14.toBitVec 4096 ∧ WrOK x.l.base (8 * x.l.ws.length)

theorem lmPutC_pre (x : Args) (t : MachineData) :
    lmPutC.pre x t = (LCells t.regs.r14.toBitVec x.l ∗
      ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)) := rfl

end LmPut

end ConLecheX86.Prove.Kept
