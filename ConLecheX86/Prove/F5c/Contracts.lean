import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.M3a.LevelInst
import ConLecheX86.M3a.RM

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F7 (StoreStep cStackSlack LimitCell)

namespace ConLecheX86.Prove.F5c

/-! ## The u32 lists (names `ks`, levels `vs`) -/

/-- The u32 number `m` of a word list (two per word, the low half first): the form `FieldsOK` gives an L_LIST's
payload in. -/
def u32Of (ws : List (BitVec 64)) (m : Nat) : Nat := (ws.getD (m / 2) 0#64).toNat / 2 ^ (32 * (m % 2)) % 2 ^ 32

inductive ULoc where
  | arena (q : Nat)
  | ext (q : Nat)
  | ro (a : BitVec 64) (ws : List (BitVec 64)) (q : Nat)
  | buf (a : BitVec 64) (cs : List (BitVec 32))

/-- The address of a list's first cell. -/
def ULoc.addr (B xb : BitVec 64) : ULoc → BitVec 64
  | .arena q => B + BitVec.ofNat 64 (4 * q)
  | .ext q => xb + BitVec.ofNat 64 (4 * q)
  | .ro a _ q => a + BitVec.ofNat 64 (4 * q)
  | .buf a _ => a

/-- The first `n` cells of the list at `l` hold the first `n` of `L`: in the arena below its top `top` (so no
maker changes them), or in the extra word list `xws`. -/
def ULoc.Holds (ws : List (BitVec 64)) (top : Nat) (xws : List (BitVec 64)) (n : Nat) (L : List Handle) :
    ULoc → Prop
  | .arena q => q + n ≤ 2 * top ∧ ∀ i, i < n → u32Of ws (q + i) = L.getD i 0
  | .ext q => q + n ≤ 2 * xws.length ∧ ∀ i, i < n → u32Of xws (q + i) = L.getD i 0
  | .ro a ws q => q + n ≤ 2 * ws.length ∧ a.toNat + 8 * ws.length ≤ 2 ^ 64 ∧
      ∀ i, i < n → u32Of ws (q + i) = L.getD i 0
  | .buf a cs => n ≤ cs.length ∧ a.toNat + 4 * cs.length ≤ 2 ^ 64 ∧ ∀ i, i < n → (cs.getD i 0).toNat = L.getD i 0

/-- A list's own cells, read-only: its word list's, or a buffer's (none for a list in the arena or the extra word
list). -/
def ULoc.cells : ULoc → SepProp
  | .ro a ws _ => a ↦₆₄ᵣ* ws
  | .buf a cs => ConLecheX86.Prove.F9.pointsToWords32RO a cs
  | _ => emp

/-- The same cells owned (read-write), as a caller that owns them holds them: they lend as `ULoc.cells`. -/
def ULoc.own : ULoc → SepProp
  | .ro a ws _ => a ↦₆₄* ws
  | .buf a cs => ConLecheX86.Prove.Store.pointsToWords32 a cs
  | _ => emp

/-- A list's own cells may be read. -/
def ULoc.acc [XHost] : ULoc → Prop
  | .ro a ws _ => RdOK a (8 * ws.length)
  | .buf a cs => RdOK a (4 * cs.length)
  | _ => True

structure LPLists where
  xb : BitVec 64
  xws : List (BitVec 64)
  ks : ULoc
  vs : ULoc
  ksL : List Handle
  vsL : List Handle

/-- What the lists must be at a call with `n` pairs (`rdx`) from the store `st` and the image `img`: `n` is the
shorter list's length; the first `n` of each are in memory; every level of `vsL` that is read decodes. -/
def LPLists.OK (L : LPLists) (st : Store) (img : StoreImg) (n : Nat) : Prop :=
  n = min L.ksL.length L.vsL.length ∧ L.ks.Holds img.ws img.top L.xws n L.ksL ∧
    L.vs.Holds img.ws img.top L.xws n L.vsL ∧ (∀ v ∈ L.vsL.take n, (st.decodeL v).isSome) ∧
    L.xb.toNat + 8 * L.xws.length ≤ 2 ^ 64

/-- The extra word list's cells and the lists' own cells, all read-only. -/
def LPLists.cells (L : LPLists) : SepProp := (L.xb ↦₆₄ᵣ* L.xws) ∗ L.ks.cells ∗ L.vs.cells

/-- The extra word list and the buffers may be read. -/
def LPLists.acc [XHost] (L : LPLists) : Prop := RdOK L.xb (8 * L.xws.length) ∧ L.ks.acc ∧ L.vs.acc

/-- The registers of the lists: `rdi = ks`, `rsi = vs`, `rdx = n`. -/
def LPLists.Regs (L : LPLists) (n : Nat) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = L.ks.addr t.regs.r15.toBitVec L.xb ∧
    t.regs.rsi.toBitVec = L.vs.addr t.regs.r15.toBitVec L.xb ∧ t.regs.rdx.toBitVec.toNat = n

/-! ## The stack area (the knot family's form) -/

/-- The stack area of an entry at `r`: its bytes from `lo` (any values). -/
def StackCells (lo r : BitVec 64) : SepProp := memRegion lo (r.toNat - lo.toNat)

/-- What a call's stack must be: `C_STACK_SLACK` bytes of the area lie below the limit word; an unguarded entry's
`need` bytes lie above `lo`. -/
def StackFit (lo lim r : BitVec 64) (need : Nat) : Prop :=
  lo.toNat + cStackSlack ≤ lim.toNat ∧ lo.toNat + need ≤ r.toNat

/-! ## `lvl_subst`: the form this walk passes its lists in -/

variable [XHost]

/-! ## The walk memo of kind 14 -/

abbrev kILP : Nat := 14

/-! ## The contracts -/

/-- The state words the walk reads besides the limit: `S_WALK_GEN` (532, u32), `S_WALK_BASE` (928), and the
T14 area. -/
def WalkCells (S : BitVec 64) (gen : BitVec 32) (wbase : BitVec 64) (ws : List (BitVec 64)) : SepProp :=
  ((S + 532#64) ↦₃₂ gen) ∗ ((S + 928#64) ↦₆₄ wbase) ∗ (wbase ↦₆₄* ws)

end ConLecheX86.Prove.F5c
