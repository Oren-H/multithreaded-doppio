import ConLecheX86.F2.Prove.F5c.Contracts

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.F5c (u32Of)

namespace ConLecheX86.Hand.Lx

noncomputable section

/-- The table's words: `2^20` entries of two words. -/
abbrev lxTblWordsN : Nat := 2097152

/-- The pool's words. -/
abbrev poolWordsN : Nat := 2097152

/-- The pool's byte size, and its offset from LX's base. -/
abbrev poolBytes : Nat := 16777216

/-- The records end below this byte offset: the window's last 64 KiB are the table of the names' places (`NaOK`). -/
abbrev poolLimit : Nat := 16711680

/-- The byte offset of the first record. -/
abbrev poolRec0 : Nat := 262152

/-- The number of index cells. -/
abbrev poolIdxN : Nat := 65536

/-- The pool's base: `lxb + 2^24`. -/
def poolBase (lxb : BitVec 64) : BitVec 64 := lxb + BitVec.ofNat 64 poolBytes

/-- The table's words of LX's words `ws`. -/
def tblWs (ws : List (BitVec 64)) : List (BitVec 64) := ws.take lxTblWordsN

/-- The pool's words of LX's words `ws`. -/
def poolWs (ws : List (BitVec 64)) : List (BitVec 64) := ws.drop lxTblWordsN

/-- The names list at the u32 cell `q` of the words `xws`, `n` long. -/
def namesAt (xws : List (BitVec 64)) (q n : Nat) : List Handle := (List.range n).map fun m => u32Of xws (q + m)

/-- The bump: the byte offset past the last record (0: no record yet). -/
def bumpOf (pws : List (BitVec 64)) : Nat := (pws.getD 0 0#64).toNat

/-- Index cell `i` (the u32 at byte `8 + 4i`). -/
def idxCell (pws : List (BitVec 64)) (i : Nat) : Nat := u32Of pws (2 + i)

def recN (pws : List (BitVec 64)) (off : Nat) : Nat := u32Of pws (off / 4)

def recNames (pws : List (BitVec 64)) (off : Nat) : List Handle := namesAt pws (off / 4 + 1) (recN pws off)

/-- A record at byte `off` under the bump `b`, at the pool base `pb`: past the index cells, 4-aligned, below the
bump, and its names' address `pb + off + 4` has a nonzero low half. -/
def RecOK (pb : BitVec 64) (pws : List (BitVec 64)) (b off : Nat) : Prop :=
  poolRec0 ≤ off ∧ off % 4 = 0 ∧ off + 4 + 4 * recN pws off ≤ b ∧
    (pb + BitVec.ofNat 64 (off + 4)).setWidth 32 ≠ 0#32

/-- **The pool invariant** at the pool base `pb`: `2^21` words; the bump is 0 or a 4-aligned offset in
`[262152, poolLimit]`; every index cell is 0 or a record under the bump. -/
def PoolOK (pb : BitVec 64) (pws : List (BitVec 64)) : Prop :=
  pws.length = poolWordsN ∧
    (bumpOf pws = 0 ∨ (poolRec0 ≤ bumpOf pws ∧ bumpOf pws ≤ poolLimit ∧ bumpOf pws % 4 = 0)) ∧
    ∀ i, i < poolIdxN → idxCell pws i = 0 ∨ RecOK pb pws (bumpOf pws) (idxCell pws i)

/-- The pool grows from `pws` to `pws'`: the length stays, the bump does not go down, every u32 cell of a record
below the old bump stays. -/
def PoolExt (pws pws' : List (BitVec 64)) : Prop :=
  pws'.length = pws.length ∧ bumpOf pws ≤ bumpOf pws' ∧
    ∀ c, poolRec0 ≤ 4 * c → 4 * c < bumpOf pws → u32Of pws' c = u32Of pws c

/-- **What the pool intern leaves** (found or appended): the pool grew and is well formed, and the u32 cell `pa`
starts the names `ks` of a record of count `n` (at byte `4 (pa - 1)`), under the new bump, its names' address
`pb + 4 pa` with a nonzero low half. -/
def PoolGot (pb : BitVec 64) (pws pws' : List (BitVec 64)) (n : Nat) (ks : List Handle) (pa : Nat) : Prop :=
  PoolExt pws pws' ∧ PoolOK pb pws' ∧ 1 ≤ pa ∧ RecOK pb pws' (bumpOf pws') (4 * (pa - 1)) ∧
    recN pws' (4 * (pa - 1)) = n ∧ namesAt pws' pa n = ks

/-- The pool's cells. -/
def PoolCells (lxb : BitVec 64) (pws : List (BitVec 64)) : SepProp := poolBase lxb ↦₆₄* pws

/-- The table's cells. -/
def TblCells (lxb : BitVec 64) (tws : List (BitVec 64)) : SepProp := lxb ↦₆₄* tws

end

end ConLecheX86.Hand.Lx
