import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.BlockView

open Kraken.X64

open X86WP X86WP.Heap
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Env.LitRes (litWord litSlots hsl isLit litByte natB strB dcl)

namespace ConLecheX86.F2.Prove.Env.Block
open_if_ns ConLecheX86.Prove.Env.Block
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env

/-! ## The block in ENV -/

/-- The arena units after the name words of the CRECs at `offs` (the first half of `foldM`). -/
def nwFold (ews : List (BitVec 64)) (ws : List (BitVec 32)) (offs : List Nat) : List (BitVec 32) :=
  offs.foldl (fun ws o => setNW ws (ConLecheX86.Prove.Env.Block.nameAt ews o) o) ws

theorem foldM_fst (ews : List (BitVec 64)) (hs : List (BitVec 32)) (ws : List (BitVec 32)) (lr : BitVec 64)
    (offs : List Nat) : (foldM ews hs ws lr offs).1 = nwFold ews ws offs := by
  induction offs generalizing ws lr with
  | nil => rfl
  | cons o offs ih => exact ih _ _

end ConLecheX86.F2.Prove.Env.Block
