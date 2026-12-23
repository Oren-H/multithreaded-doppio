import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.M4a.Arms
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.BlockFold

open Kraken.X64

open X86WP X86WP.Heap
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Env.LitRes (litWord)

namespace ConLecheX86.F2.Prove.Env.Block
open_if_ns ConLecheX86.Prove.Env.Block
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env

/-! ## The machine fold -/

/-- The arena units with the name word of `h` (unit `h + 4`, word 2's low half) set to `v`. -/
def setNW (us : List (BitVec 32)) (h v : Nat) : List (BitVec 32) :=
  us.set (h + 4) (BitVec.ofNat 32 v)

/-- The unfolding of `setNW` (for users in other modules). -/
theorem setNW_def (us : List (BitVec 32)) (h v : Nat) :
    setNW us h v = us.set (h + 4) (BitVec.ofNat 32 v) := rfl

/-- One CREC on the machine: its name word := its word offset, then `env_lit_res`'s word at `S + 704`. -/
def stepM (ews : List (BitVec 64)) (hs : List (BitVec 32)) (p : List (BitVec 32) × BitVec 64) (o : Nat) :
    List (BitVec 32) × BitVec 64 :=
  (setNW p.1 (ConLecheX86.Prove.Env.Block.nameAt ews o) o, litWord p.2 (setNW p.1 (ConLecheX86.Prove.Env.Block.nameAt ews o) o) hs (ConLecheX86.Prove.Env.Block.nameAt ews o))

/-- The arena words and the word at `S + 704` after the CRECs at `offs`, in order. -/
def foldM (ews : List (BitVec 64)) (hs : List (BitVec 32)) (ws : List (BitVec 32)) (lr : BitVec 64)
    (offs : List Nat) : List (BitVec 32) × BitVec 64 :=
  offs.foldl (stepM ews hs) (ws, lr)

theorem setNW_length (us : List (BitVec 32)) (h v : Nat) : (setNW us h v).length = us.length := by
  simp [setNW]

theorem foldM_length (ews : List (BitVec 64)) (hs : List (BitVec 32)) (ws : List (BitVec 32)) (lr : BitVec 64)
    (offs : List Nat) : (foldM ews hs ws lr offs).1.length = ws.length := by
  induction offs generalizing ws lr with
  | nil => rfl
  | cons o offs ih =>
    simp only [foldM, List.foldl_cons] at ih ⊢
    rw [ih]; simp [stepM, setNW_length]

theorem foldM_append (ews : List (BitVec 64)) (hs : List (BitVec 32)) (ws : List (BitVec 32)) (lr : BitVec 64)
    (offs : List Nat) (o : Nat) :
    foldM ews hs ws lr (offs ++ [o]) = stepM ews hs (foldM ews hs ws lr offs) o := by
  simp [foldM, List.foldl_append]

/-! ## The model fold -/

end ConLecheX86.F2.Prove.Env.Block
