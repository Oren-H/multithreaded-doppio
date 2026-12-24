import ConLecheX86.Prove.F11.ReplacePure
import ConLecheX86.Prove.F11.NestState
import ConLecheX86.Prove.F11.RfvPolicy
import ConLecheX86.Prove.F11.View
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.GenMakersVC
import ConLecheX86.Prove.Store.MakerC
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.F5.MkAppNC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.Prove.F11.Rfv

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace

variable [XHost]

/-- The levels a walk of the map `f` runs at (`r12`): a `holeImg` map's own level and those below it; `0` for the
other maps. -/
def LevelOK : FvMap → Nat → Prop
  | .holeImg _ _ n, m => m ≤ n
  | _, m => m = 0

/-! ## The memo of `ib_replace_fvars` (T14 kind 10) -/

/-- The T14 kind of `ib_replace_fvars` (R0 `WM_OFF_RFV` = 10 * C_WALK_BYTES). -/
abbrev rfvKind : Nat := 10

/-- The key of a visit `(h, n)`: `h | n << 32` (`h < 2^32`, `n < 2^32`). -/
def rfvKey (h n : Nat) : BitVec 64 := BitVec.ofNat 64 (h + n * 2 ^ 32)

/-! ## The ghost state and the callees -/

/-- The ghost values of a call of the cycle (`ib_replace_fvars_go`, `ib_fv_map_at`, `ib_nest_hole_img`): the store,
its image, the other tables' image, the top map, the T14 area, its base, the generation, the
stack limit. -/
structure RA (V : Tables) where
  st : Store
  img : StoreImg
  vi : V.Img
  F : FvMap
  ws : List (BitVec 64)
  wbase : BitVec 64
  gen : BitVec 32
  lim : BitVec 64

/-- The answer of `ib_fv_map_at` / `ib_nest_hole_img`: `rax` = the handle, `0` for none. -/
def optH : Option Handle → Nat
  | some r => r
  | none => 0

def RCells {V : Tables} (S B M : BitVec 64) (x : RA V) (img : StoreImg) (vi : V.Img) (ws : List (BitVec 64)) :
    SepProp :=
  StoreCells B S img ∗ V.cells S vi ∗ WalkCells S x.lim x.gen x.wbase ws ∗ FvRO M x.F

/-- The ends of the cycle: a give-up at `cl_exhausted`. -/
abbrev REnds (t : MachineData) (a : Int64) (s : MachineData) : Prop := GiveUpAt t a s

/-! ## The contracts at the reservation `dd` -/

/-! ## The top: `ib_replace_fvars(rdi map, rsi e)` -/

end ConLecheX86.Prove.F11.Rfv
