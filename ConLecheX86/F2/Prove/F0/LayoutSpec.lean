import ConLecheX86.Prove.F0.LayoutSpec
import ConLecheX86.F2.Model.Layout
import ConLecheX86.F2.Store.Views2

open Kraken.X64

open ConLecheX86.Prove.Store
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (xOf logOf lgApp lgLam lgPi lgGen hotLimit hot0 at')

namespace ConLecheX86.F2.Prove.F0.Layout

def lgX (inl : Nat) : Nat := logOf (xOf inl / 2 ^ C_XMAP_DIVLOG) C_XMAP_MINLOG C_XMAP_MAXLOG

/-- The empty store's image (second form): `C_ARENA_WORDS` zero units at the arena, top `ARENA_TOP_INIT`, the
three hot tables empty. -/
def img0 (W : BitVec 64) (inl : Nat) : StoreImg2 where
  us := List.replicate C_ARENA_WORDS 0
  top := ARENA_TOP_INIT
  limit := C_ARENA_WORDS
  tapp := hot0 (at' W W_TAPP) (lgApp inl)
  tlam := hot0 (at' W W_TLAM) (lgLam inl)
  tpi := hot0 (at' W W_TPI) (lgPi inl)

/-- The empty T_GEN (8-byte slots, all zero). -/
def gen0 (W : BitVec 64) (inl : Nat) : GenImg :=
  ⟨at' W W_TGEN, lgGen inl, 0, hotLimit (lgGen inl), List.replicate (2 ^ lgGen inl) 0⟩

end ConLecheX86.F2.Prove.F0.Layout
