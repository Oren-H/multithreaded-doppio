import ConLecheX86.FlushCone.Cap16.PromoteMach

open Kraken.X64

set_option linter.unusedVariables false

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Cap16.ZeroJoin

/-- **The image after the join**: the same store words and hot tables, the two lists as one arena, and the new
limit the zero step's write puts in `S_ARENA_LIMIT`. -/
def joinImg (img : StoreImg) (sws : List (BitVec 64)) (lim : Nat) : StoreImg :=
  { img with ws := img.ws ++ sws, limit := lim }

@[simp] theorem joinImg_ws (img : StoreImg) (sws : List (BitVec 64)) (lim : Nat) :
    (joinImg img sws lim).ws = img.ws ++ sws := rfl

@[simp] theorem joinImg_top (img : StoreImg) (sws : List (BitVec 64)) (lim : Nat) :
    (joinImg img sws lim).top = img.top := rfl

@[simp] theorem joinImg_limit (img : StoreImg) (sws : List (BitVec 64)) (lim : Nat) :
    (joinImg img sws lim).limit = lim := rfl

/-- **The image at the state after the zero step**: the joined arena, and the two words the step writes --
`S_ARENA_TOP` to the scratch base and `S_ARENA_LIMIT` to the arena's end. -/
def afterImg (img : StoreImg) (sws : List (BitVec 64)) (top lim : Nat) : StoreImg :=
  { img with ws := img.ws ++ sws, top := top, limit := lim }

@[simp] theorem afterImg_ws (img : StoreImg) (sws : List (BitVec 64)) (top lim : Nat) :
    (afterImg img sws top lim).ws = img.ws ++ sws := rfl

@[simp] theorem afterImg_top (img : StoreImg) (sws : List (BitVec 64)) (top lim : Nat) :
    (afterImg img sws top lim).top = top := rfl

@[simp] theorem afterImg_limit (img : StoreImg) (sws : List (BitVec 64)) (top lim : Nat) :
    (afterImg img sws top lim).limit = lim := rfl

@[simp] theorem afterImg_tapp (img : StoreImg) (sws : List (BitVec 64)) (top lim : Nat) :
    (afterImg img sws top lim).tapp = img.tapp := rfl

@[simp] theorem afterImg_tlam (img : StoreImg) (sws : List (BitVec 64)) (top lim : Nat) :
    (afterImg img sws top lim).tlam = img.tlam := rfl

@[simp] theorem afterImg_tpi (img : StoreImg) (sws : List (BitVec 64)) (top lim : Nat) :
    (afterImg img sws top lim).tpi = img.tpi := rfl

end ConLecheX86.Prove.Cap16.ZeroJoin
