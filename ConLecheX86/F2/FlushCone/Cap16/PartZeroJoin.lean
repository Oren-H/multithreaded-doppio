import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16.ZeroJoin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16
open ConLecheX86.F2.Flush.Promote (ScratchCells2)

/-- **The two lists as one.** The promoted arena's words at `B` and the scratch words at `B + 8 * pl` are the
units of the concatenation, as long as the first list is as long as the zone (`pl`, in units), which is what
`ArenaOK2 st2 img'.us` with `img'.limit = x.pl` gives on the promotion's side. -/
theorem arena_join (B : BitVec 64) {pl : Nat} (us sus : List (BitVec 32)) (hlen : us.length = pl) :
    X86WP.Heap.pointsToWords32 B us ∗ ScratchCells2 B pl sus = X86WP.Heap.pointsToWords32 B (us ++ sus) := by
  have key := X86WP.Heap.WordList.words32_append B us sus
  rw [hlen] at key
  exact key.symm

/-- **The image after the join**: the same store words and hot tables, the two lists as one arena, and the new
limit the zero step's write puts in `S_ARENA_LIMIT`. -/
def joinImg (img : StoreImg2) (sws : List (BitVec 32)) (lim : Nat) : StoreImg2 :=
  { img with us := img.us ++ sws, limit := lim }

@[simp] theorem joinImg_ws (img : StoreImg2) (sws : List (BitVec 32)) (lim : Nat) :
    (joinImg img sws lim).us = img.us ++ sws := rfl

@[simp] theorem joinImg_top (img : StoreImg2) (sws : List (BitVec 32)) (lim : Nat) :
    (joinImg img sws lim).top = img.top := rfl

@[simp] theorem joinImg_limit (img : StoreImg2) (sws : List (BitVec 32)) (lim : Nat) :
    (joinImg img sws lim).limit = lim := rfl

/-- **The image at the state after the zero step**: the joined arena, and the words the step writes --
`S_ARENA_TOP` to the scratch base, `S_ARENA_LIMIT` to the arena's end and `S_ARENA_LIMIT_APP` to that end less
three. -/
def afterImg (img : StoreImg2) (sws : List (BitVec 32)) (top lim : Nat) : StoreImg2 :=
  { img with us := img.us ++ sws, top := top, limit := lim }

@[simp] theorem afterImg_ws (img : StoreImg2) (sws : List (BitVec 32)) (top lim : Nat) :
    (afterImg img sws top lim).us = img.us ++ sws := rfl

@[simp] theorem afterImg_top (img : StoreImg2) (sws : List (BitVec 32)) (top lim : Nat) :
    (afterImg img sws top lim).top = top := rfl

@[simp] theorem afterImg_limit (img : StoreImg2) (sws : List (BitVec 32)) (top lim : Nat) :
    (afterImg img sws top lim).limit = lim := rfl

@[simp] theorem afterImg_tapp (img : StoreImg2) (sws : List (BitVec 32)) (top lim : Nat) :
    (afterImg img sws top lim).tapp = img.tapp := rfl

@[simp] theorem afterImg_tlam (img : StoreImg2) (sws : List (BitVec 32)) (top lim : Nat) :
    (afterImg img sws top lim).tlam = img.tlam := rfl

@[simp] theorem afterImg_tpi (img : StoreImg2) (sws : List (BitVec 32)) (top lim : Nat) :
    (afterImg img sws top lim).tpi = img.tpi := rfl

end ConLecheX86.F2.Prove.Cap16.ZeroJoin
