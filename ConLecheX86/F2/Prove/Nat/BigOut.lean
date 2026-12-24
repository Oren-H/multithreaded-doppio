import ConLecheX86.F2.Prove.Nat.BigLend
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Nat.LimbsPlace

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Nat.Big

open ConLecheX86 ConLecheX86.Prove.Nat ConLecheX86.F2.Prove.Nat.Node
open ConLecheX86.Prove.Nat.Node (LimbCells BoolCells)
open ConLecheX86.F2.Prove.Store.BigPlace (limb0)
open View (putUs arena_place arena_put)

/-! ## The cells of `nat_big`, as a kernel call takes them -/

/-- The units of the arena that are lent to a kernel. -/
def lowUs (x : Args) (pl : Bool) : List (BitVec 32) := if pl then x.img.us.take (limb0 x.img) else x.img.us

/-- The out buffer: its address. -/
def outPtr (B : BitVec 64) (x : Args) (pl : Bool) : BitVec 64 := if pl then B + BitVec.ofNat 64 (4 * limb0 x.img) else x.L

/-- The out buffer: its words before the call. -/
def outWs (x : Args) (pl : Bool) : List (BitVec 64) := if pl then View.limbsAt x.img.us (limb0 x.img) x.lsp.length else x.lsp

/-- The arena has room for the buffer when it stands there. -/
def RoomP (x : Args) (pl : Bool) : Prop := pl = true → limb0 x.img + 2 * x.lsp.length ≤ x.img.us.length

theorem RoomP.no (x : Args) : RoomP x false := fun h => Bool.noConfusion h

theorem outWs_length (x : Args) (pl : Bool) : (outWs x pl).length = x.lsp.length := by
  cases pl
  · rfl
  · exact View.limbsAt_length _ _ _

theorem lowUs_le (x : Args) (pl : Bool) : (lowUs x pl).length ≤ x.img.us.length := by
  cases pl
  · exact Nat.le_refl _
  · show (x.img.us.take (limb0 x.img)).length ≤ _
    rw [List.length_take]; exact Nat.min_le_right _ _

/-- **An operand's view in the lent part**: `nat_view`'s slice ends at or below the top, the place lies above it. -/
theorem view_low {B : BitVec 64} {x : Args} {pl : Bool} {n : Nat} {p r : BitVec 64} (hroom : RoomP x pl)
    (h : View.ViewRes B x.img.us x.img.top n p r) :
    ∃ i, p = B + BitVec.ofNat 64 (4 * i) ∧ i + 2 * r.toNat ≤ (lowUs x pl).length ∧
      natOfWords (View.limbsAt (lowUs x pl) i r.toNat) = n ∧ Canonical (View.limbsAt (lowUs x pl) i r.toNat) := by
  obtain ⟨i, hp, ⟨h1, h2⟩, hv, hc⟩ := h
  refine ⟨i, hp, ?_⟩
  cases pl with
  | false => exact ⟨h1, hv, hc⟩
  | true =>
    have hr := hroom rfl
    have hle : i + 2 * r.toNat ≤ limb0 x.img := by unfold limb0; omega
    refine ⟨?_, ?_, ?_⟩
    · show _ ≤ (x.img.us.take (limb0 x.img)).length
      rw [List.length_take_of_le (by omega)]; exact hle
    · show natOfWords (View.limbsAt (x.img.us.take (limb0 x.img)) i r.toNat) = n
      rw [View.limbsAt_take hle]; exact hv
    · show Canonical (View.limbsAt (x.img.us.take (limb0 x.img)) i r.toNat)
      rw [View.limbsAt_take hle]; exact hc

/-- The store's cells but the arena. -/
def StTail (S : BitVec 64) (img : StoreImg2) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗
    ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗ HotCellsApp2 S img.tapp ∗ HotCellsLam2 S img.tlam ∗ HotCellsPi2 S img.tpi

theorem store_tail (B S : BitVec 64) (img : StoreImg2) :
    StoreCells2 B S img = X86WP.Heap.pointsToWords32 B img.us ∗ StTail S img := rfl

/-- What a kernel call leaves alone: the store's words, T_GEN, the literal's word, the limb space's two words, the bool
words; and when the result is written in the arena, the limb space and the arena behind the buffer. -/
def OutRest (B S : BitVec 64) (x : Args) (pl : Bool) : SepProp :=
  ((StTail S x.img ∗ GenCells S x.g) ∗ LitCell S x.lr) ∗
    (((S + 712#64) ↦₆₄ x.L) ∗ ((S + 720#64) ↦₆₄ BitVec.ofNat 64 x.lsp.length) ∗ BoolCells S x.bt x.bf) ∗
    (if pl then (x.L ↦₆₄* x.lsp) ∗ X86WP.Heap.pointsToWords32
        (B + BitVec.ofNat 64 (4 * limb0 x.img) + BitVec.ofNat 64 (8 * x.lsp.length)) (x.img.us.drop (limb0 x.img + 2 * x.lsp.length))
      else emp)

/-- The cells with the words `W` in the out buffer. -/
def OpCells (B S : BitVec 64) (x : Args) (pl : Bool) (W : List (BitVec 64)) : SepProp :=
  X86WP.Heap.pointsToWords32 B (lowUs x pl) ∗ (outPtr B x pl ↦₆₄* W) ∗ OutRest B S x pl

/-- With the result in the arena, the cells after the kernel are the contract's at the arena's new units. -/
theorem op_placed (B S : BitVec 64) (x : Args) {W : List (BitVec 64)} (hroom : RoomP x true) (hW : W.length = x.lsp.length) :
    OpCells B S x true W =
      ((StoreCells2 B S { x.img with us := putUs x.img.us (limb0 x.img) W } ∗ GenCells S x.g) ∗ LitCell S x.lr) ∗
        LimbCells S x.L x.lsp ∗ BoolCells S x.bt x.bf := by
  have h := hroom rfl
  rw [store_tail]
  show _ = (((X86WP.Heap.pointsToWords32 B (putUs x.img.us (limb0 x.img) W) ∗ StTail S x.img) ∗ _) ∗ _) ∗ _
  rw [arena_put B x.img.us (limb0 x.img) W (by omega), hW]
  simp only [OpCells, OutRest, lowUs, outPtr, ↓reduceIte, LimbCells]
  simp only [sepConj_assoc, sepConj_comm, sepConj_left_comm]

/-- With the result in the limb space, the cells after the kernel. -/
theorem op_limb (B S : BitVec 64) (x : Args) {W : List (BitVec 64)} (hW : W.length = x.lsp.length) :
    OpCells B S x false W =
      ((StoreCells2 B S x.img ∗ GenCells S x.g) ∗ LitCell S x.lr) ∗ LimbCells S x.L W ∗ BoolCells S x.bt x.bf := by
  rw [store_tail]
  simp only [OpCells, OutRest, lowUs, outPtr, Bool.false_eq_true, ↓reduceIte, LimbCells, sepConj_emp, hW]
  simp only [sepConj_assoc, sepConj_comm, sepConj_left_comm]

/-- **`nat_big`'s cells as a kernel call takes them.** -/
theorem node_out (B S : BitVec 64) {x : Args} {pl : Bool} (hroom : RoomP x pl) : NodeCells B S x = OpCells B S x pl (outWs x pl) := by
  cases pl with
  | false => rw [op_limb B S x (outWs_length x false)]; rfl
  | true =>
    have h := hroom rfl
    unfold NodeCells
    rw [store_tail, arena_place B x.img.us (limb0 x.img) x.lsp.length h]
    simp only [OpCells, OutRest, lowUs, outPtr, outWs, ↓reduceIte, LimbCells]
    simp only [sepConj_assoc, sepConj_comm, sepConj_left_comm]

variable [XHost]

/-- The access facts of the out buffer: in the arena it stands above the top, so above the floor. -/
theorem out_wr {B : BitVec 64} {x : Args} {pl : Bool} (hroom : RoomP x pl) (hA : ArenaWr B x.img) (hf : x.img.fl ≤ x.img.top)
    (hL : WrOK x.L (8 * x.lsp.length)) (hus : x.img.us.length ≤ 2 ^ 32) : WrOK (outPtr B x pl) (8 * (outWs x pl).length) := by
  rw [outWs_length]
  cases pl with
  | false => exact hL
  | true =>
    have h := hroom rfl
    have hw := hA.at (j := limb0 x.img) (o := 0) (n := 8 * x.lsp.length) (by unfold limb0; omega) (by omega) hus
    rwa [Nat.add_zero] at hw

theorem low_wr {B : BitVec 64} {x : Args} (pl : Bool) (hB : RdOK B (4 * x.img.us.length)) : RdOK B (4 * (lowUs x pl).length) := by
  refine hB.within ?_
  have := lowUs_le x pl
  rw [BitVec.sub_self, BitVec.toNat_zero]
  omega

end ConLecheX86.F2.Prove.Nat.Big
